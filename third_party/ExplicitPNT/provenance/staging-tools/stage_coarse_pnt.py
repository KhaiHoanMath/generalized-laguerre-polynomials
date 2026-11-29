#!/usr/bin/env python3
"""Verify the exact upstream closure, then optionally stage a completed port.

Default mode is read-only planning against pristine sources and saved Git
tree evidence. --stage never invokes Lean or Lake, never edits the replay,
and refuses incomplete or active replay data. Its output is a new directory
outside the published checkout. Root owns integration and the final gate.
"""
from pathlib import Path
from graphlib import TopologicalSorter
from collections import defaultdict
from datetime import datetime, timezone
import argparse
import difflib
import fcntl
import hashlib
import json
import os
import re
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
INVENTORY = WORK / 'pnt_effective_inventory_bbcc0615'
REPLAY = WORK / 'pnt_lean433_replay_bbcc0615'
PUBLISHED = WORK / 'generalized-laguerre-polynomials'
ROOTS = (
    'RiemannGaussian.EtaCenteredEulerExpansion',
    'RiemannGaussian.RiemannXiGlobalLogDerivative',
    'RiemannGaussian.RiemannXiSuzukiWeilArchimedean',
    'RiemannGaussian.RosserSchoenfeldDesmoothing',
    'RiemannGaussian.RosserSchoenfeldEulerConstant',
    'RiemannGaussian.RosserSchoenfeldLaplace',
    'RiemannGaussian.RosserSchoenfeldPrimePrimitive',
    'RiemannGaussian.SuzukiGammaShift',
    'RiemannGaussian.ZetaCompletionHalfLogBound',
    'RiemannGaussian.ZetaGlobalSignedBudget',
)
EXCLUDED = (
    'RiemannGaussian.RosserSchoenfeldSmoothingBudget',
    'RiemannGaussian.RosserSchoenfeldChebyshevBudget',
    'RiemannGaussian.RosserSchoenfeldZeroFree',
    'RiemannGaussian.ZetaCenteredEulerZeroFree',
    'RiemannGaussian.ZetaPhaseExactDivision',
    'RiemannGaussian.ZetaPhaseDivisionData',
    'RiemannGaussian.RosserSchoenfeldZeroMass',
    'RiemannGaussian.RosserSchoenfeldZeroPrimitive',
    'RiemannGaussian.RosserSchoenfeldTrivialPrimitive',
    'RiemannGaussian.RosserSchoenfeldExplicitFormula',
    'RiemannGaussian.RosserSchoenfeldZeroTail',
    'RiemannGaussian.RosserSchoenfeldSmoothedError',
    'RiemannGaussian.RosserSchoenfeldLargeSmoothed',
    'RiemannGaussian.RosserSchoenfeldLargeChebyshev',
    'RiemannGaussian.ZetaFirstZeroCompleteness',
    'RiemannGaussian.ZetaElevenZeroCompleteness',
    'RiemannGaussian.ZetaHardySamples',
    'RiemannGaussian.ZetaHeightFiftyFour',
)
UPSTREAM = {
    'RiemannGaussian': dict(repository='dbsanfte/RiemannGaussian', key='riemann',
        commit='bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6', count=635, config_prefix=''),
}
FINGERPRINT_SALT = 'Lean4.33.1;Mathlib0df444a;Basic.Real.Basic-shim-v1'
NOTICE = (
    '\n/-\nPorting notice: this file was adapted for Lean 4.33.1 and Mathlib 0df444a.\n'
    'The upstream copyright and license remain unchanged. The complete compatibility\n'
    'patches and original, replayed, and packaged hashes are recorded in the\n'
    'explicit-PNT vendor provenance directory. This notice changes no declaration.\n-/\n'
)


def digest(data): return hashlib.sha256(data).hexdigest()


def git_hash(kind, data):
    return hashlib.sha1(kind.encode() + b' ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def tree_hash(entries):
    entries = sorted(entries, key=lambda e: (e['path'] + ('/' if e['type'] == 'tree' else '')).encode())
    data = b''.join((format(int(e['mode'], 8), 'o') + ' ' + e['path']).encode() +
                    b'\0' + bytes.fromhex(e['sha']) for e in entries)
    return git_hash('tree', data)


def require(condition, message):
    if not condition: raise RuntimeError(message)


def load_json(path): return json.loads(path.read_bytes())


def no_comments(text):
    out = []; i = 0; depth = 0; string = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i): depth += 1; i += 2
            elif text.startswith('-/', i): depth -= 1; i += 2
            else: out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif not string and text.startswith('/-', i): depth = 1; i += 2
        elif not string and text.startswith('--', i):
            j = text.find('\n', i); i = len(text) if j < 0 else j
        else:
            c = text[i]; out.append(c)
            if c == '"' and (i == 0 or text[i-1] != '\\'): string = not string
            i += 1
    return ''.join(out)


def imports(data):
    result = []
    for line in no_comments(data.decode()).splitlines():
        line = line.strip()
        if not line or line in ('module', 'prelude'): continue
        match = re.match(r'^(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(.+?)\s*$', line)
        if not match: break
        result.extend(x for x in match.group(1).split()
                      if x != 'all' and re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*', x))
    return result


def relative_module(mod): return Path(*mod.split('.')).with_suffix('.lean')


def allowed_external(mod):
    packages = ('Mathlib', 'Lean', 'Init', 'Batteries', 'Aesop', 'Qq')
    return mod in packages or mod.startswith(tuple(name + '.' for name in packages))


def verify_upstream_evidence(evidence_root):
    roots = {}; blobs = {}; evidence = {}
    for namespace, info in UPSTREAM.items():
        docs = {}
        for suffix in ('commit', 'root-tree', 'subtree'):
            name = info['key'] + '-' + suffix + '.json'
            data = (evidence_root / name).read_bytes()
            evidence[name] = data; docs[suffix] = json.loads(data)
        commit, root, sub = (docs[k] for k in ('commit', 'root-tree', 'subtree'))
        require(commit['sha'] == info['commit'], 'Wrong upstream commit: ' + namespace)
        require(not root.get('truncated') and not sub.get('truncated'), 'Truncated Git tree evidence')
        require(root['sha'] == commit['tree']['sha'] == tree_hash(root['tree']),
                'Git root tree hash mismatch: ' + namespace)
        root_entries = {entry['path']: entry for entry in root['tree']}
        require(root_entries[namespace]['sha'] == sub['sha'], 'Wrong namespace subtree')
        direct = defaultdict(list); expected = {'': sub['sha']}
        for entry in sub['tree']:
            parent, _, leaf = entry['path'].rpartition('/')
            direct[parent].append(dict(entry, path=leaf))
            if entry['type'] == 'tree': expected[entry['path']] = entry['sha']
            else: blobs[namespace + '/' + entry['path']] = entry
        for directory, expected_hash in expected.items():
            require(tree_hash(direct[directory]) == expected_hash,
                    'Git subtree hash mismatch: ' + namespace + '/' + directory)
        roots[namespace] = root_entries
    return roots, blobs, evidence


def pristine_closure(inventory, blob_index):
    source = inventory / 'source'; old_index = load_json(inventory / 'import-graph-complete.json')['index']
    graph = {}; texts = {}; records = {}; external = set(); todo = list(ROOTS)
    while todo:
        mod = todo.pop()
        if mod in graph: continue
        require(mod not in EXCLUDED, 'An excluded convenience wrapper entered the closure')
        namespace = mod.split('.')[0]
        require(namespace in UPSTREAM, 'Unexpected local namespace: ' + mod)
        rel = relative_module(mod); key = rel.as_posix(); data = (source / rel).read_bytes()
        entry = blob_index[key]; indexed = old_index[mod]
        require(entry['type'] == 'blob' and entry['mode'] == '100644', 'Unexpected source mode: ' + mod)
        require(entry['sha'] == indexed['sha'] == git_hash('blob', data), 'Pristine Git blob mismatch: ' + mod)
        require(len(data) == entry['size'] == indexed['size'], 'Pristine size mismatch: ' + mod)
        if namespace == 'LeanCert':
            require(indexed.get('ref') == UPSTREAM[namespace]['commit'], 'LeanCert pin mismatch')
        deps = imports(data); local = [d for d in deps if d.startswith(('RiemannGaussian.', 'LeanCert.'))]
        graph[mod] = local; texts[mod] = data; todo.extend(local)
        external.update(d for d in deps if d not in local)
        records[mod] = dict(repository=UPSTREAM[namespace]['repository'],
            commit=UPSTREAM[namespace]['commit'], path=key, git_blob_sha1=entry['sha'],
            original_sha256=digest(data), original_bytes=len(data), original_imports=deps)
    for namespace, info in UPSTREAM.items():
        require(sum(m.startswith(namespace + '.') for m in graph) == info['count'],
                'Unexpected module count for ' + namespace)
    require(len(graph) == 635, 'The selected closure must contain exactly 635 modules')
    require(all(allowed_external(m) for m in external), 'Unexpected external dependency')
    return graph, texts, records, external


def licenses_and_configs(inventory, root_entries):
    files = {}; records = {}
    for namespace, info in UPSTREAM.items():
        for name in ('LICENSE', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain'):
            data = (inventory / 'source' / (info['config_prefix'] + name)).read_bytes()
            expected = root_entries[namespace][name]
            require(git_hash('blob', data) == expected['sha'] and len(data) == expected['size'],
                    'Upstream license/configuration Git blob mismatch: ' + namespace + '/' + name)
            key = namespace + '/' + name; files[key] = data
            records[key] = dict(git_blob_sha1=expected['sha'], sha256=digest(data), bytes=len(data),
                                repository=info['repository'], commit=info['commit'])
    return files, records


def reconstruct(mod, original, rules, file_patches):
    text = original.decode(); counts = {}
    for old, new in rules:
        text, number = re.subn(r'\b' + re.escape(old) + r'\b', new, text)
        if number: counts[old + ' -> ' + new] = number
    for patch in file_patches.get(mod, []):
        require(text.count(patch['old']) == patch['expected_count'], 'Compatibility patch count mismatch: ' + mod)
        text = text.replace(patch['old'], patch['new'])
    return text.encode(), counts


def unified(old, new, before, after):
    return ''.join(difflib.unified_diff(old.decode().splitlines(True), new.decode().splitlines(True),
                                      fromfile=before, tofile=after))


def write_bytes(root, relative, data):
    path = root / relative; path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data); path.chmod(0o644)


def write_json(root, relative, data):
    write_bytes(root, relative, (json.dumps(data, indent=2, sort_keys=True) + '\n').encode())


def fill_template(name, values):
    text = (HERE / name).read_text()
    for key, value in values.items(): text = text.replace('@' + key + '@', str(value))
    require(not re.search(r'@[A-Z_]+@', text), 'Unresolved template placeholder: ' + name)
    return text.encode()


def visible_replay_processes(replay):
    found = []
    for p in Path('/proc').iterdir():
        if not p.name.isdigit() or int(p.name) == os.getpid(): continue
        try:
            args = (p / 'cmdline').read_bytes().decode(errors='replace').split('\0')
            cwd = (p / 'cwd').resolve()
        except (OSError, RuntimeError): continue
        for arg in args:
            name = Path(arg).name
            if name.startswith('replay') and name.endswith('.py'):
                script = (Path(arg) if Path(arg).is_absolute() else cwd / arg).resolve()
                if script.parent == replay: found.append(int(p.name)); break
            if name == 'lean' and (cwd == replay or any(str(replay) in word for word in args)):
                found.append(int(p.name)); break
    return found


def stage(args, graph, originals, records, external, evidence, configs, config_records):
    destination = args.stage.resolve(); replay = args.replay.resolve()
    generators = {name: (HERE / name).read_bytes() for name in
                  ('stage_coarse_pnt.py', 'README.coarse.template.md', 'PROVENANCE.coarse.template.md')}
    require(args.confirm_replay_complete, '--stage requires --confirm-replay-complete')
    require(not destination.exists(), 'Destination already exists; no overwrite is allowed')
    for protected in (PUBLISHED.resolve(), args.inventory.resolve(), replay):
        require(destination != protected and protected not in destination.parents
                and destination not in protected.parents, 'Unsafe staging destination')
    # Opening read-only does not create or modify the live scheduler's lock.
    with (replay / 'replay-parallel.lock').open('rb') as lock:
        try: fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError: raise RuntimeError('Replay is active; no source snapshot was taken')
        require(not visible_replay_processes(replay), 'A legacy replay/compiler is still visible')
        names = ('replay-report.json', 'build-metadata.json', 'source-sha256.json',
                 'effective-source-sha256.json', 'compatibility-manifest.json',
                 'compatibility-file-patches.json', 'compatibility-token-replacements.json')
        controls = {name: (replay / name).read_bytes() for name in names}
        reports = {name: json.loads(data) for name, data in controls.items()}
        report = reports['replay-report.json']; metadata = reports['build-metadata.json']
        require(report.get('complete') is True and not report.get('running'), 'Replay has not completed cleanly')
        external_digest = report.get('external_cache_digest')
        require(isinstance(external_digest, str) and re.fullmatch(r'[0-9a-f]{64}', external_digest),
                'Completed replay has no explicit external-cache digest')
        coverage_snapshot = None
        coverage_names = None
        if report.get('external_cache_coverage_path') is not None:
            coverage_path = Path(report['external_cache_coverage_path']).resolve()
            require(coverage_path.parent == replay, 'External coverage file is outside the replay directory')
            coverage_bytes = coverage_path.read_bytes()
            require(digest(coverage_bytes) == report.get('external_cache_coverage_sha256'),
                    'External coverage file hash mismatch')
            coverage_names = json.loads(coverage_bytes)
            require(isinstance(coverage_names, list)
                    and all(isinstance(m, str) and allowed_external(m) for m in coverage_names)
                    and len(set(coverage_names)) == len(coverage_names),
                    'Invalid external coverage list')
            require(sorted(coverage_names) == report.get('external_cache_coverage_modules'),
                    'External coverage report/list mismatch')
            coverage_snapshot = (coverage_path, coverage_bytes)
        require(not report.get('missing_local') and not report.get('missing_external_olean'), 'Replay dependencies are incomplete')
        results = {item['module']: item for item in report['results']}
        require(all(results.get(m, {}).get('status') in ('passed', 'cached') for m in graph),
                'Some selected module has no successful final replay result')
        require(Path(report['source_root']).resolve() == (args.inventory / 'source').resolve(),
                'Replay provenance refers to a different pristine source root')
        rules = []; seen = {}
        for edit in reports['compatibility-manifest.json'].get('source_edits', []):
            for old, new in edit.get('replacements', {}).items():
                require(old not in seen or seen[old] == new, 'Conflicting global patch rules')
                if old not in seen: rules.append((old, new)); seen[old] = new
        file_patches = reports['compatibility-file-patches.json']; adapted = {}; adapted_graph = {}
        global_counts = {}; changed = []; patch_text = []; notice_patch = []; staged = {}
        for mod in graph:
            text, counts = reconstruct(mod, originals[mod], rules, file_patches)
            require((replay / relative_module(mod)).read_bytes() == text, 'Unrecorded source change: ' + mod)
            require(reports['source-sha256.json'][mod] == digest(originals[mod]), 'Pristine replay hash mismatch: ' + mod)
            require(reports['effective-source-sha256.json'][mod] == digest(text), 'Adapted replay hash mismatch: ' + mod)
            require(reports['compatibility-token-replacements.json'].get(mod, {}) == counts,
                    'Global replacement accounting mismatch: ' + mod)
            # Copyright blocks must remain exactly as upstream supplied them.
            prefix = originals[mod].split(b'-/', 1)[0]
            if b'Copyright' in prefix:
                require(text.startswith(prefix + b'-/'), 'Copyright header changed: ' + mod)
            deps = imports(text); local = [d for d in deps if d.startswith(('RiemannGaussian.', 'LeanCert.'))]
            require(all(d in graph and d not in EXCLUDED for d in local), 'Adapted closure changed: ' + mod)
            require('Mathlib.Basic.Real.Basic' not in deps, 'Retired Mathlib shim import remains')
            adapted[mod] = text; adapted_graph[mod] = local; global_counts[mod] = counts
            packaged = text
            if text != originals[mod]:
                changed.append(mod); packaged += NOTICE.encode()
                patch_text.append(unified(originals[mod], text, 'upstream/' + records[mod]['path'],
                                          'adapted/' + records[mod]['path']))
                notice_patch.append(unified(text, packaged, 'adapted/' + records[mod]['path'],
                                            'staged/' + records[mod]['path']))
            staged[mod] = packaged
            records[mod].update(adapted_sha256=digest(text), adapted_bytes=len(text),
                staged_sha256=digest(packaged), staged_bytes=len(packaged), adapted_imports=deps,
                global_replacements=counts, file_patches=file_patches.get(mod, []),
                packaging_notice_added=(text != originals[mod]))
        # Recompute the exact recursive key used by both replay harnesses.
        fingerprints = {}
        for mod in TopologicalSorter(adapted_graph).static_order():
            fingerprints[mod] = digest(json.dumps([digest(adapted[mod]),
                [(d, fingerprints[d]) for d in adapted_graph[mod]], FINGERPRINT_SALT], sort_keys=True).encode())
            require(metadata.get(mod, {}).get('fingerprint') == fingerprints[mod], 'Stale replay output: ' + mod)
            olean = replay / 'build/lib/lean' / relative_module(mod).with_suffix('.olean')
            data = olean.read_bytes(); require(bool(data), 'Empty compiled output: ' + mod)
            h = digest(data)
            require(metadata[mod].get('olean_sha256') == h, 'Missing or mismatched compiled output hash: ' + mod)
            require(metadata[mod].get('external_cache_digest') == external_digest,
                    'External-cache identity mismatch: ' + mod)
            records[mod].update(replay_fingerprint=fingerprints[mod], replay_olean_sha256=h,
                                replay_status=results[mod]['status'])
        # Verify the patched graph is exactly the roots' transitive closure,
        # rather than merely a subset of the original source inventory.
        reached = set(); todo = list(ROOTS)
        while todo:
            mod = todo.pop()
            if mod in reached: continue
            reached.add(mod); todo.extend(adapted_graph[mod])
        require(reached == set(graph), 'Adapted graph contains unnecessary source modules')
        actual_external = sorted({d for rec in records.values() for d in rec['adapted_imports'] if d not in graph})
        require(all(allowed_external(m) for m in actual_external),
                'An unexpected external dependency was introduced by a compatibility patch')
        if coverage_names is not None:
            require(set(actual_external) <= set(coverage_names), 'Coverage omits an actual external import')
            require(actual_external == report.get('external_import_modules'),
                    'Actual external imports disagree with replay report')
        provenance = dict(schema=1, roots=list(ROOTS), excluded_roots=list(EXCLUDED),
            upstreams=UPSTREAM, module_count=len(graph), changed_module_count=len(changed),
            toolchain='leanprover/lean4:v4.33.1', mathlib_commit='0df444a360eaa60ab8c11dca51a86af692955474',
            generated_utc=datetime.now(timezone.utc).isoformat(), modules=records,
            external_imports=actual_external, license_and_configuration_files=config_records,
            external_cache_coverage_sha256=(digest(coverage_snapshot[1]) if coverage_snapshot else None),
            staging_generator_sha256={name: digest(data) for name, data in generators.items()},
            replay_control_sha256={name: digest(data) for name, data in controls.items()},
            validation=dict(pristine_git_blobs_and_tree_paths=True, exact_patch_reconstruction=True,
                recursive_replay_fingerprints=True, selected_replay_complete=True,
                source_packaging_changes='Only the explicitly recorded porting-notice comments',
                final_normal_lake_gate='Required after integration; not performed by this script',
                transitive_axiom_audit='Required after integration; not inferred from source scanning'))
        destination.parent.mkdir(parents=True, exist_ok=True)
        temp = Path(tempfile.mkdtemp(prefix='.explicit-pnt-stage-', dir=destination.parent))
        try:
            for mod, data in staged.items(): write_bytes(temp, relative_module(mod), data)
            for key, data in configs.items():
                namespace, name = key.split('/', 1)
                if name == 'LICENSE':
                    write_bytes(temp, namespace + '/LICENSE', data)
                    write_bytes(temp, 'LICENSE.' + namespace, data)
                else: write_bytes(temp, 'provenance/upstream-config/' + key, data)
            for name, data in evidence.items(): write_bytes(temp, 'provenance/git/' + name, data)
            for name, data in generators.items(): write_bytes(temp, 'provenance/staging-tools/' + name, data)
            for name, data in controls.items():
                # Filter module-indexed records to the exact selected closure.
                if name in ('build-metadata.json', 'source-sha256.json', 'effective-source-sha256.json',
                            'compatibility-file-patches.json', 'compatibility-token-replacements.json'):
                    obj = json.loads(data); obj = {m: obj[m] for m in graph if m in obj}
                    write_json(temp, 'provenance/replay/' + name, obj)
                else: write_bytes(temp, 'provenance/replay/' + name, data)
            if coverage_snapshot is not None:
                write_bytes(temp, 'provenance/replay/external-cache-coverage.json', coverage_snapshot[1])
            for p in sorted(replay.glob('replay*.py')):
                write_bytes(temp, 'provenance/replay-tools/' + p.name, p.read_bytes())
            reviewed = replay / 'parallel-reviewed-sha256.txt'
            if reviewed.exists(): write_bytes(temp, 'provenance/replay-tools/' + reviewed.name, reviewed.read_bytes())
            write_json(temp, 'provenance/manifest.json', provenance)
            write_json(temp, 'provenance/import-graph.json', adapted_graph)
            write_json(temp, 'provenance/global-patch-rules.json', rules)
            write_bytes(temp, 'provenance/patches/upstream-to-adapted.patch', ''.join(patch_text).encode())
            write_bytes(temp, 'provenance/patches/adapted-to-staged-notices.patch', ''.join(notice_patch).encode())
            write_bytes(temp, 'provenance/SOURCES.txt', ''.join(m + '\n' for m in sorted(graph)).encode())
            values = dict(MODULE_COUNT=len(graph), CHANGED_COUNT=len(changed),
                          SOURCE_BYTES=sum(map(len, staged.values())))
            write_bytes(temp, 'README.md', fill_template('README.coarse.template.md', values))
            write_bytes(temp, 'PROVENANCE.md', fill_template('PROVENANCE.coarse.template.md', values))
            # Refuse a torn snapshot even if a legacy writer ignored the lock.
            for name, data in controls.items():
                require((replay / name).read_bytes() == data, 'Replay changed during staging: ' + name)
            if coverage_snapshot is not None:
                require(coverage_snapshot[0].read_bytes() == coverage_snapshot[1],
                        'External coverage file changed during staging')
            for mod, data in adapted.items():
                require((replay / relative_module(mod)).read_bytes() == data, 'Adapted source changed during staging')
            for name, data in generators.items():
                require((HERE / name).read_bytes() == data, 'Staging generator changed during execution')
            require(not destination.exists(), 'Destination appeared during staging')
            os.rename(temp, destination)
        except BaseException:
            shutil.rmtree(temp, ignore_errors=True); raise
    print(json.dumps(dict(staged=str(destination), modules=len(graph), changed=len(changed),
                          normal_lake_gate='pending', transitive_axiom_audit='pending'), indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inventory', type=Path, default=INVENTORY)
    parser.add_argument('--replay', type=Path, default=REPLAY)
    parser.add_argument('--evidence-root', type=Path, default=HERE / 'upstream-evidence')
    parser.add_argument('--stage', type=Path)
    parser.add_argument('--confirm-replay-complete', action='store_true')
    args = parser.parse_args()
    roots, blobs, evidence = verify_upstream_evidence(args.evidence_root)
    graph, originals, records, external = pristine_closure(args.inventory, blobs)
    configs, config_records = licenses_and_configs(args.inventory, roots)
    print(json.dumps(dict(mode='stage' if args.stage else 'read-only-plan', roots=ROOTS,
        modules=len(graph), RiemannGaussian=635, LeanCert=0, original_bytes=sum(map(len, originals.values())),
        excluded=EXCLUDED, pristine_blobs_verified=True, git_trees_verified=True,
        pinned_licenses_verified=True), indent=2))
    if args.stage: stage(args, graph, originals, records, external, evidence, configs, config_records)


if __name__ == '__main__': main()
