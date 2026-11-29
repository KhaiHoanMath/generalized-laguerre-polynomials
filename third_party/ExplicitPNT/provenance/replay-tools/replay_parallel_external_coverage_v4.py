#!/usr/bin/env python3
"""Dependency-checked, single-writer replay with optional two-worker execution.

This is an opt-in replacement for replay.py, not a second cooperating writer.
Before using --build, pause and OBSERVE THE EXIT of the legacy replay, then
remove PAUSE_REPLAY and pass --confirm-drained-handover. A process scan cannot
prove exclusivity across PID namespaces; the explicit handover is essential.
The lock below excludes other instances of this scheduler only.

Pinned external caches and their overlay must remain fixed during a run.
Original sources and file patches are read, not edited. Effective source
copies, outputs, logs, and metadata live only below HERE. No Lake command is
ever invoked. One scheduler owns metadata; compiler workers only write unique
staging outputs and logs. Successful outputs are atomically published before
their dependants are released. The legacy fingerprint algorithm is retained.

Default concurrency is one. --jobs 2 permits two dependency-ready Lean jobs,
each with -j1 -M4800 and a 120-second default timeout (maximum 1200 seconds).
A 6000MiB compiler cap is permitted only with --jobs 1. Memory pressure cancels
the newest worker, discards its staging output, and permanently reduces this
run to one worker; the cancelled module gets one sequential retry by default.
PAUSE_REPLAY stops launches, drains active jobs, saves metadata, and exits.
An optional immutable external-coverage list may retain a verified superset
of direct external imports when restricting targets; every covered artifact
is checked, and a coverage list omitting any actual import is rejected.
"""
from pathlib import Path
from graphlib import TopologicalSorter
from dataclasses import dataclass
import argparse
import fcntl
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import uuid

HERE = Path(__file__).resolve().parent
LEAN = Path('/workspace/scratch/b91abf527ab6/tooling/lean-4.33.1-linux/bin/lean')
CACHE_ROOT = Path('/workspace/scratch/b91abf527ab6/generalized-laguerre-polynomials/.lake/packages')
PUBLISHED = CACHE_ROOT.parents[1]
# This opaque compatibility identifier MUST match replay.py byte for byte.
FINGERPRINT_SALT = 'Lean4.33.1;Mathlib0df444a;Basic.Real.Basic-shim-v1'
GLOBAL_PATCHES = (
    ('ite_eq_left', 'if_pos'), ('ite_eq_right', 'if_neg'),
    ('logDeriv_fun_mul', 'logDeriv_mul'),
    ('logDeriv_fun_div', 'logDeriv_div'),
    ('logDeriv_fun_prod', 'logDeriv_prod'),
)
MIB = 1024 * 1024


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


def imports_text(text):
    ans = []
    for line in no_comments(text).splitlines():
        line = line.strip()
        if not line or line in ('module', 'prelude'): continue
        m = re.match(r'^(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(.+?)\s*$', line)
        if not m: break
        ans += [x for x in m.group(1).split() if x != 'all'
                and re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*', x)]
    return ans


def sha256(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for part in iter(lambda: f.read(1024 * 1024), b''): h.update(part)
    return h.hexdigest()


def atomic_bytes(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, name = tempfile.mkstemp(prefix='.' + path.name + '.', dir=path.parent)
    try:
        with os.fdopen(fd, 'wb') as f:
            f.write(data); f.flush(); os.fsync(f.fileno())
        os.replace(name, path)
    finally:
        if os.path.exists(name): os.unlink(name)


def atomic_json(path, value):
    atomic_bytes(path, (json.dumps(value, indent=2) + '\n').encode())


def stamp(path):
    st = path.stat()
    return st.st_size, st.st_mtime_ns


def effective_text(mod, data, file_patches):
    content = data.decode(); counts = {}
    for old, new in GLOBAL_PATCHES:
        content, n = re.subn(r'\b' + old + r'\b', new, content)
        if n: counts[old + ' -> ' + new] = n
    for patch in file_patches.get(mod, []):
        if content.count(patch['old']) != patch['expected_count']:
            raise RuntimeError(('patch mismatch', mod, patch))
        content = content.replace(patch['old'], patch['new'])
    return content, counts


def discover(src, targets, file_patches):
    graph = {}; missing = set(); external = set(); todo = list(targets)
    originals = {}; effective = {}; texts = {}; replacements = {}; total_bytes = 0
    while todo:
        mod = todo.pop()
        if mod in graph or mod in missing: continue
        if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*', mod):
            raise ValueError('Invalid module name: ' + mod)
        p = src.joinpath(*mod.split('.')).with_suffix('.lean')
        if not p.exists(): missing.add(mod); continue
        data = p.read_bytes(); total_bytes += len(data)
        text, counts = effective_text(mod, data, file_patches)
        # Import patches are applied BEFORE dependency discovery.
        deps = imports_text(text)
        local = [d for d in deps if d.startswith(('RiemannGaussian.', 'LeanCert.'))]
        graph[mod] = local; todo.extend(local)
        external.update(d for d in deps if d not in local)
        originals[mod] = hashlib.sha256(data).hexdigest()
        effective[mod] = hashlib.sha256(text.encode()).hexdigest()
        texts[mod] = text
        if counts: replacements[mod] = counts
    return graph, missing, external, originals, effective, texts, replacements, total_bytes


def select_external_coverage(external, path):
    if path is None:
        return set(external), None
    data = path.read_bytes()
    names = json.loads(data)
    if (not isinstance(names, list) or any(not isinstance(m, str) or
            not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*', m) or
            m in ('RiemannGaussian', 'LeanCert') or
            m.startswith(('RiemannGaussian.', 'LeanCert.')) for m in names)):
        raise ValueError('External coverage must be a list of external module names.')
    coverage = set(names)
    if len(coverage) != len(names):
        raise ValueError('External coverage must not contain duplicate modules.')
    if not external <= coverage:
        raise ValueError('External coverage omits actual imports: ' +
                         ', '.join(sorted(external - coverage)))
    return coverage, hashlib.sha256(data).hexdigest()


def process_conflicts():
    """Best effort only: the confirmed legacy handover remains mandatory."""
    found = []
    for p in Path('/proc').iterdir():
        if not p.name.isdigit() or int(p.name) == os.getpid(): continue
        try:
            words = (p / 'cmdline').read_bytes().decode(errors='replace').split('\0')
            cwd = (p / 'cwd').resolve()
        except (OSError, RuntimeError): continue
        names = {Path(w).name for w in words if w}
        scheduler_names = {'replay.py', 'replay_parallel.py'}
        scheduler_paths = {HERE / name for name in scheduler_names}
        absolute_scheduler_argument = any(
            (Path(w) if Path(w).is_absolute() else cwd / w).resolve() in scheduler_paths
            for w in words if w and Path(w).name in scheduler_names)
        if (cwd == HERE and (scheduler_names & names)) or absolute_scheduler_argument:
            found.append({'pid': int(p.name), 'kind': 'replay'})
        elif 'lean' in names and (cwd == HERE or any(str(HERE) in w for w in words)):
            found.append({'pid': int(p.name), 'kind': 'lean'})
    return found


def memory_available():
    """Available bytes, capped by cgroup v2 headroom when it is exposed."""
    try:
        fields = dict(line.split(':', 1) for line in Path('/proc/meminfo').read_text().splitlines())
        available = int(fields['MemAvailable'].split()[0]) * 1024
    except (OSError, KeyError, ValueError): return None
    try:
        for line in Path('/proc/self/cgroup').read_text().splitlines():
            if line.startswith('0::'):
                cg = Path('/sys/fs/cgroup') / line[3:].lstrip('/')
                current = int((cg / 'memory.current').read_text().strip())
                for name in ('memory.max', 'memory.high'):
                    value = (cg / name).read_text().strip()
                    if value != 'max': available = min(available, max(0, int(value) - current))
    except (OSError, ValueError): pass
    return available


def process_tree_rss(pid):
    """Include child processes, but not duplicate thread RSS."""
    todo = [pid]; seen = set(); rss = 0; complete = True
    while todo:
        p = todo.pop()
        if p in seen: continue
        seen.add(p)
        try:
            text = Path(f'/proc/{p}/status').read_text()
            match = re.search(r'^VmRSS:\s+(\d+)\s+kB', text, re.M)
            if match: rss += int(match.group(1)) * 1024
            else: complete = False
            child_path = Path(f'/proc/{p}/task/{p}/children')
            if child_path.exists(): todo.extend(map(int, child_path.read_text().split()))
        except (OSError, ValueError): complete = False
    return rss, complete


@dataclass
class Job:
    module: str
    process: object
    started: float
    log: Path
    stream: object
    staging: Path
    output: Path
    attempt: int


def terminate_job(job):
    # start_new_session=True makes this process group private to the job.
    if job.process.poll() is None:
        try: os.killpg(job.process.pid, signal.SIGTERM)
        except ProcessLookupError: pass
        try: job.process.wait(timeout=3)
        except subprocess.TimeoutExpired:
            try: os.killpg(job.process.pid, signal.SIGKILL)
            except ProcessLookupError: pass
            job.process.wait(timeout=5)


class Scheduler:
    def __init__(self, args, graph, order, effective, fingerprints, external_files,
                 external_digest, patch_path, patch_digest, report, metadata):
        self.args = args; self.graph = graph; self.order = order
        self.effective = effective; self.fingerprints = fingerprints
        self.external_files = external_files; self.external_digest = external_digest
        self.patch_path = patch_path; self.patch_digest = patch_digest
        self.coverage_path = args.external_coverage
        self.coverage_digest = report['external_cache_coverage_sha256']
        self.report = report; self.metadata = metadata
        self.out = HERE / 'build/lib/lean'; self.logs = HERE / 'logs'
        self.metadata_path = HERE / 'build-metadata.json'
        self.pending = set(order); self.done = set(); self.bad = set(); self.running = {}
        self.outcomes = {}; self.verified_outputs = {}; self.invocations = {}; self.retries = {}
        self.attempted = set(); self.failures = 0; self.concurrency = args.jobs
        self.run_id = uuid.uuid4().hex[:12]; self.stop_reason = None
        self.signal_requested = False; self.force_cancel = False; self.wait_started = None
        self.env = os.environ.copy(); self.env['LEAN_PATH'] = os.pathsep.join(map(str, [self.out] + args.caches))
        self.report['attempts'] = []; self.report['resource_events'] = []
        self.report['jobs_requested'] = args.jobs

    def artifact(self, mod):
        return self.out.joinpath(*mod.split('.')).with_suffix('.olean')

    def source(self, mod):
        return HERE.joinpath(*mod.split('.')).with_suffix('.lean')

    def save(self):
        self.report['results'] = [self.outcomes[m] for m in self.order if m in self.outcomes]
        self.report['running'] = [dict(module=j.module, pid=j.process.pid, log=str(j.log))
                                  for j in self.running.values()]
        self.report['jobs_effective'] = self.concurrency
        self.report['attempted'] = len(self.attempted)
        if self.stop_reason: self.report['stop_reason'] = self.stop_reason
        # Output publication precedes metadata; a crash between these writes
        # leaves an uncached output, never a false completed dependency.
        atomic_json(self.metadata_path, self.metadata)
        atomic_json(HERE / 'replay-report.json', self.report)

    def inputs_unchanged(self):
        digest = sha256(self.patch_path) if self.patch_path.exists() else None
        if digest != self.patch_digest: return False
        if self.coverage_path is not None:
            try:
                if sha256(self.coverage_path) != self.coverage_digest: return False
            except OSError: return False
        for path, expected_hash, expected_stamp in self.external_files.values():
            try:
                if stamp(path) != expected_stamp and sha256(path) != expected_hash: return False
            except OSError: return False
        return True

    def dependency_outputs_valid(self, mod):
        for dep in self.graph[mod]:
            if dep not in self.done: return False
            expected_hash, expected_stamp = self.verified_outputs[dep]
            p = self.artifact(dep)
            try:
                if stamp(p) != expected_stamp and sha256(p) != expected_hash: return False
            except OSError: return False
        return True

    def cached(self, mod):
        # A copied source is an input even when its output is already cached.
        # Do not silently accept a source edit made after initial preparation.
        if sha256(self.source(mod)) != self.effective[mod]:
            raise RuntimeError('Effective source changed before cache validation: ' + mod)
        p = self.artifact(mod); meta = self.metadata.get(mod, {})
        if not self.args.resume or not p.is_file() or p.stat().st_size == 0: return False
        if meta.get('fingerprint') != self.fingerprints[mod]: return False
        if meta.get('external_cache_digest', self.external_digest) != self.external_digest: return False
        digest = sha256(p)
        if meta.get('olean_sha256', digest) != digest: return False
        # Legacy entries acquire an output hash, without changing their
        # source/dependency fingerprint or discarding previously checked work.
        meta.update(olean_sha256=digest, external_cache_digest=self.external_digest)
        self.metadata[mod] = meta
        self.verified_outputs[mod] = digest, stamp(p)
        self.pending.remove(mod); self.done.add(mod)
        self.outcomes[mod] = {'module': mod, 'status': 'cached'}
        return True

    def launch(self, mod):
        if sha256(self.source(mod)) != self.effective[mod]:
            raise RuntimeError('Effective source changed before launch: ' + mod)
        if not self.dependency_outputs_valid(mod):
            raise RuntimeError('A completed dependency changed: ' + mod)
        p = self.artifact(mod); p.parent.mkdir(parents=True, exist_ok=True)
        # Invalidate the old cache record before any replacement compilation.
        self.metadata.pop(mod, None); self.save()
        if p.exists(): p.unlink()
        attempt = self.invocations.get(mod, 0) + 1; self.invocations[mod] = attempt
        staging = Path(tempfile.mkdtemp(prefix=mod + '.', dir=HERE / 'staging'))
        output = staging / 'output.olean'
        log = self.logs / f'{mod}.{self.run_id}.attempt{attempt}.log'
        stream = log.open('w')
        cmd = [str(LEAN), '-j1', f'-M{self.args.memory}', f'--root={HERE}', '-o', str(output), str(self.source(mod))]
        try:
            process = subprocess.Popen(cmd, cwd=HERE, env=self.env, stdout=stream,
                                       stderr=subprocess.STDOUT, start_new_session=True)
        except BaseException:
            stream.close(); shutil.rmtree(staging, ignore_errors=True); raise
        self.running[mod] = Job(mod, process, time.monotonic(), log, stream, staging, output, attempt)
        self.attempted.add(mod); self.wait_started = None
        print(json.dumps({'module': mod, 'status': 'running', 'pid': process.pid,
                          'attempt': attempt, 'log': str(log)}), flush=True)
        self.save()

    def finish(self, mod, status=None):
        job = self.running.pop(mod)
        if status is not None: terminate_job(job)
        code = job.process.wait()
        job.stream.close()
        status = status or ('passed' if code == 0 else 'failed')
        seconds = round(time.monotonic() - job.started, 2)
        if status == 'passed':
            if (not job.output.is_file() or job.output.stat().st_size == 0
                    or sha256(self.source(mod)) != self.effective[mod]
                    or not self.dependency_outputs_valid(mod) or not self.inputs_unchanged()):
                status = 'invalid-output-or-input-change'
            else:
                # No dependency can be released until this exact successful
                # compiler output has replaced the final path atomically.
                digest = sha256(job.output)
                os.replace(job.output, self.artifact(mod))
                self.metadata[mod] = dict(fingerprint=self.fingerprints[mod], seconds=seconds,
                                         olean_sha256=digest, external_cache_digest=self.external_digest)
                self.verified_outputs[mod] = digest, stamp(self.artifact(mod))
        item = dict(module=mod, status=status, exit=code, seconds=seconds,
                    log=str(job.log), attempt=job.attempt)
        self.report['attempts'].append(item)
        # Keep the legacy per-module log name as a completed-attempt snapshot.
        atomic_bytes(self.logs / (mod + '.log'), job.log.read_bytes())
        shutil.rmtree(job.staging, ignore_errors=True)
        if status == 'passed':
            self.pending.remove(mod); self.done.add(mod); self.outcomes[mod] = item
        elif status == 'resource-cancelled' and self.retries.get(mod, 0) < self.args.resource_retries:
            self.retries[mod] = self.retries.get(mod, 0) + 1
            # Stay pending. No result/cache/dependency completion is published.
            self.metadata.pop(mod, None)
        else:
            self.pending.remove(mod); self.bad.add(mod); self.outcomes[mod] = item
            self.metadata.pop(mod, None); self.failures += 1
            archive = HERE / 'failure-archive'; archive.mkdir(exist_ok=True)
            shutil.copyfile(job.log, archive / (mod + '.' + self.effective[mod][:12] +
                            '.' + self.run_id + f'.attempt{job.attempt}.log'))
        print(json.dumps(item), flush=True)
        self.save()

    def resources(self):
        rss = 0; complete = True
        for job in self.running.values():
            if job.process.poll() is not None: continue
            value, valid = process_tree_rss(job.process.pid); rss += value; complete &= valid
        return memory_available(), rss, complete

    def note_pressure(self, available, rss):
        self.concurrency = 1
        event = dict(available_mb=None if available is None else round(available / MIB, 1),
                     aggregate_rss_mb=round(rss / MIB, 1), action='sequential-fallback')
        self.report['resource_events'].append(event); print(json.dumps(event), flush=True)

    def run(self):
        self.out.mkdir(parents=True, exist_ok=True); self.logs.mkdir(exist_ok=True)
        (HERE / 'staging').mkdir(exist_ok=True)
        try:
            while self.pending or self.running:
                if (HERE / 'PAUSE_REPLAY').exists() or self.signal_requested:
                    self.stop_reason = 'paused'
                    self.report['paused_at_module'] = next((m for m in self.order if m in self.pending), None)
                if self.force_cancel:
                    for mod in list(self.running): self.finish(mod, 'interrupted')
                # Collect completed jobs before releasing any new dependency.
                for mod, job in list(self.running.items()):
                    if job.process.poll() is not None: self.finish(mod)
                    elif time.monotonic() - job.started >= self.args.timeout: self.finish(mod, 'timeout')
                available, rss, rss_complete = self.resources()
                pressure = (available is None or available < self.args.min_available_mb * MIB
                            or rss > self.args.max_aggregate_rss_mb * MIB)
                if self.running and pressure:
                    self.note_pressure(available, rss)
                    newest = max(self.running, key=lambda m: self.running[m].started)
                    self.finish(newest, 'resource-cancelled')
                    # Wait until the cancelled process group has really exited
                    # before measuring again or considering its sequential retry.
                    continue
                # A transient RSS sampling race only defers new launches.
                # Permanent sequential fallback requires actual pressure.
                if self.failures >= self.args.max_failures and not self.stop_reason:
                    self.stop_reason = 'failure-limit'
                # Failure propagation never calls a blocked module "done".
                changed = True
                while changed:
                    changed = False
                    for mod in self.order:
                        if mod in self.pending and mod not in self.running and any(d in self.bad for d in self.graph[mod]):
                            self.pending.remove(mod); self.bad.add(mod)
                            self.outcomes[mod] = {'module': mod, 'status': 'blocked'}; changed = True
                if self.stop_reason:
                    if not self.running: break
                    time.sleep(self.args.poll_seconds); continue
                if not self.inputs_unchanged():
                    self.stop_reason = 'input-manifest-or-external-cache-changed'; continue
                launched = False; made_progress = False
                # Retried modules are first, but only after all dependencies are
                # completed, with a single effective worker after cancellation.
                ready = [m for m in self.order if m in self.pending and m not in self.running
                         and all(d in self.done for d in self.graph[m])]
                ready.sort(key=lambda m: (m not in self.retries, self.order.index(m)))
                for mod in ready:
                    if (HERE / 'PAUSE_REPLAY').exists() or self.signal_requested:
                        self.stop_reason = 'paused'; break
                    if not self.dependency_outputs_valid(mod):
                        self.stop_reason = 'completed-dependency-changed'; break
                    if self.cached(mod): made_progress = True; continue
                    if mod not in self.attempted and len(self.attempted) >= self.args.limit: continue
                    if len(self.running) >= self.concurrency: break
                    available, rss, rss_complete = self.resources()
                    # Reserve one full compiler cap plus system headroom for
                    # every launch. If measuring a worker fails, never add one.
                    launch_ok = (available is not None and available >=
                                 (self.args.min_available_mb + self.args.memory) * MIB
                                 and rss <= self.args.max_aggregate_rss_mb * MIB
                                 and (not self.running or rss_complete))
                    if not launch_ok: break
                    self.launch(mod); launched = True
                if made_progress: self.save(); self.wait_started = None
                if not self.running:
                    remaining_ready = [m for m in self.pending if all(d in self.done for d in self.graph[m])]
                    if not self.pending: break
                    if not remaining_ready:
                        self.stop_reason = 'no-ready-module'; break
                    if all(m not in self.attempted for m in remaining_ready) and len(self.attempted) >= self.args.limit:
                        self.stop_reason = 'attempt-limit'; break
                    if not made_progress and not launched:
                        if self.wait_started is None: self.wait_started = time.monotonic()
                        if time.monotonic() - self.wait_started >= self.args.resource_wait_seconds:
                            self.stop_reason = 'insufficient-memory-at-clean-boundary'; break
                if not launched and not made_progress: time.sleep(self.args.poll_seconds)
            self.report['complete'] = len(self.done) == len(self.graph) and not self.bad
        finally:
            # An unexpected Python exception cannot leave orphan compilers
            # racing a future writer. Kill ALL workers before any fallible
            # log/archive/metadata I/O, including if the filesystem is full.
            unfinished = list(self.running.items()); cleanup_errors = []
            for mod, job in unfinished:
                try: terminate_job(job)
                except BaseException as exc:
                    cleanup_errors.append({'module': mod, 'termination_error': repr(exc)})
            for mod, job in unfinished:
                try: self.finish(mod, 'interrupted')
                except BaseException as exc:
                    cleanup_errors.append({'module': mod, 'report_error': repr(exc)})
                    self.running.pop(mod, None); self.metadata.pop(mod, None)
                    try: job.stream.close()
                    except OSError: pass
                    shutil.rmtree(job.staging, ignore_errors=True)
            if cleanup_errors:
                self.report['cleanup_errors'] = cleanup_errors
                self.report['complete'] = False
                self.stop_reason = 'cleanup-error'
            self.save()
        print(json.dumps({'attempted': len(self.attempted),
                          'passed': sum(x['status'] == 'passed' for x in self.outcomes.values()),
                          'failed_or_timeout': sum(x['status'] not in ('passed', 'cached', 'blocked')
                                                   for x in self.outcomes.values()),
                          'blocked': sum(x['status'] == 'blocked' for x in self.outcomes.values()),
                          'complete': self.report.get('complete', False),
                          'stop_reason': self.stop_reason}), flush=True)
        return 0 if self.report.get('complete') or self.stop_reason in ('paused', 'attempt-limit') else 1


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source-root', type=Path, required=True)
    ap.add_argument('--external-coverage', type=Path)
    ap.add_argument('--target', action='append', required=True)
    ap.add_argument('--build', action='store_true')
    ap.add_argument('--limit', type=int, default=20)
    ap.add_argument('--timeout', type=int, default=120)
    ap.add_argument('--memory', type=int, choices=[4800, 6000], default=4800)
    ap.add_argument('--resume', action='store_true')
    ap.add_argument('--max-failures', type=int, default=5)
    ap.add_argument('--jobs', type=int, choices=[1, 2], default=1)
    ap.add_argument('--confirm-drained-handover', action='store_true')
    ap.add_argument('--min-available-mb', type=int, default=2048)
    ap.add_argument('--max-aggregate-rss-mb', type=int, default=5600)
    ap.add_argument('--resource-retries', type=int, default=1)
    ap.add_argument('--resource-wait-seconds', type=float, default=30)
    ap.add_argument('--poll-seconds', type=float, default=0.25)
    args = ap.parse_args(argv)
    if not (0 < args.timeout <= 1200 and args.limit >= 0 and args.max_failures > 0
            and args.min_available_mb >= 1024 and args.max_aggregate_rss_mb >= args.memory
            and (args.memory == 4800 or args.jobs == 1)
            and args.resource_retries >= 0 and args.resource_wait_seconds >= 0
            and 0.05 <= args.poll_seconds <= 2):
        ap.error('Invalid limits: timeout must be at most 1200 seconds; memory 6000 requires jobs 1 and an aggregate cap at least the compiler cap.')
    src = args.source_root.resolve()
    if HERE == PUBLISHED or PUBLISHED in HERE.parents or src == HERE or HERE in src.parents:
        raise RuntimeError('Replay, pristine source root, and published checkout must be separate.')
    if args.build and not args.confirm_drained_handover:
        ap.error('--build requires --confirm-drained-handover after the legacy replay has visibly exited.')
    lock = (HERE / 'replay-parallel.lock').open('a+')
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        lock.close(); raise SystemExit('STOP: another replay_parallel writer holds the lock.')
    with lock:
        conflicts = process_conflicts()
        if conflicts: raise SystemExit('STOP: an existing replay/compiler is still visible: ' + json.dumps(conflicts))
        patch_path = HERE / 'compatibility-file-patches.json'
        patch_digest = sha256(patch_path) if patch_path.exists() else None
        patches = json.loads(patch_path.read_text()) if patch_path.exists() else {}
        graph, missing, external, originals, effective, texts, replacements, size = discover(src, args.target, patches)
        if args.external_coverage is not None:
            args.external_coverage = args.external_coverage.resolve()
        coverage, coverage_digest = select_external_coverage(external, args.external_coverage)
        order = list(TopologicalSorter(graph).static_order()) if not missing else []
        caches = [p / '.lake/build/lib/lean' for p in sorted(CACHE_ROOT.iterdir())
                  if (p / '.lake/build/lib/lean').is_dir()]
        overlay = HERE / 'mathlib-cache-overlay/.lake/build/lib/lean'
        if overlay.exists(): caches.insert(0, overlay)
        args.caches = caches
        builtins = LEAN.parent.parent / 'lib/lean'
        search = caches + [builtins]
        external_files = {}; missing_external = []
        for mod in sorted(coverage):
            rel = Path(*mod.split('.')).with_suffix('.olean')
            p = next((base / rel for base in search if (base / rel).is_file()), None)
            if p is None: missing_external.append(mod)
            else: external_files[mod] = (p, sha256(p), stamp(p))
        external_digest = hashlib.sha256(json.dumps(
            [(m, str(p), h) for m, (p, h, _) in sorted(external_files.items())]).encode()).hexdigest()
        report = {'targets': args.target, 'source_root': str(src), 'modules': len(graph),
                  'missing_local': sorted(missing), 'external_imports': len(external),
                  'external_import_modules': sorted(external),
                  'external_cache_coverage': len(coverage),
                  'external_cache_coverage_modules': sorted(coverage),
                  'external_cache_coverage_path': str(args.external_coverage) if args.external_coverage else None,
                  'external_cache_coverage_sha256': coverage_digest,
                  'missing_external_olean': missing_external, 'source_bytes': size,
                  'read_only_cache_dirs': list(map(str, caches)), 'results': [],
                  'external_cache_digest': external_digest}
        atomic_json(HERE / 'inventory.json', report)
        print(json.dumps({k: v for k, v in report.items()
                          if k not in ('read_only_cache_dirs', 'results', 'external_import_modules',
                                       'external_cache_coverage_modules')}, indent=2), flush=True)
        if not args.build: return 0
        if missing or missing_external:
            print('STOP: dependency closure or pinned external cache is incomplete.', flush=True); return 1
        if (HERE / 'PAUSE_REPLAY').exists():
            report.update(complete=False, stop_reason='paused',
                          paused_at_module=order[0] if order else None, running=[])
            atomic_json(HERE / 'replay-report.json', report)
            print('PAUSED before any source/output mutation.', flush=True); return 0
        for mod in order:
            q = HERE.joinpath(*mod.split('.')).with_suffix('.lean')
            data = texts[mod].encode()
            if not q.exists() or q.read_bytes() != data: atomic_bytes(q, data)
        atomic_json(HERE / 'source-sha256.json', originals)
        atomic_json(HERE / 'effective-source-sha256.json', effective)
        atomic_json(HERE / 'compatibility-token-replacements.json', replacements)
        fingerprints = {}
        for mod in order:
            # Exact legacy recursive fingerprint format, including list order.
            fingerprints[mod] = hashlib.sha256(json.dumps([effective[mod],
                [(d, fingerprints[d]) for d in graph[mod]], FINGERPRINT_SALT], sort_keys=True).encode()).hexdigest()
        metadata_path = HERE / 'build-metadata.json'
        metadata = json.loads(metadata_path.read_text()) if metadata_path.exists() else {}
        scheduler = Scheduler(args, graph, order, effective, fingerprints, external_files,
                              external_digest, patch_path, patch_digest, report, metadata)
        def request_stop(signum, frame):
            if scheduler.signal_requested: scheduler.force_cancel = True
            scheduler.signal_requested = True
        old_handlers = {s: signal.signal(s, request_stop) for s in (signal.SIGINT, signal.SIGTERM)}
        try: return scheduler.run()
        finally:
            for s, handler in old_handlers.items(): signal.signal(s, handler)


if __name__ == '__main__':
    sys.exit(main())
