#!/usr/bin/env python3
"""Isolated, direct-Lean compatibility replay; never invokes Lake.

Original source files are copied into this directory. All compiler outputs,
logs and reports remain here. Existing pinned 4.33.1 package build directories
are only read via LEAN_PATH. A missing dependency is reported, never rebuilt
in the published Laguerre checkout.
"""
from pathlib import Path
from graphlib import TopologicalSorter, CycleError
import argparse, hashlib, json, os, re, shutil, subprocess, time

HERE = Path(__file__).resolve().parent
LEAN = Path('/workspace/scratch/b91abf527ab6/tooling/lean-4.33.1-linux/bin/lean')
CACHE_ROOT = Path('/workspace/scratch/b91abf527ab6/generalized-laguerre-polynomials/.lake/packages')
PUBLISHED = CACHE_ROOT.parents[1]

def no_comments(text):
    out=[]; i=0; depth=0; string=False
    while i<len(text):
        if depth:
            if text.startswith('/-',i): depth+=1; i+=2
            elif text.startswith('-/',i): depth-=1; i+=2
            else:
                out.append('\n' if text[i]=='\n' else ' '); i+=1
        elif not string and text.startswith('/-',i): depth=1; i+=2
        elif not string and text.startswith('--',i):
            j=text.find('\n',i); i=len(text) if j<0 else j
        else:
            c=text[i]; out.append(c)
            if c=='"' and (i==0 or text[i-1]!='\\'): string=not string
            i+=1
    return ''.join(out)

def imports(path):
    # Imports belong to the Lean header. Stop at its first body command;
    # this avoids false dependencies from embedded JavaScript/raw strings.
    clean=no_comments(path.read_text())
    ans=[]
    for line in clean.splitlines():
        line=line.strip()
        if not line or line in ['module','prelude']: continue
        m=re.match(r'^(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(.+?)\s*$',line)
        if not m: break
        ans += [x for x in m.group(1).split() if x!='all' and re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',x)]
    return ans

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--source-root',type=Path,required=True)
    ap.add_argument('--target',action='append',required=True)
    ap.add_argument('--build',action='store_true')
    ap.add_argument('--limit',type=int,default=20)
    ap.add_argument('--timeout',type=int,default=120)
    ap.add_argument('--memory',type=int,default=3000)
    ap.add_argument('--resume',action='store_true')
    ap.add_argument('--max-failures',type=int,default=5)
    args=ap.parse_args()
    src=args.source_root.resolve()
    assert HERE != PUBLISHED and PUBLISHED not in HERE.parents
    graph={}; missing=set(); external=set(); todo=list(args.target)
    while todo:
        mod=todo.pop()
        if mod in graph or mod in missing: continue
        p=src.joinpath(*mod.split('.')).with_suffix('.lean')
        if not p.exists(): missing.add(mod); continue
        deps=imports(p)
        local=[d for d in deps if d.startswith(('RiemannGaussian.','LeanCert.'))]
        graph[mod]=local
        todo.extend(local)
        external.update(d for d in deps if d not in local)
    caches=[p/'.lake/build/lib/lean' for p in sorted(CACHE_ROOT.iterdir())
            if (p/'.lake/build/lib/lean').is_dir()]
    overlay=HERE/'mathlib-cache-overlay/.lake/build/lib/lean'
    if overlay.exists(): caches.insert(0,overlay)
    builtins=LEAN.parent.parent/'lib/lean'
    search=[HERE/'build/lib/lean']+caches+[builtins]
    missing_external=[]
    for mod in sorted(external):
        rel=Path(*mod.split('.')).with_suffix('.olean')
        if not any((p/rel).exists() for p in search): missing_external.append(mod)
    report={'targets':args.target,'source_root':str(src),'modules':len(graph),
      'missing_local':sorted(missing),'external_imports':len(external),
      'missing_external_olean':missing_external,
      'source_bytes':sum(src.joinpath(*m.split('.')).with_suffix('.lean').stat().st_size for m in graph),
      'read_only_cache_dirs':list(map(str,caches)),'results':[]}
    (HERE/'inventory.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['read_only_cache_dirs','results']},indent=2),flush=True)
    if not args.build: return
    if missing:
        print('STOP: closure is incomplete; no core replay started.',flush=True); return
    order=list(TopologicalSorter(graph).static_order())
    out=HERE/'build/lib/lean'; out.mkdir(parents=True,exist_ok=True)
    logs=HERE/'logs'; logs.mkdir(exist_ok=True)
    snapshot={}; effective={}; replacements={}
    file_patch_path=HERE/'compatibility-file-patches.json'
    file_patches=json.loads(file_patch_path.read_text()) if file_patch_path.exists() else {}
    metadata_path=HERE/'build-metadata.json'
    metadata=json.loads(metadata_path.read_text()) if metadata_path.exists() else {}
    for mod in order:
        p=src.joinpath(*mod.split('.')).with_suffix('.lean')
        q=HERE.joinpath(*mod.split('.')).with_suffix('.lean')
        q.parent.mkdir(parents=True,exist_ok=True)
        data=p.read_bytes(); content=data.decode()
        counts={}
        for old,new in [('ite_eq_left','if_pos'),('ite_eq_right','if_neg'),
                        ('logDeriv_fun_mul','logDeriv_mul'),
                        ('logDeriv_fun_div','logDeriv_div'),
                        ('logDeriv_fun_prod','logDeriv_prod')]:
            content,n=re.subn(r'\b'+old+r'\b',new,content)
            if n: counts[old+' -> '+new]=n
        for patch in file_patches.get(mod,[]):
            assert content.count(patch['old'])==patch['expected_count'], ('patch mismatch',mod,patch)
            content=content.replace(patch['old'],patch['new'])
        if counts: replacements[mod]=counts
        q.write_text(content)
        snapshot[mod]=hashlib.sha256(data).hexdigest()
        effective[mod]=hashlib.sha256(content.encode()).hexdigest()
    (HERE/'source-sha256.json').write_text(json.dumps(snapshot,indent=2)+'\n')
    (HERE/'effective-source-sha256.json').write_text(json.dumps(effective,indent=2)+'\n')
    (HERE/'compatibility-token-replacements.json').write_text(json.dumps(replacements,indent=2)+'\n')
    fingerprints={}
    for mod in order:
        fingerprints[mod]=hashlib.sha256(json.dumps([effective[mod],
          [(d,fingerprints[d]) for d in graph[mod]],
          'Lean4.33.1;Mathlib0df444a;Basic.Real.Basic-shim-v1'],sort_keys=True).encode()).hexdigest()
    env=os.environ.copy(); env['LEAN_PATH']=os.pathsep.join(map(str,[out]+caches))
    attempted=0; bad=set(); failures=0
    for mod in order:
        if (HERE/'PAUSE_REPLAY').exists():
            report['paused_at_module']=mod
            print('PAUSED at a completed-module boundary.',flush=True)
            break
        if attempted>=args.limit or failures>=args.max_failures: break
        if any(d in bad for d in graph[mod]):
            bad.add(mod); report['results'].append({'module':mod,'status':'blocked'}); continue
        rel=Path(*mod.split('.'))
        o=out/rel.with_suffix('.olean'); o.parent.mkdir(parents=True,exist_ok=True)
        if args.resume and o.exists() and metadata.get(mod,{}).get('fingerprint')==fingerprints[mod]:
            report['results'].append({'module':mod,'status':'cached'})
            continue
        log=logs/(mod+'.log'); start=time.monotonic(); attempted+=1
        cmd=[str(LEAN),'-j1',f'-M{args.memory}',f'--root={HERE}',
             '-o',str(o),str(HERE/rel.with_suffix('.lean'))]
        with log.open('w') as f:
            try:
                r=subprocess.run(cmd,cwd=HERE,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=args.timeout)
                status='passed' if r.returncode==0 else 'failed'; code=r.returncode
            except subprocess.TimeoutExpired:
                status='timeout'; code=None
        if status!='passed':
            bad.add(mod)
            failures+=1
            if o.exists(): o.unlink()
            metadata.pop(mod,None)
            archive=HERE/'failure-archive'; archive.mkdir(exist_ok=True)
            shutil.copyfile(log,archive/(mod+'.'+effective[mod][:12]+'.log'))
        else:
            metadata[mod]={'fingerprint':fingerprints[mod],'seconds':round(time.monotonic()-start,2)}
        item={'module':mod,'status':status,'exit':code,'seconds':round(time.monotonic()-start,2),'log':str(log)}
        report['results'].append(item)
        print(json.dumps(item),flush=True)
        (HERE/'replay-report.json').write_text(json.dumps(report,indent=2)+'\n')
        metadata_path.write_text(json.dumps(metadata,indent=2)+'\n')
    report['complete']=len(report['results'])==len(graph) and all(x['status'] in ['passed','cached'] for x in report['results'])
    print(json.dumps({'attempted':attempted,'passed':sum(x['status']=='passed' for x in report['results']),
      'failed_or_timeout':sum(x['status'] in ['failed','timeout'] for x in report['results']),
      'blocked':sum(x['status']=='blocked' for x in report['results'])}),flush=True)
    (HERE/'replay-report.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__': main()
