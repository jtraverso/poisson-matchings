from pathlib import Path
import os, subprocess, sys, hashlib, json, datetime, re, time
HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]/'formal-closure-20261210'
LEAN=BASE/'runtime/lean-4.35.0-rc3-linux/bin/lean'
BUILD=HERE/'.build'
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join(map(str,[BUILD,BASE/'lean/.lake/build/lib/lean',*sorted((BASE/'lean/.lake/packages').glob('*/.lake/build/lib/lean'))]))
env['PATH']=str(LEAN.parent)+os.pathsep+env.get('PATH','')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def compile_one(module,source,cwd):
    obj=BUILD/(module.replace('.','/')+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
    log=HERE/'logs'/(module.replace('.','-')+'.log')
    command=[str(LEAN),'-j1','-DwarningAsError=true','-o',str(obj),str(source)]
    before=sha(source); start=time.monotonic()
    with log.open('w') as stream:
        p=subprocess.run(command,cwd=cwd,env=env,stdout=stream,stderr=subprocess.STDOUT,text=True)
    assert sha(source)==before
    warnings=len(re.findall(r'(?m)^.*: warning:',log.read_text()))
    success=p.returncode==0 and warnings==0
    receipt={'status':'PASS' if success else 'FAIL','exit_code':p.returncode,'warnings':warnings,
      'module':module,'source':str(source.relative_to(HERE)),'source_sha256':before,
      'command':command,'log_sha256':sha(log),'elapsed_seconds':round(time.monotonic()-start,3),
      'time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
    if success:receipt['olean_sha256']=sha(obj)
    (HERE/'logs'/(module.replace('.','-')+'-receipt.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt),flush=True)
    if not success:
        print(log.read_text(),flush=True);raise SystemExit(p.returncode or 1)
def build_vendor():
    # Lean resolves a namespace in one search-path root. Link immutable base
    # objects locally so added Poisson modules coexist with the frozen ones.
    base_namespace=BASE/'lean/.lake/build/lib/lean/Poisson'
    local_namespace=BUILD/'Poisson';local_namespace.mkdir(parents=True,exist_ok=True)
    for artifact in base_namespace.iterdir():
        local=local_namespace/artifact.name
        if artifact.is_file() and not local.exists():local.symlink_to(artifact)
    done=set();reused=[]
    def go(module):
        if module in done:return
        done.add(module)
        source=HERE/'vendor'/(module.replace('.','/')+'.lean')
        if not source.is_file():raise RuntimeError('missing vendor source '+module)
        base=BASE/'lean'/(module.replace('.','/')+'.lean')
        obj=BASE/'lean/.lake/build/lib/lean'/(module.replace('.','/')+'.olean')
        if base.is_file() and obj.is_file() and sha(base)==sha(source):
            reused.append({'module':module,'source_sha256':sha(source),'olean_sha256':sha(obj)});return
        for line in source.read_text().splitlines():
            m=re.match(r'^(?:public )?import (?:all )?([A-Za-z0-9_.]+)',line)
            if m and m.group(1).startswith('Poisson.'):go(m.group(1))
        old=HERE/'logs'/(module.replace('.','-')+'-receipt.json')
        out=BUILD/(module.replace('.','/')+'.olean')
        if old.is_file() and out.is_file():
            r=json.loads(old.read_text())
            if r['status']=='PASS' and r['source_sha256']==sha(source) and r['olean_sha256']==sha(out):return
        compile_one(module,source,HERE/'vendor')
    for module in ['Poisson.SixContact','Poisson.Contact']:go(module)
    (HERE/'VENDOR-BASE-REUSE.json').write_text(json.dumps(reused,indent=2)+'\n')
    print(json.dumps({'vendor':'PASS','modules_seen':len(done),'reused':len(reused)}),flush=True)
if sys.argv[1]=='--vendor':build_vendor()
else:
    module=sys.argv[1].removesuffix('.lean')
    compile_one(module,HERE/(module+'.lean'),HERE)
