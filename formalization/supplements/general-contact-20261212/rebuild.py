#!/usr/bin/env python3
"""Rebuild the general-contact supplement from pinned source A and this package."""
from __future__ import annotations
import argparse,concurrent.futures as futures,hashlib,json,os,re,shutil,subprocess,sys,time,urllib.request
from pathlib import Path
ROOT=Path(__file__).resolve().parent
SPEC=json.loads((ROOT/'SUPPLEMENT.json').read_text())

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def require(condition,message):
    if not condition:raise ValueError(message)
def dump(path,value):path.write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n')
def safe_relative(value):
    p=Path(value)
    require(not p.is_absolute() and all(x not in ('..','.') for x in p.parts),'Unsafe relative path')
    return p

def get_source(entry,base):
    relative=safe_relative(entry['source'])
    if base:
        path=base/relative
        data=path.read_bytes()
    else:
        url='https://raw.githubusercontent.com/'+SPEC['source_repository']+'/'+SPEC['source_commit']+'/'+SPEC['source_prefix']+relative.as_posix()
        failure=None
        for attempt in range(3):
            try:
                with urllib.request.urlopen(url,timeout=45) as response:data=response.read()
                break
            except Exception as exc:
                failure=exc
                if attempt==2:raise
                time.sleep(attempt+1)
    require(hashlib.sha256(data).hexdigest()==entry['sha256'],'Pinned source hash mismatch: '+relative.as_posix())
    return data

def imports(path):
    result=[]
    for line in path.read_text().splitlines():
        match=re.match(r'^\s*(?:(?:public|private|meta)\s+)?import\s+(.*)',line)
        if match:result.extend(n for n in match.group(1).split('--')[0].split() if re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',n))
    return list(dict.fromkeys(result))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output-dir',type=Path,required=True)
    ap.add_argument('--base-source',type=Path,help='Optional local extraction of source A (read only); otherwise use fixed raw GitHub URLs.')
    ap.add_argument('--lean-prefix',type=Path,help='Prefix containing bin/lean and bin/lake; otherwise detect Lean on PATH.')
    ap.add_argument('--reuse-base-build',type=Path,help='Optional verified source-A build cache. Sources and all recorded objects must match; no files in this cache are changed.')
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--prepare-only',action='store_true')
    args=ap.parse_args();require(1<=args.jobs<=16,'jobs must be between 1 and 16')
    out=args.output_dir.resolve();base=args.base_source.resolve() if args.base_source else None
    reuse=args.reuse_base_build.resolve() if args.reuse_base_build else None
    require(not out.is_relative_to(ROOT) and not ROOT.is_relative_to(out),'Output must be separate from the supplement checkout')
    for protected in [p for p in [base,reuse] if p]:
        require(not out.is_relative_to(protected) and not protected.is_relative_to(out),'Output overlaps a read-only source/cache')
    subprocess.run([sys.executable,'-B',str(ROOT/'verify_package.py')],check=True)
    marker=out/'BUILD-IDENTITY.json'
    if out.exists() and any(out.iterdir()):
        require(marker.is_file() and json.loads(marker.read_text()).get('source_commit')==SPEC['source_commit'],'Output is not this supplement build directory')
    out.mkdir(parents=True,exist_ok=True);dump(marker,{'source_commit':SPEC['source_commit'],'supplement_sha256':sha(ROOT/'SUPPLEMENT.json')})
    dump(out/'REBUILD-RECEIPT.json',{'status':'RUNNING','source_commit':SPEC['source_commit'],'supplement_sha256':sha(ROOT/'SUPPLEMENT.json')})
    project=out/'project';project.mkdir(exist_ok=True);logs=out/'logs';logs.mkdir(exist_ok=True)
    require(project.resolve().is_relative_to(out) and logs.resolve().is_relative_to(out),'Build subdirectory escapes the output root')
    entries={}
    for module,e in SPEC['base_modules'].items():
        require(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',module) is not None,'Invalid module identifier')
        entries[e['source']]=e
    entries.update({e['source']:e for e in SPEC['source_notices'].values()})
    def fetch_item(item):
        name,e=item;data=get_source(e,base)
        dest=project/safe_relative(name.removeprefix('lean/')) if name.startswith('lean/') else out/'source-notices'/safe_relative(name)
        require(dest.resolve().is_relative_to(out),'Source destination escapes the output root')
        dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
        return name,hashlib.sha256(data).hexdigest()
    with futures.ThreadPoolExecutor(max_workers=8) as pool:fetched=dict(pool.map(fetch_item,entries.items()))
    for name,e in SPEC['source_configs'].items():
        src=ROOT/'pins'/name;require(sha(src)==e['sha256'],'Pinned configuration hash mismatch')
        shutil.copyfile(src,project/name)
    for module,e in SPEC['supplement_modules'].items():
        require(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',module) is not None,'Invalid supplement module identifier')
        src=ROOT/safe_relative(e['path']);require(sha(src)==e['sha256'],'Supplement source hash mismatch: '+module)
        dest=project/(module.replace('.','/')+'.lean');dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dest)
    names=SPEC['public_endpoint_names'];require(len(names)==len(set(names))==41,'Public endpoint list is incomplete or duplicated')
    audit='import PoissonGeneralContactClosure\nimport PaperIVEndpointAuditTools\n\n'
    audit+='\n'.join('#check @'+n+'\nset_option pp.all true in\nset_option pp.universes true in\nset_option pp.proofs true in\naudit_endpoint '+n for n in names)+'\n'
    (project/'GeneralContactSupplementAudit.lean').write_text(audit)
    modules=list(SPEC['base_modules'])+list(SPEC['supplement_modules'])+['GeneralContactSupplementAudit']
    toml='name = "unified_psd"\nversion = "0.1.0"\nmoreLeanArgs = ["-DwarningAsError=true"]\ndefaultTargets = ["GeneralContactSupplement"]\n\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4.git"\nrev = "'+SPEC['mathlib_commit']+'"\n\n[[lean_lib]]\nname = "GeneralContactSupplement"\nroots = '+json.dumps(modules)+'\n'
    (project/'lakefile.toml').write_text(toml)
    dump(out/'PREPARATION.json',{'status':'PREPARED','source_commit':SPEC['source_commit'],'fetched':fetched,'supplement_modules':SPEC['supplement_modules']})
    if args.prepare_only:print(json.dumps({'status':'PREPARED','base_modules':len(SPEC['base_modules']),'supplement_modules':len(SPEC['supplement_modules'])}));return
    if args.lean_prefix:prefix=args.lean_prefix.resolve()
    else:
        lean_on_path=shutil.which('lean');require(bool(lean_on_path),'Install the pinned Lean toolchain or pass --lean-prefix')
        prefix=Path(subprocess.check_output([lean_on_path,'--print-prefix'],text=True).strip()).resolve()
    lean=prefix/'bin/lean';lake=prefix/'bin/lake'
    require(sha(lean)==SPEC['lean_linux_x86_64_sha256'],'Lean binary differs from the audited Linux x86_64 toolchain')
    version=subprocess.check_output([str(lean),'--version'],text=True).strip()
    require(SPEC['lean_commit'] in version and '4.35.0-rc3' in version,'Wrong Lean version')
    env=os.environ.copy();env['PATH']=str(prefix/'bin')+os.pathsep+env.get('PATH','');env.pop('LEAN_PATH',None)
    env['MATHLIB_NO_CACHE_ON_UPDATE']='1'
    expected_packages={p['name']:p['rev'] for p in json.loads((ROOT/'pins/lake-manifest.json').read_text())['packages']}
    objects=project/'.lake/build/lib/lean';objects.mkdir(parents=True,exist_ok=True)
    require(objects.resolve().is_relative_to(out),'Object directory escapes the output root')
    reused={}
    if reuse:
        packages=reuse/'lean/.lake/packages'
        for name,rev in expected_packages.items():
            actual=subprocess.check_output(['git','-C',str(packages/name),'rev-parse','HEAD'],text=True).strip()
            require(actual==rev,'Cached dependency revision mismatch: '+name)
        for module,e in SPEC['base_modules'].items():
            require(sha(reuse/safe_relative(e['source']))==e['sha256'],'Reused base source mismatch: '+module)
            for name,digest in e['recorded_artifacts'].items():
                src=reuse/safe_relative(name);require(sha(src)==digest,'Reused base object mismatch: '+name)
                require(name.startswith('lean/.lake/build/lib/lean/'),'Unexpected recorded artifact path')
                dest=project/safe_relative(name.removeprefix('lean/'));dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dest)
                require(sha(dest)==digest,'Copied object mismatch')
            reused[module]={'source_sha256':e['sha256'],'olean_sha256':e['recorded_olean_sha256']}
    else:
        for label,command in [('lake-update',[str(lake),'update']),('mathlib-cache',[str(lake),'exe','cache','get'])]:
            print(json.dumps({'stage':label}),flush=True)
            with (logs/(label+'.log')).open('w') as log:
                run=subprocess.run(command,cwd=project,env=env,stdout=log,stderr=subprocess.STDOUT)
            require(run.returncode==0,label+' failed; see '+str(logs/(label+'.log')))
        packages=project/'.lake/packages'
        actual_manifest=json.loads((project/'lake-manifest.json').read_text())
        require({p['name']:p['rev'] for p in actual_manifest['packages']}==expected_packages,'Lake changed a dependency revision')
        require(sha(project/'lean-toolchain')==SPEC['source_configs']['lean-toolchain']['sha256'],'Lake changed the Lean toolchain')
    package_outputs=sorted(packages.glob('*/.lake/build/lib/lean'))
    require(bool(package_outputs),'Missing dependency object directories')
    env['LEAN_PATH']=':'.join(map(str,[objects]+package_outputs))
    sources={m:project/(m.replace('.','/')+'.lean') for m in modules}
    graph={m:[d for d in imports(sources[m]) if d in sources] for m in modules}
    def object_path(m):return objects/(m.replace('.','/')+'.olean')
    receipts={m:{'module':m,'status':'REUSED_PINNED_SOURCE_A','source_sha256':v['source_sha256'],'olean_sha256':v['olean_sha256']} for m,v in reused.items()}
    def compile_one(m):
        s=sources[m];before=sha(s);deps={d:sha(object_path(d)) for d in graph[m]}
        target=object_path(m);target.parent.mkdir(parents=True,exist_ok=True);log=logs/(m.replace('.','-')+'.log');start=time.monotonic()
        command=[str(lean),'-j1','-DwarningAsError=true','-o',str(target),str(s)]
        with log.open('w') as stream:result=subprocess.run(command,cwd=project,env=env,stdout=stream,stderr=subprocess.STDOUT)
        stable=before==sha(s) and deps=={d:sha(object_path(d)) for d in graph[m]}
        row={'module':m,'status':'PASS' if result.returncode==0 and stable else 'FAIL','exit_code':result.returncode,'source_sha256':before,'source_and_dependencies_unchanged':stable,'dependency_olean_sha256':deps,'log':str(log.relative_to(out)),'log_sha256':sha(log),'elapsed_seconds':round(time.monotonic()-start,3)}
        if row['status']=='PASS':row['olean_sha256']=sha(target)
        dump(out/(m.replace('.','-')+'-receipt.json'),row)
        print(json.dumps({k:row[k] for k in ['module','status','elapsed_seconds']}),flush=True)
        return row
    done=set(reused);pending=set(modules)-done;running={};failure=False
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            if not failure:
                for m in sorted(pending):
                    if len(running)>=args.jobs:break
                    if all(d in done for d in graph[m]):running[pool.submit(compile_one,m)]=m;pending.remove(m)
            if not running:break
            finished,_=futures.wait(running,return_when=futures.FIRST_COMPLETED)
            for future in finished:
                m=running.pop(future);r=future.result();receipts[m]=r
                if r['status']=='PASS':done.add(m)
                else:failure=True
    dump(out/'MODULE-RECEIPTS.json',receipts)
    require(not failure and not pending and len(done)==len(modules),'Strict compilation is incomplete; inspect module receipts and logs')
    public_log=logs/'GeneralContactSupplementAudit.log';rows=[]
    for line in public_log.read_text().splitlines():
        if line.startswith('IV_ENDPOINT_AUDIT_PASS '):rows.append(json.loads(line.split(' ',1)[1]))
    require([r['name'] for r in rows]==names,'Public import audit did not cover every named declaration in order')
    allowed=set(SPEC['allowed_axioms'])
    for row in rows:
        require(set(row['axioms'])<=allowed,'Unexpected transitive axiom: '+row['name'])
        require(row['type'] and '⋯' not in row['type'] and '…' not in row['type'],'Truncated kernel type')
    proofs=sum(r['kind']=='theorem' for r in rows);definitions=sum(r['kind']=='definition' for r in rows)
    require(proofs==37 and definitions==4,'Public declaration kind count mismatch')
    dump(out/'PUBLIC-ENDPOINTS.json',rows)
    result={'schema':'poisson-general-contact-public-rebuild-v1','status':'PASS','source_repository':SPEC['source_repository'],'source_commit':SPEC['source_commit'],'supplement_sha256':sha(ROOT/'SUPPLEMENT.json'),'rebuild_script_sha256':sha(Path(__file__)),'lean_version':version,'lean_binary_sha256':sha(lean),'mathlib_commit':SPEC['mathlib_commit'],'dependency_revisions':expected_packages,'base_sources_verified':len(SPEC['base_modules']),'base_modules_reused':len(reused),'base_modules_freshly_compiled':len(SPEC['base_modules'])-len(reused),'supplement_sources_freshly_compiled':len(SPEC['supplement_modules']),'generated_audit_freshly_compiled':True,'public_declarations':len(rows),'public_theorems':proofs,'public_definitions':definitions,'axioms':sorted(set().union(*(set(r['axioms']) for r in rows))),'public_module':'PoissonGeneralContactClosure','joint_endpoint':SPEC['public_endpoint'],'source_hashes':{m:sha(sources[m]) for m in modules},'module_receipts_sha256':sha(out/'MODULE-RECEIPTS.json'),'public_endpoint_catalog_sha256':sha(out/'PUBLIC-ENDPOINTS.json'),'public_import_log_sha256':sha(public_log),'build_mode':'verified_source_A_cache' if reuse else 'fresh_base_compilation'}
    dump(out/'REBUILD-RECEIPT.json',result)
    print(json.dumps({k:result[k] for k in ['status','build_mode','base_sources_verified','public_declarations','public_theorems','public_definitions','axioms']}),flush=True)

if __name__=='__main__':
    try:main()
    except Exception as error:
        print('REBUILD FAILED: '+str(error),file=sys.stderr)
        raise SystemExit(1)
