#!/usr/bin/env python3
"""Rebuild all bundled sources and verify all public proof exports."""
from __future__ import annotations
import argparse,concurrent.futures as futures,fcntl,hashlib,json,os,re,shutil,subprocess,sys,time
from pathlib import Path,PurePosixPath

ROOT=Path(__file__).resolve().parent
SPEC=json.loads((ROOT/'SOURCE-MANIFEST.json').read_text())
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def require(condition,message):
    if not condition:raise ValueError(message)
def dump(path,value):
    temporary=path.with_name(path.name+'.tmp')
    temporary.write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n')
    temporary.replace(path)
def relative(value):
    p=PurePosixPath(value)
    require(bool(value) and not p.is_absolute() and '..' not in p.parts and p.as_posix()==value and '\\' not in value,'Unsafe relative path')
    return Path(value)
def imports(path):
    result=[]
    for line in path.read_text().splitlines():
        match=re.match(r'^\s*(?:(?:public|private|meta)\s+)?import\s+(.*)',line)
        if match:result.extend(n for n in match.group(1).split('--')[0].split() if n!='all' and re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',n))
    return list(dict.fromkeys(result))
def inside(path,root):
    require(path.resolve().is_relative_to(root),'Destination escapes output directory: '+str(path))
    return path

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output-dir',type=Path,required=True)
    ap.add_argument('--lean-prefix',type=Path,help='Optional prefix containing bin/lean and bin/lake; otherwise detect Lean on PATH.')
    ap.add_argument('--dependency-cache',type=Path,help='Optional read-only .lake/packages directory whose Git revisions match the pins.')
    ap.add_argument('--reuse-source-a-build',type=Path,help='Optional read-only source-A project. Only byte-matched, recorded source-A objects may be reused.')
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--resume',action='store_true',help='Continue this isolated output, reusing only individually passed modules whose sources, dependency objects, logs, and output hashes still match.')
    ap.add_argument('--prepare-only',action='store_true')
    ap.add_argument('--compile-only',action='store_true',help='Produce a strict source-build checkpoint; leave the aggregate export and public-import gates explicitly pending.')
    args=ap.parse_args();require(1<=args.jobs<=16,'jobs must be between 1 and 16')
    out=args.output_dir.resolve();cache=args.dependency_cache.resolve() if args.dependency_cache else None
    reuse=args.reuse_source_a_build.resolve() if args.reuse_source_a_build else None
    require(not out.is_relative_to(ROOT) and not ROOT.is_relative_to(out),'Output must be separate from the supplement source')
    for protected in [p for p in [cache,reuse] if p]:
        require(not out.is_relative_to(protected) and not protected.is_relative_to(out),'Output overlaps a read-only cache')
    subprocess.run([sys.executable,'-B',str(ROOT/'verify_package.py')],check=True)
    identity={'source_manifest_sha256':sha(ROOT/'SOURCE-MANIFEST.json'),'rebuild_script_sha256':sha(Path(__file__))}
    expected_packages={p['name']:p['rev'] for p in json.loads((ROOT/'lean/lake-manifest.json').read_text())['packages']}
    require(expected_packages.get('mathlib')==SPEC['mathlib_commit'],'Dependency manifest and declared Mathlib pin disagree')
    build_environment={'schema':'poisson-build-environment-v1','lean_toolchain':SPEC['lean_toolchain'],
        'lean_binary_sha256':SPEC['lean_linux_x86_64_sha256'],'lean_commit':SPEC['lean_commit'],
        'mathlib_commit':SPEC['mathlib_commit'],'dependency_revisions':expected_packages,
        'compiler_options':['-j1','-DwarningAsError=true']}
    marker=out/'BUILD-IDENTITY.json'
    previous={};previous_sources={}
    if out.exists() and any(out.iterdir()):
        require(marker.is_file() and (args.resume or json.loads(marker.read_text())==identity),'Output belongs to a different source or script revision; use --resume for a checked continuation')
    out.mkdir(parents=True,exist_ok=True)
    lock=(out/'.build.lock').open('a')
    fcntl.flock(lock.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
    if args.resume and marker.exists():
        prior_identity=json.loads(marker.read_text())
        history=inside(out/'history'/prior_identity['source_manifest_sha256'],out);history.mkdir(parents=True,exist_ok=True)
        for name in ['BUILD-IDENTITY.json','ENVIRONMENT-IDENTITY.json','PREPARATION.json','REBUILD-RECEIPT.json','SOURCE-BUILD-RECEIPT.json','MODULE-RECEIPTS.json','NAMED-ENDPOINTS.json','KERNEL-DECLARATIONS.jsonl','EXPORT-SUMMARY.json']:
            if (out/name).is_file():shutil.copyfile(out/name,history/name)
        if (out/'MODULE-RECEIPTS.json').is_file():previous=json.loads((out/'MODULE-RECEIPTS.json').read_text())
        if (out/'PREPARATION.json').is_file():previous_sources=json.loads((out/'PREPARATION.json').read_text())['source_hashes']
        if previous:
            prior_environment=out/'ENVIRONMENT-IDENTITY.json'
            require(prior_environment.is_file(),'Continuation lacks a recorded prior build environment; use a fresh output directory')
            require(json.loads(prior_environment.read_text())==build_environment,'Continuation environment differs from the prior strict build')
            require((out/'project/lean-toolchain').read_text().strip()==SPEC['lean_toolchain'],'Prior output toolchain differs from the requested pin')
            prior_packages={p['name']:p['rev'] for p in json.loads((out/'project/lake-manifest.json').read_text())['packages']}
            require(prior_packages==expected_packages,'Prior output dependency revisions differ from the requested pins')
    dump(marker,identity)
    dump(out/'REBUILD-RECEIPT.json',{'status':'RUNNING',**identity})
    project=inside(out/'project',out);project.mkdir(exist_ok=True)
    logs=inside(out/'logs',out);logs.mkdir(exist_ok=True)
    for name,digest in previous_sources.items():
        if name not in SPEC['modules']:
            obsolete=inside(project/(name.replace('.','/')+'.lean'),out)
            if obsolete.exists():
                require(sha(obsolete)==digest,'Removed source has unrecorded local edits: '+name)
                obsolete.unlink()
    for source in sorted((ROOT/'lean').rglob('*')):
        if source.is_file():
            destination=inside(project/source.relative_to(ROOT/'lean'),out)
            destination.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,destination)
    sources={m:project/relative(e['path'].removeprefix('lean/')) for m,e in SPEC['modules'].items()}
    for m,path in sources.items():require(sha(path)==SPEC['modules'][m]['sha256'],'Copied source mismatch: '+m)
    dump(project/'CENSUS-SCOPE.json',{'modules':SPEC['census_modules']})
    dump(out/'PREPARATION.json',{'status':'PREPARED',**identity,'modules':len(sources),'source_hashes':{m:sha(p) for m,p in sources.items()}})
    if args.prepare_only:
        print(json.dumps({'status':'PREPARED','source_modules':len(sources),'output_dir':str(out)}));return
    if args.lean_prefix:prefix=args.lean_prefix.resolve()
    else:
        found=shutil.which('lean');require(bool(found),'Install the pinned Lean toolchain or pass --lean-prefix')
        prefix=Path(subprocess.check_output([found,'--print-prefix'],cwd=ROOT/'lean',text=True).strip()).resolve()
    lean=prefix/'bin/lean';lake=prefix/'bin/lake'
    require(sha(lean)==SPEC['lean_linux_x86_64_sha256'],'Lean binary differs from the audited Linux x86_64 compiler')
    version=subprocess.check_output([str(lean),'--version'],text=True).strip()
    require(SPEC['lean_commit'] in version and '4.35.0-rc3' in version,'Wrong Lean version')
    env=os.environ.copy();env['PATH']=str(prefix/'bin')+os.pathsep+env.get('PATH','');env.pop('LEAN_PATH',None)
    env['MATHLIB_NO_CACHE_ON_UPDATE']='1'
    if cache:
        packages=cache
    elif reuse:
        packages=reuse/'lean/.lake/packages'
    else:
        for label,command in [('lake-update',[str(lake),'update']),('mathlib-cache',[str(lake),'exe','cache','get'])]:
            print(json.dumps({'stage':label}),flush=True)
            with (logs/(label+'.log')).open('w') as log:result=subprocess.run(command,cwd=project,env=env,stdout=log,stderr=subprocess.STDOUT)
            require(result.returncode==0,label+' failed; see '+str(logs/(label+'.log')))
        packages=project/'.lake/packages'
        actual=json.loads((project/'lake-manifest.json').read_text())
        require({p['name']:p['rev'] for p in actual['packages']}==expected_packages,'Lake changed a pinned dependency revision')
        require(sha(project/'lean-toolchain')==sha(ROOT/'lean/lean-toolchain'),'Lake changed the Lean toolchain')
    for name,rev in expected_packages.items():
        actual=subprocess.check_output(['git','-C',str(packages/name),'rev-parse','HEAD'],text=True).strip()
        require(actual==rev,'Dependency revision mismatch: '+name)
        clean=subprocess.run(['git','-C',str(packages/name),'diff','--quiet','HEAD','--'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        require(clean.returncode==0,'Dependency has modified tracked sources: '+name)
    dump(out/'ENVIRONMENT-IDENTITY.json',build_environment)
    objects=inside(project/'.lake/build/lib/lean',out);objects.mkdir(parents=True,exist_ok=True)
    package_outputs=[packages/name/'.lake/build/lib/lean' for name in sorted(expected_packages)
                     if (packages/name/'.lake/build/lib/lean').is_dir()]
    require(bool(package_outputs),'Missing dependency object directories')
    env['LEAN_PATH']=':'.join(map(str,[objects]+package_outputs))
    search_roots=package_outputs+[prefix/'lib/lean']
    graph={m:[d for d in imports(p) if d in sources] for m,p in sources.items()}
    external=sorted({d for p in sources.values() for d in imports(p) if d not in sources})
    for dependency in external:
        require(any((p/(dependency.replace('.','/')+'.olean')).is_file() for p in search_roots),'Import is missing from the bundled source and dependency cache: '+dependency)
    def object_path(module):return objects/(module.replace('.','/')+'.olean')
    def artifact_hashes(module):
        target=object_path(module);stem=target.name.removesuffix('.olean')
        return {p.relative_to(out).as_posix():sha(p) for p in sorted(target.parent.glob(stem+'.*')) if p.is_file()}
    receipts={};reused={};continued={}
    if reuse:
        for module,entry in SPEC['modules'].items():
            artifacts=entry.get('source_a_cache')
            if not artifacts:continue
            require(sha(reuse/relative(entry['path']))==entry['sha256'],'Source-A cache source mismatch: '+module)
            for name,digest in artifacts.items():
                require(name.startswith('lean/.lake/build/lib/lean/'),'Unexpected source-A artifact path')
                source=reuse/relative(name);require(sha(source)==digest,'Source-A artifact mismatch: '+name)
                destination=inside(project/relative(name.removeprefix('lean/')),out)
                destination.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,destination)
                require(sha(destination)==digest,'Copied source-A object mismatch')
            reused[module]={'module':module,'status':'REUSED_PINNED_SOURCE_A','source_sha256':entry['sha256'],'olean_sha256':sha(object_path(module))}
        receipts.update(reused)

    # Only reuse proofs produced by strict compilation in this same isolated output.
    # An earlier module cannot be reused until all of its local dependencies can be.
    candidates=set(SPEC['modules'])-set(reused)
    changed=True
    while changed:
        changed=False
        for module in sorted(candidates):
            old=previous.get(module)
            if not old or old.get('status') not in ('PASS','REUSED_STRICT_BUILD'):continue
            origin=old.get('origin_compilation',old)
            if origin.get('exit_code')!=0 or origin.get('warnings')!=0 or not origin.get('source_and_dependencies_unchanged'):continue
            if old.get('source_sha256')!=SPEC['modules'][module]['sha256']:continue
            if set(old.get('dependency_olean_sha256',{}))!=set(graph[module]):continue
            if not all(d in reused or d in continued for d in graph[module]):continue
            if not object_path(module).is_file() or sha(object_path(module))!=old.get('olean_sha256'):continue
            current_artifacts=artifact_hashes(module)
            if not old.get('artifacts_sha256') or current_artifacts!=old['artifacts_sha256']:continue
            if re.match(r'^\s*module\b',sources[module].read_text()):
                stem=object_path(module).relative_to(out).as_posix().removesuffix('.olean')
                if not all(stem+suffix in current_artifacts for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']):continue
            if old['dependency_olean_sha256']!={d:sha(object_path(d)) for d in graph[module]}:continue
            original_log=inside(out/relative(origin['log']),out)
            if not original_log.is_file() or sha(original_log)!=origin['log_sha256']:continue
            row={'module':module,'status':'REUSED_STRICT_BUILD','source_sha256':old['source_sha256'],
                 'olean_sha256':old['olean_sha256'],'dependency_olean_sha256':old['dependency_olean_sha256'],
                 'artifacts_sha256':current_artifacts,'origin_compilation':origin}
            continued[module]=row;receipts[module]=row;candidates.remove(module);changed=True
    if continued:print(json.dumps({'stage':'checked-continuation','modules':len(continued)}),flush=True)

    # Compilation and export checks below use only objects in this isolated output.
    def compile_one(module):
        source=sources[module];before=sha(source)
        dependencies={d:sha(object_path(d)) for d in graph[module]}
        target=inside(object_path(module),out);target.parent.mkdir(parents=True,exist_ok=True)
        log=logs/(module.replace('.','-')+'.log');started=time.monotonic()
        command=[str(lean),'-j1','-DwarningAsError=true','-o',str(target),str(source)]
        with log.open('w') as stream:result=subprocess.run(command,cwd=project,env=env,stdout=stream,stderr=subprocess.STDOUT)
        stable=before==sha(source) and dependencies=={d:sha(object_path(d)) for d in graph[module]}
        warnings=len(re.findall(r'\bwarning:',log.read_text()))
        row={'module':module,'status':'PASS' if result.returncode==0 and stable and warnings==0 else 'FAIL','exit_code':result.returncode,'warnings':warnings,'source_sha256':before,'source_and_dependencies_unchanged':stable,'dependency_olean_sha256':dependencies,'log':str(log.relative_to(out)),'log_sha256':sha(log),'elapsed_seconds':round(time.monotonic()-started,3)}
        if row['status']=='PASS':
            row['olean_sha256']=sha(target);row['artifacts_sha256']=artifact_hashes(module)
        dump(out/(module.replace('.','-')+'-receipt.json'),row)
        print(json.dumps({k:row[k] for k in ['module','status','warnings','elapsed_seconds']}),flush=True)
        return row
    done=set(reused)|set(continued);pending=set(sources)-done;running={};failure=False
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            if not failure:
                for module in sorted(pending):
                    if len(running)>=args.jobs:break
                    if all(d in done for d in graph[module]):
                        running[pool.submit(compile_one,module)]=module;pending.remove(module)
            if not running:break
            finished,_=futures.wait(running,return_when=futures.FIRST_COMPLETED)
            for future in finished:
                module=running.pop(future);row=future.result();receipts[module]=row
                if row['status']=='PASS':done.add(module)
                else:failure=True
    dump(out/'MODULE-RECEIPTS.json',receipts)
    require(not failure and not pending and len(done)==len(sources),'Strict source build is incomplete; inspect module receipts and logs')
    for name,entry in SPEC['modules'].items():require(sha(sources[name])==entry['sha256'],'Source changed during build: '+name)
    if args.compile_only:
        require(sha(ROOT/'SOURCE-MANIFEST.json')==identity['source_manifest_sha256'] and sha(Path(__file__))==identity['rebuild_script_sha256'],'Source specification or wrapper changed during verification')
        source_result={'schema':'poisson-strict-source-build-v1','status':'PASS_SOURCE_BUILD',**identity,
            'lean_version':version,'lean_binary_sha256':sha(lean),'mathlib_commit':SPEC['mathlib_commit'],
            'environment_identity_sha256':sha(out/'ENVIRONMENT-IDENTITY.json'),'dependency_revisions':expected_packages,
            'source_modules':len(SPEC['modules']),'source_modules_freshly_compiled':len(SPEC['modules'])-len(reused)-len(continued),
            'source_modules_reused_from_this_output':len(continued),'source_a_modules_reused':len(reused),
            'all_sources_compiled_in_this_output':not bool(reused),'module_receipts_sha256':sha(out/'MODULE-RECEIPTS.json')}
        dump(out/'SOURCE-BUILD-RECEIPT.json',source_result)
        dump(out/'REBUILD-RECEIPT.json',{'schema':'poisson-self-contained-rebuild-v1','status':'PENDING_EXPORT_AUDIT',**identity,'source_build_receipt_sha256':sha(out/'SOURCE-BUILD-RECEIPT.json'),'source_modules':len(SPEC['modules'])})
        print(json.dumps({'status':'PASS_SOURCE_BUILD','source_modules':len(SPEC['modules']),'aggregate_status':'PENDING_EXPORT_AUDIT'}),flush=True)
        return
    generated=[]
    def generated_module(name,text):
        path=inside(project/(name+'.lean'),out);path.write_text(text)
        sources[name]=path;graph[name]=[d for d in imports(path) if d in sources]
        row=compile_one(name);receipts[name]=row;generated.append(name)
        dump(out/'MODULE-RECEIPTS.json',receipts)
        require(row['status']=='PASS','Generated verification failed: '+name)
        return logs/(name+'.log')
    census_log=generated_module('PoissonSupplementKernelExport',
        'import PoissonFormalSupplement\nimport PaperIVExportTools\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nexport_paper_iv_kernel from "CENSUS-SCOPE.json"\n')
    census=[]
    for line in census_log.read_text().splitlines():
        if line.startswith('{'):
            row=json.loads(line)
            if row.get('record') in ('header','declaration','trailer'):census.append(row)
    require(len(census)>=2 and census[0]['record']=='header' and census[-1]['record']=='trailer' and census[-1]['status']=='PASS','Kernel census lacks a complete PASS trailer')
    declarations=[r for r in census if r['record']=='declaration']
    require(len(declarations)==census[0]['declarations']==census[-1]['declarations'],'Kernel census count mismatch')
    require(len({r['name'] for r in declarations})==len(declarations),'Duplicate declaration in census')
    allowed=set(SPEC['allowed_axioms'])
    for row in declarations:
        require(set(row['axioms'])<=allowed,'Unexpected transitive axiom: '+row['name'])
        require(row['type'] and '⋯' not in row['type'] and '…' not in row['type'],'Incomplete kernel type: '+row['name'])
    catalog=out/'KERNEL-DECLARATIONS.jsonl'
    catalog.write_text(''.join(json.dumps(r,ensure_ascii=False,separators=(',',':'))+'\n' for r in census))
    public_proofs=[r for r in declarations if r['visibility']=='public' and r['is_prop']]
    public_input=project/'PUBLIC-PROOFS.jsonl'
    public_input.write_text(''.join(json.dumps(r,ensure_ascii=False,separators=(',',':'))+'\n' for r in public_proofs))
    public_log=generated_module('PoissonSupplementPublicClient',
        'import PoissonFormalSupplement\nimport PaperIVExportTools\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nverify_paper_iv_public_exports from "PUBLIC-PROOFS.jsonl"\n')
    public_rows=[json.loads(line) for line in public_log.read_text().splitlines() if line.startswith('{')]
    public_rows=[r for r in public_rows if r.get('record')=='public-client']
    require(len(public_rows)==1 and public_rows[0]['status']=='PASS' and public_rows[0]['public_proofs']==len(public_proofs),'Public import client coverage mismatch')
    named_source='import PoissonFormalSupplement\nimport PaperIVEndpointAuditTools\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option pp.maxSteps 100000000\n'
    named_source+='\n'.join('#check @'+name+'\nset_option pp.all true in\nset_option pp.universes true in\nset_option pp.proofs true in\naudit_endpoint '+name for name in SPEC['named_endpoints'])+'\n'
    named_log=generated_module('PoissonSupplementNamedClient',named_source)
    named=[]
    for line in named_log.read_text().splitlines():
        if line.startswith('IV_ENDPOINT_AUDIT_PASS '):named.append(json.loads(line.split(' ',1)[1]))
    require([r['name'] for r in named]==SPEC['named_endpoints'],'Selected original and supplement endpoints are incomplete or out of order')
    for row in named:
        require(set(row['axioms'])<=allowed,'Unexpected selected endpoint axiom: '+row['name'])
        require(row['type'] and '⋯' not in row['type'] and '…' not in row['type'],'Truncated selected endpoint type')
    dump(out/'NAMED-ENDPOINTS.json',named)
    named_by_name={r['name']:r for r in named}
    manuscript_receipt=None
    if SPEC.get('manuscript_correspondence'):
        correspondence=SPEC['manuscript_correspondence']
        coverage_path=ROOT/relative(correspondence['path'])
        require(sha(coverage_path)==correspondence['sha256'],'Manuscript correspondence changed during the build')
        coverage=json.loads(coverage_path.read_text())
        claims=[]
        for row in coverage['rows']:
            if row['status']=='CERT_LEAN':
                require(bool(row['endpoints']) and all(n in named_by_name for n in row['endpoints']),'Reviewed claim lacks a public interface: '+row['id'])
                claims.append({'id':row['id'],'status':'PASS_PUBLIC_ACCESS','endpoints':row['endpoints']})
        manuscript_receipt={'schema':'poisson-manuscript-public-interfaces-v1','status':'PASS',
            'scope':'Public access, kernel types, and axiom checks for the independently reviewed correspondence.',
            'coverage_sha256':correspondence['sha256'],'numbered_statements':coverage['numbered_statements'],
            'certified_claim_rows':len(claims),'distinct_public_interfaces':len(correspondence['public_endpoint_names']),
            'coverage_status_counts':coverage['status_counts'],'claims':claims}
        dump(out/'MANUSCRIPT-EXPORT-RECEIPT.json',manuscript_receipt)
    component_results={}
    for key,component in SPEC['components'].items():
        rows=[named_by_name[n] for n in component['public_names']]
        component_results[key]={'status':'PASS','receipt_sha256':component['receipt_sha256'],'public_declarations':len(rows),'public_theorems':sum(r['kind']=='theorem' for r in rows),'public_definitions':sum(r['kind']=='definition' for r in rows),'axioms':sorted(set().union(*(set(r['axioms']) for r in rows)))}
    for name,entry in SPEC['modules'].items():require(sha(sources[name])==entry['sha256'],'Source changed during build: '+name)
    require(sha(ROOT/'SOURCE-MANIFEST.json')==identity['source_manifest_sha256'] and sha(Path(__file__))==identity['rebuild_script_sha256'],'Source specification or wrapper changed during verification')
    dump(out/'EXPORT-SUMMARY.json',{'census':census[-1],'public_import_client':public_rows[0],'components':component_results,'original_named_endpoints':len(SPEC['original_named_endpoints'])})
    result={'schema':'poisson-self-contained-rebuild-v1','status':'PASS',**identity,
        'original_repository':SPEC['original_repository'],'original_commit':SPEC['original_commit'],
        'paper_iv_repository':SPEC['paper_iv_repository'],'paper_iv_source_commit':SPEC['paper_iv_source_commit'],
        'lean_version':version,'lean_binary_sha256':sha(lean),'mathlib_commit':SPEC['mathlib_commit'],
        'environment_identity_sha256':sha(out/'ENVIRONMENT-IDENTITY.json'),
        'dependency_revisions':expected_packages,'source_modules':len(SPEC['modules']),
        'source_modules_freshly_compiled':len(SPEC['modules'])-len(reused)-len(continued),'source_a_modules_reused':len(reused),
        'source_modules_reused_from_this_output':len(continued),'all_sources_compiled_in_this_output':not bool(reused),
        'generated_verification_modules':generated,'mathematics_modules_in_census':len(SPEC['census_modules']),
        'kernel_declarations':len(declarations),'kernel_theorems':census[-1]['theorems'],'kernel_proofs':census[-1]['proofs'],
        'public_proofs':len(public_proofs),'public_theorems':public_rows[0]['public_theorems'],
        'named_endpoints':len(named),'components':component_results,
        'axioms':sorted(set().union(*(set(r['axioms']) for r in declarations))),
        'public_module':SPEC['public_module'],'pending_claims':SPEC['pending_claims'],
        'kernel_catalog_sha256':sha(catalog),'public_proof_input_sha256':sha(public_input),
        'named_endpoint_catalog_sha256':sha(out/'NAMED-ENDPOINTS.json'),'module_receipts_sha256':sha(out/'MODULE-RECEIPTS.json'),
        'build_mode':'verified_source_A_cache' if reuse else 'fresh_source_compilation_with_checked_continuation' if continued else 'fresh_source_compilation'}
    if manuscript_receipt:result['manuscript_export_receipt_sha256']=sha(out/'MANUSCRIPT-EXPORT-RECEIPT.json')
    dump(out/'REBUILD-RECEIPT.json',result)
    print(json.dumps({k:result[k] for k in ['status','build_mode','source_modules','kernel_declarations','public_proofs','named_endpoints','components','pending_claims']}),flush=True)

if __name__=='__main__':
    try:main()
    except Exception as error:
        print('REBUILD FAILED: '+str(error),file=sys.stderr)
        raise SystemExit(1)
