"""Compile the joint contact endpoint and client against the two scoped supplements."""
from pathlib import Path
import argparse,hashlib,json,os,subprocess,time
P=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--frozen-root',type=Path,default=Path('/workspace/scratch/47a7184177c0/paper-iv-freeze-20261212/formal-closure-20261210'))
ap.add_argument('--uniqueness-root',type=Path,default=P.parent/'uniqueness')
a=ap.parse_args();F=a.frozen_root.resolve();U=a.uniqueness_root.resolve();L=F/'runtime/lean-4.35.0-rc3-linux/bin/lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
BASE=json.loads((P/'BASE-DEPENDENCIES.json').read_text());UR=json.loads((U/'GENERAL-UNIQUENESS-AUDIT.json').read_text())
assert UR['status']=='PASS' and UR['source_anchor']==BASE['source_anchor']
assert sha(L)==UR['lean_binary_sha256']=='bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38'
def snapshot(joint=False):
 out={}
 for m,e in BASE['modules'].items():
  src=F/e['source'];obj=F/'lean/.lake/build/lib/lean'/(m.replace('.','/')+'.olean')
  row={'source_sha256':sha(src),'olean_sha256':sha(obj),'origin':'sourceA'}
  assert row['source_sha256']==e['source_sha256'] and row['olean_sha256']==e['olean_sha256']
  out[m]=row
 for m in ['QuadraticAlgebraicity','PoissonGeneralActivity']:
  r=json.loads((P/(m+'-receipt.json')).read_text());row={'source_sha256':sha(P/(m+'.lean')),'olean_sha256':sha(P/'.build'/(m+'.olean')),'origin':'activity'}
  assert r['status']=='PASS' and r['source_and_dependencies_unchanged']
  assert row['source_sha256']==r['source_sha256'] and row['olean_sha256']==r['olean_sha256']
  out[m]=row
 for m in ['GeneralContactUniqueness','PoissonGeneralUniqueness']:
  r=UR['strict_compilation'][m];row={'source_sha256':sha(U/(m+'.lean')),'olean_sha256':sha(U/(m+'.olean')),'origin':'uniqueness'}
  assert r['status']=='PASS' and row['source_sha256']==r['source_sha256'] and row['olean_sha256']==r['olean_sha256']
  out[m]=row
 if joint:out['PoissonGeneralContactClosure']={'source_sha256':sha(P/'PoissonGeneralContactClosure.lean'),'olean_sha256':sha(P/'.build/PoissonGeneralContactClosure.olean'),'origin':'joint'}
 return out
env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,[P/'.build',U,F/'lean/.lake/build/lib/lean']+sorted((F/'lean/.lake/packages').glob('*/.lake/build/lib/lean'))))
for i,m in enumerate(['PoissonGeneralContactClosure','PoissonGeneralContactClosureClient']):
 source=P/(m+'.lean');obj=P/'.build'/(m+'.olean');before=snapshot(bool(i));h=sha(source)
 n=len(list((P/'logs').glob(m+'-attempt-*.log')))+1;log=P/'logs'/(m+f'-attempt-{n:03}.log')
 start=time.monotonic();cmd=[str(L),'-j1','-DwarningAsError=true','-o',str(obj),str(source)]
 with log.open('w') as stream:r=subprocess.run(cmd,cwd=P,env=env,stdout=stream,stderr=subprocess.STDOUT)
 stable=before==snapshot(bool(i)) and h==sha(source)
 row={'schema':'poisson-joint-contact-strict-v1','module':m,'status':'PASS' if r.returncode==0 and stable else 'FAIL','exit_code':r.returncode,'source_and_dependencies_unchanged':stable,'command':cmd,'elapsed_seconds':round(time.monotonic()-start,3),'source_sha256':h,'dependencies':before,'source_anchor':BASE['source_anchor'],'repository':BASE['repository'],'base_manifest_sha256':sha(P/'BASE-DEPENDENCIES.json'),'uniqueness_audit_sha256':sha(U/'GENERAL-UNIQUENESS-AUDIT.json'),'lean_binary_sha256':sha(L),'driver_sha256':sha(Path(__file__)),'log':str(log.relative_to(P)),'log_sha256':sha(log)}
 if row['status']=='PASS':row['olean_sha256']=sha(obj)
 (P/(m+'-receipt.json')).write_text(json.dumps(row,indent=2)+'\n')
 print(json.dumps({k:row[k] for k in ['module','status','exit_code','elapsed_seconds','source_sha256']}),flush=True)
 if row['status']!='PASS':print(log.read_text()[-12000:]);raise SystemExit(1)
