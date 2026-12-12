from pathlib import Path
import os, subprocess, sys, hashlib, json, datetime

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1] / 'formal-closure-20261210'
LEAN = ROOT / 'runtime/lean-4.35.0-rc3-linux/bin/lean'
env = os.environ.copy()
paths = [HERE, ROOT/'lean/.lake/build/lib/lean']
paths += sorted((ROOT/'lean/.lake/packages').glob('*/.lake/build/lib/lean'))
env['LEAN_PATH'] = os.pathsep.join(map(str, paths))
env['PATH'] = str(LEAN.parent) + os.pathsep + env.get('PATH','')
source = HERE / (sys.argv[1] if len(sys.argv)>1 else 'GeneralContactUniqueness.lean')
out = source.with_suffix('.olean')
command = [str(LEAN), '-j1', '-DwarningAsError=true', '-o',str(out),str(source)]
p = subprocess.run(command,cwd=HERE,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
source.with_suffix('.compile.log').write_text(p.stdout)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
receipt={'time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS' if p.returncode==0 else 'FAIL','exit_code':p.returncode,'source':source.name,'source_sha256':sha(source),'command':command,'log_sha256':sha(source.with_suffix('.compile.log'))}
if p.returncode==0:receipt['olean_sha256']=sha(out)
source.with_suffix('.receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(p.stdout,end=''); print(json.dumps(receipt))
sys.exit(p.returncode)
