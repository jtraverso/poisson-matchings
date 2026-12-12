"""Compile one supplement module against the read-only, hash-checked source A cache."""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,time,sys
P=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('module',nargs='?',default='PoissonGeneralActivity')
parser.add_argument('--frozen-root',type=Path,default=Path('/workspace/scratch/47a7184177c0/paper-iv-freeze-20261212/formal-closure-20261210'))
args=parser.parse_args();F=args.frozen_root.resolve();M=args.module
if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',M):raise ValueError('Invalid module name')
L=F/'runtime/lean-4.35.0-rc3-linux/bin/lean'
EXPECTED_LEAN='bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38'
BASE=json.loads((P/'BASE-DEPENDENCIES.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
if sha(L)!=EXPECTED_LEAN:raise ValueError('Compiler differs from frozen source A')
def source(m):
 rel=m.replace('.','/')+'.lean'
 if (P/rel).is_file():return P/rel,False
 if (F/'lean'/rel).is_file():return F/'lean'/rel,True
 return None,None
def object_file(m,frozen):
 return (F/'lean/.lake/build/lib/lean' if frozen else P/'.build')/(m.replace('.','/')+'.olean')
def imports(p):
 out=[]
 for line in p.read_text().splitlines():
  h=re.match(r'^\s*(?:(?:public|private|meta)\s+)?import\s+(.*)',line)
  if h:out.extend(n for n in h.group(1).split('--')[0].split() if re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',n))
 return list(dict.fromkeys(out))
def snapshot():
 out={};seen=set()
 def visit(m):
  if m in seen:return
  seen.add(m);s,frozen=source(m)
  if s is None:return
  if m!=M:
   o=object_file(m,frozen);row={'source_sha256':sha(s),'olean_sha256':sha(o),'frozen':frozen}
   if frozen:
    e=BASE['modules'][m]
    if row['source_sha256']!=e['source_sha256'] or row['olean_sha256']!=e['olean_sha256']:raise ValueError('Frozen dependency mismatch: '+m)
    receipt=F/e['strict_receipt']
    if sha(receipt)!=e['strict_receipt_sha256']:raise ValueError('Frozen receipt mismatch: '+m)
    r=json.loads(receipt.read_text())
    if r.get('status')!='PASS' or r.get('exit_code')!=0:raise ValueError('Frozen dependency lacks passing compilation: '+m)
   out[m]=row
  for d in imports(s):visit(d)
 visit(M)
 return out
S=P/(M.replace('.','/')+'.lean');O=object_file(M,False);O.parent.mkdir(parents=True,exist_ok=True)
logs=P/'logs';logs.mkdir(exist_ok=True)
n=len(list(logs.glob(M+'-attempt-*.log')))+1;log=logs/(M+f'-attempt-{n:03}.log')
env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,[P/'.build',F/'lean/.lake/build/lib/lean']+sorted((F/'lean/.lake/packages').glob('*/.lake/build/lib/lean'))))
h=sha(S);before=snapshot();start=time.monotonic()
cmd=[str(L),'-j1','-DwarningAsError=true','-o',str(O),str(S)]
with log.open('w') as stream:run=subprocess.run(cmd,cwd=P,env=env,stdout=stream,stderr=subprocess.STDOUT)
after=snapshot();stable=h==sha(S) and before==after
rec={'schema':'poisson-general-activity-strict-v1','module':M,'attempt':n,'status':'PASS' if run.returncode==0 and stable else 'FAIL','exit_code':run.returncode,'source_sha256':h,'source_and_dependencies_unchanged':stable,'dependencies':before,'elapsed_seconds':round(time.monotonic()-start,3),'lean_binary_sha256':sha(L),'lean_version':subprocess.check_output([str(L),'--version'],text=True).strip(),'command':cmd,'log':str(log.relative_to(P)),'log_sha256':sha(log),'source_anchor':BASE['source_anchor'],'base_manifest_sha256':sha(P/'BASE-DEPENDENCIES.json'),'lake_manifest_sha256':sha(F/'lean/lake-manifest.json'),'driver_sha256':sha(Path(__file__))}
if rec['status']=='PASS':rec['olean_sha256']=sha(O)
(P/(M+'-receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps({k:rec[k] for k in ['module','attempt','status','exit_code','elapsed_seconds','source_sha256','log']}))
if rec['status']!='PASS':print(log.read_text()[-16000:])
sys.exit(0 if rec['status']=='PASS' else 1)
