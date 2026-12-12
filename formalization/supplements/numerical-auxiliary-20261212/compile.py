"""Strict local compilation for the supplementary Poisson certificates.
The immutable numerical component and frozen runtime are read-only dependencies.
"""
from pathlib import Path
import datetime, hashlib, json, os, re, subprocess, sys, time
HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]/'formal-closure-20261210'
LEAN=BASE/'runtime/lean-4.35.0-rc3-linux/bin/lean'
BUILD=HERE/'.build'
NUMERICAL=HERE.parent/'numerical/.build'
MODULES=['IntervalCertificates','ContactModels','ContactIntervals','ContactDerivatives',
 'ContactExponential','NewtonBranch','ResidualJacobian','CapEnvelopeModels',
 'CapEnvelopeCertificates','CapEnvelopeRoot','QuarticMargins','ContactResidualWitness']
CLIENT='AuxiliaryPublicClient'
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join(map(str,[BUILD,NUMERICAL,BASE/'lean/.lake/build/lib/lean',
 *sorted((BASE/'lean/.lake/packages').glob('*/.lake/build/lib/lean'))]))
env['PATH']=str(LEAN.parent)+os.pathsep+env.get('PATH','')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def compile_one(module):
    if module not in MODULES+[CLIENT]:raise ValueError('Unknown certificate module: '+module)
    source=HERE/(module+'.lean');obj=BUILD/(module+'.olean')
    BUILD.mkdir(exist_ok=True);(HERE/'logs').mkdir(exist_ok=True)
    log=HERE/'logs'/(module+'.log')
    command=[str(LEAN),'-j1','-DwarningAsError=true','-o',str(obj),str(source)]
    before=sha(source);start=time.monotonic()
    with log.open('w') as stream:
        p=subprocess.run(command,cwd=HERE,env=env,stdout=stream,stderr=subprocess.STDOUT,text=True)
    assert sha(source)==before,'Source changed during compilation'
    warnings=len(re.findall(r'(?m)^.*: warning:',log.read_text()))
    ok=p.returncode==0 and warnings==0
    r={'status':'PASS' if ok else 'FAIL','exit_code':p.returncode,'warnings':warnings,
       'module':module,'source':str(source.relative_to(HERE)),'source_sha256':before,
       'command':command,'log_sha256':sha(log),'elapsed_seconds':round(time.monotonic()-start,3),
       'time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
    if ok:r['olean_sha256']=sha(obj)
    (HERE/'logs'/(module+'-receipt.json')).write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(r),flush=True)
    if not ok:
        print(log.read_text(),flush=True);raise SystemExit(p.returncode or 1)
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('usage: python compile.py MODULE | --all')
    if not (NUMERICAL/'EightPrintedPrecision.olean').is_file():
        raise SystemExit('Build the immutable numerical component first; no external certificates are substituted.')
    for module in MODULES+[CLIENT] if sys.argv[1]=='--all' else [sys.argv[1].removesuffix('.lean')]:
        compile_one(module)
