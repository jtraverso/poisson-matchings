#!/usr/bin/env python3
"""Focused package corruption and isolation checks; no mathematical compilation."""
from pathlib import Path
import argparse,hashlib,json,shutil,subprocess,sys,tempfile

ROOT=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--package',type=Path,default=ROOT if (ROOT/'SOURCE-MANIFEST.json').exists() else ROOT/'branch-staging/formalization/supplements/poisson-closure-20261212')
parser.add_argument('--report',type=Path,default=Path(tempfile.gettempdir())/'poisson-package-validation.json')
args=parser.parse_args()
PACKAGE=args.package.resolve()
checks=[]
def run(args):return subprocess.run([sys.executable,'-B']+list(map(str,args)),capture_output=True,text=True)
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def check(name,condition,output=''):
    if not condition:raise AssertionError(name+'\n'+output)
    checks.append({'test':name,'status':'PASS'})
def refresh(package):
    files={p.relative_to(package).as_posix():sha(p) for p in sorted(package.rglob('*')) if p.is_file() and p.name!='MANIFEST.json' and '__pycache__' not in p.parts}
    (package/'MANIFEST.json').write_text(json.dumps({'schema':'poisson-supplement-package-files-v1','files':files},indent=2)+'\n')

with tempfile.TemporaryDirectory(prefix='poisson-package-negative-') as temporary:
    tmp=Path(temporary);package=tmp/'package';shutil.copytree(PACKAGE,package)
    positive=run([package/'verify_package.py'])
    check('intact package accepted',positive.returncode==0,positive.stderr)
    prepared=run([package/'rebuild.py','--output-dir',tmp/'prepared','--prepare-only'])
    expected=len(json.loads((package/'SOURCE-MANIFEST.json').read_text())['modules'])
    check('all self-contained sources prepared in isolated output',prepared.returncode==0 and len(list((tmp/'prepared/project').rglob('*.lean')))==expected,prepared.stderr)
    manifest=(package/'MANIFEST.json').read_bytes();spec=(package/'SOURCE-MANIFEST.json').read_bytes()
    source=package/'lean/QuadraticAlgebraicity.lean';original=source.read_bytes();source.write_bytes(original+b'\n')
    bad=run([package/'verify_package.py'])
    check('changed theorem source rejected',bad.returncode!=0 and 'hash differs' in bad.stderr,bad.stderr)
    source.write_bytes(original)
    changed=json.loads(spec);changed['modules']['QuadraticAlgebraicity']['path']='../escape.lean'
    (package/'SOURCE-MANIFEST.json').write_text(json.dumps(changed));refresh(package)
    bad=run([package/'verify_package.py'])
    check('traversal source path rejected with updated package manifest',bad.returncode!=0 and 'Unsafe package path' in bad.stderr,bad.stderr)
    (package/'SOURCE-MANIFEST.json').write_bytes(spec);(package/'MANIFEST.json').write_bytes(manifest)
    extra=package/'lean/Unlisted.lean';extra.write_text('import Mathlib\n');refresh(package)
    bad=run([package/'verify_package.py'])
    check('unlisted source rejected with updated package manifest',bad.returncode!=0 and 'Unlisted or missing Lean source' in bad.stderr,bad.stderr)
    extra.unlink();(package/'MANIFEST.json').write_bytes(manifest)
    forbidden=package/'unexpected-output'
    bad=run([package/'rebuild.py','--output-dir',forbidden,'--prepare-only'])
    check('source-overlapping output rejected before writing',bad.returncode!=0 and not forbidden.exists() and 'separate from the supplement source' in bad.stderr,bad.stderr)
    lock=package/'lean/lake-manifest.json';lock_bytes=lock.read_bytes()
    changed=json.loads(lock_bytes)
    next(item for item in changed['packages'] if item['name']=='mathlib')['rev']='0'*40
    lock.write_text(json.dumps(changed));refresh(package)
    bad=run([package/'verify_package.py'])
    check('inconsistent Mathlib lock rejected with updated package manifest',bad.returncode!=0 and 'Mathlib pin disagree' in bad.stderr,bad.stderr)
    lock.write_bytes(lock_bytes);(package/'MANIFEST.json').write_bytes(manifest)
    prepared=tmp/'prepared'
    # Negative fixtures are deliberately not compilation receipts or proof evidence.
    (prepared/'MODULE-RECEIPTS.json').write_text(json.dumps({'test_fixture':{'status':'INVALID_TEST_ONLY'}}))
    prior_pins={name:(prepared/'project'/name).read_bytes() for name in ['lean-toolchain','lake-manifest.json']}
    bad=run([package/'rebuild.py','--output-dir',prepared,'--resume','--prepare-only'])
    check('continuation without prior environment rejected before overwriting pins',bad.returncode!=0 and 'lacks a recorded prior build environment' in bad.stderr and all((prepared/'project'/name).read_bytes()==data for name,data in prior_pins.items()),bad.stderr)
    (prepared/'ENVIRONMENT-IDENTITY.json').write_text('{}\n')
    bad=run([package/'rebuild.py','--output-dir',prepared,'--resume','--prepare-only'])
    check('continuation with different environment rejected before overwriting pins',bad.returncode!=0 and 'Continuation environment differs' in bad.stderr and all((prepared/'project'/name).read_bytes()==data for name,data in prior_pins.items()),bad.stderr)

result={'schema':'poisson-integration-package-validation-v1','status':'PASS','scope':'Integrity, complete source preparation, corruption refusal, and output isolation; this report does not claim Lean compilation.','source_manifest_sha256':sha(PACKAGE/'SOURCE-MANIFEST.json'),'rebuild_script_sha256':sha(PACKAGE/'rebuild.py'),'verify_script_sha256':sha(PACKAGE/'verify_package.py'),'test_script_sha256':sha(Path(__file__)),'checks':checks}
out=args.report.resolve();out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':'PASS','checks':len(checks),'receipt':str(out)}))
