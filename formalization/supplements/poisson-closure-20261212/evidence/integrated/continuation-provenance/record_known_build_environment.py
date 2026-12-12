#!/usr/bin/env python3
"""One-time metadata upgrade, restricted to the observed 165-source PASS build.

This is historical audit tooling, not a generic cache-admission path. The new
public wrapper requires a recorded environment and never infers one from an
unidentified cache. The exact receipt hashes below bind this upgrade to the
controlled source build performed in this session.
"""
from pathlib import Path
import hashlib,json,subprocess

ACTIVITY=Path(__file__).resolve().parent
OUT=ACTIVITY/'integrated-rebuild'
PACKAGE=ACTIVITY/'branch-staging/formalization/supplements/poisson-closure-20261212'
FREEZE=ACTIVITY.parent.parent/'formal-closure-20261210'
LEAN=Path('/workspace/scratch/079e273c40df/recovery/runtime/lean-4.35.0-rc3-linux/bin/lean')
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
assert sha(OUT/'SOURCE-BUILD-RECEIPT.json')=='7fa52dd3eeae0e48b72a4dca05e781bdbdc4f2b978b3aeea0e33f5e9eafdcc40'
assert sha(OUT/'MODULE-RECEIPTS.json')=='a817bbf4efaf67399a759cbbec99acdf0a9d0d032930d5393b087bcfe7cb49ea'
source=json.loads((OUT/'SOURCE-BUILD-RECEIPT.json').read_text())
spec=json.loads((PACKAGE/'SOURCE-MANIFEST.json').read_text())
assert source['status']=='PASS_SOURCE_BUILD' and source['source_modules']==165
assert source['all_sources_compiled_in_this_output'] and source['source_a_modules_reused']==0
assert source['source_manifest_sha256']==sha(PACKAGE/'SOURCE-MANIFEST.json')
assert sha(LEAN)==source['lean_binary_sha256']==spec['lean_linux_x86_64_sha256']
assert subprocess.check_output([str(LEAN),'--version'],text=True).strip()==source['lean_version']
assert source['mathlib_commit']==spec['mathlib_commit']=='c55e6e786f49471c72fbddbec5415808896aec1e'
for filename in ['lean-toolchain','lake-manifest.json']:
    assert (OUT/'project'/filename).read_bytes()==(PACKAGE/'lean'/filename).read_bytes()==(FREEZE/'lean'/filename).read_bytes()
packages={p['name']:p['rev'] for p in json.loads((OUT/'project/lake-manifest.json').read_text())['packages']}
for name,revision in packages.items():
    path=FREEZE/'lean/.lake/packages'/name
    assert subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()==revision
    assert subprocess.run(['git','-C',str(path),'diff','--quiet','HEAD','--']).returncode==0
rows=json.loads((OUT/'MODULE-RECEIPTS.json').read_text());assert len(rows)==165
artifact_count=0
for module,row in rows.items():
    assert row['status'] in ('PASS','REUSED_STRICT_BUILD')
    assert row['source_sha256']==spec['modules'][module]['sha256']
    origin=row.get('origin_compilation',row)
    assert origin['status']=='PASS' and origin['exit_code']==0 and origin['warnings']==0 and origin['source_and_dependencies_unchanged']
    assert sha(OUT/origin['log'])==origin['log_sha256']
    assert row['artifacts_sha256']
    for relative,digest in row['artifacts_sha256'].items():
        path=OUT/relative;assert path.resolve().is_relative_to(OUT)
        assert sha(path)==digest;artifact_count+=1
    assert sha(OUT/'project/.lake/build/lib/lean'/(module.replace('.','/')+'.olean'))==row['olean_sha256']
environment={'schema':'poisson-build-environment-v1','lean_toolchain':spec['lean_toolchain'],
    'lean_binary_sha256':sha(LEAN),'lean_commit':spec['lean_commit'],'mathlib_commit':spec['mathlib_commit'],
    'dependency_revisions':packages,'compiler_options':['-j1','-DwarningAsError=true']}
path=OUT/'ENVIRONMENT-IDENTITY.json'
with path.open('x') as stream:stream.write(json.dumps(environment,indent=2)+'\n')
receipt={'schema':'poisson-known-build-environment-record-v1','status':'VERIFIED_SPECIFIC_BUILD',
    'scope':'One-time environment record for the exact observed 165-source strict build; no generic legacy-cache inference is enabled.',
    'source_build_receipt_sha256':sha(OUT/'SOURCE-BUILD-RECEIPT.json'),'module_receipts_sha256':sha(OUT/'MODULE-RECEIPTS.json'),
    'environment_identity_sha256':sha(path),'lean_binary_sha256':sha(LEAN),'dependency_revisions':packages,
    'source_modules_checked':len(rows),'compiled_artifacts_checked':artifact_count,'source_a_objects_reused':0,
    'audit_script_sha256':sha(Path(__file__))}
(OUT/'ENVIRONMENT-MIGRATION-RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
