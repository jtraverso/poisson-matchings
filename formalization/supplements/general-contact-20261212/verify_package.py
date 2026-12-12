#!/usr/bin/env python3
"""Verify supplement bytes, complete public-source inventory, and archived receipts."""
from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=json.loads((R/'MANIFEST.json').read_text())
actual={p.relative_to(R).as_posix() for p in R.rglob('*') if p.is_file() and p.name!='MANIFEST.json' and '__pycache__' not in p.parts}
assert actual==set(manifest['files']),'Missing or unrecorded package file'
for name,digest in manifest['files'].items():
 p=Path(name);assert not p.is_absolute() and '..' not in p.parts
 assert sha(R/p)==digest,'Hash mismatch: '+name
spec=json.loads((R/'SUPPLEMENT.json').read_text());names=[]
for module,e in spec['supplement_modules'].items():
 p=R/e['path'];assert sha(p)==e['sha256']
 text=p.read_text();decls=re.findall(r'^(?:noncomputable\s+)?(?:theorem|lemma|def) ([A-Za-z0-9_]+)',text,re.M)
 if decls:
  namespace=re.search(r'^namespace ([A-Za-z0-9_.]+)$',text,re.M).group(1)
  names.extend(namespace+'.'+n for n in decls)
  assert not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s|debug\.skipKernelTC',text,re.M)
assert len(names)==len(set(names))==41 and set(names)==set(spec['public_endpoint_names'])
a=json.loads((R/'activity/ACTIVITY-CLOSURE-RECEIPT.json').read_text())
j=json.loads((R/'activity/GENERAL-CONTACT-CLOSURE-RECEIPT.json').read_text())
u=json.loads((R/'uniqueness/GENERAL-UNIQUENESS-AUDIT.json').read_text())
assert a['status']==j['status']==u['status']=='PASS'
assert a['source_anchor']==j['source_anchor']==u['source_anchor']==spec['source_commit']
assert a['repository']==j['repository']==u['repository']==spec['source_repository']
for receipt,sub,key in [(a,'activity','anchors'),(j,'activity','files'),(u,'uniqueness','files')]:
 for name,digest in receipt[key].items():assert sha(R/sub/name)==digest,'Recorded receipt anchor mismatch: '+name
assert sha(R/'uniqueness/GENERAL-UNIQUENESS-AUDIT.json')==j['uniqueness_receipt_sha256']
assert set(j['axioms'])==set(spec['allowed_axioms'])
print(json.dumps({'status':'PASS_PACKAGE_INTEGRITY','base_commit':spec['source_commit'],'public_declarations':41,'recorded_kernel_status':'PASS'}))
