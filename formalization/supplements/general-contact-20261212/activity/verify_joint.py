"""Bind the two scoped receipts to the compiled joint contact endpoint."""
from pathlib import Path
import json,hashlib,re
P=Path(__file__).resolve().parent;U=P.parent/'uniqueness'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
a=json.loads((P/'ACTIVITY-CLOSURE-RECEIPT.json').read_text());u=json.loads((U/'GENERAL-UNIQUENESS-AUDIT.json').read_text())
assert a['status']==u['status']=='PASS' and a['source_anchor']==u['source_anchor']
records={}
for m in ['PoissonGeneralContactClosure','PoissonGeneralContactClosureClient']:
 r=json.loads((P/(m+'-receipt.json')).read_text());records[m]=r
 assert r['status']=='PASS' and r['exit_code']==0 and r['source_and_dependencies_unchanged']
 assert r['source_sha256']==sha(P/(m+'.lean')) and r['olean_sha256']==sha(P/'.build'/(m+'.olean'))
 assert r['log_sha256']==sha(P/r['log']) and r['driver_sha256']==sha(P/'compile_joint.py')
 assert r['base_manifest_sha256']==sha(P/'BASE-DEPENDENCIES.json')
 assert r['uniqueness_audit_sha256']==sha(U/'GENERAL-UNIQUENESS-AUDIT.json')
 assert not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s|debug\.skipKernelTC',(P/(m+'.lean')).read_text(),re.M)
rows=[]
for line in (P/records['PoissonGeneralContactClosureClient']['log']).read_text().splitlines():
 if line.startswith('IV_ENDPOINT_AUDIT_PASS '):rows.append(json.loads(line.split(' ',1)[1]))
assert len(rows)==1
r=rows[0];assert r['name']=='UnifiedPSD.PoissonGeneralContactClosure.unique_tangent_transcendental_contact' and r['kind']=='theorem'
assert set(r['axioms'])=={'propext','Classical.choice','Quot.sound'}
assert '⋯' not in r['type'] and '…' not in r['type']
(P/'JOINT-ENDPOINT.json').write_text(json.dumps(r,ensure_ascii=False,indent=2)+'\n')
names=json.loads((P/'PUBLIC-ENDPOINT-NAMES.json').read_text())
names += [x['name'] for x in json.loads((U/'PUBLIC-ENDPOINT-NAMES.json').read_text())]
names += [r['name']];assert len(names)==len(set(names))==41
files=['PoissonGeneralContactClosure.lean','PoissonGeneralContactClosureClient.lean','PoissonGeneralContactClosure-receipt.json','PoissonGeneralContactClosureClient-receipt.json','JOINT-ENDPOINT.json','compile_joint.py','verify_joint.py','ACTIVITY-CLOSURE-RECEIPT.json']
files += [records[x]['log'] for x in records]
rec={'schema':'poisson-general-contact-joint-closure-v1','status':'PASS','source_anchor':a['source_anchor'],'repository':a['repository'],'frozen_source_modified':False,'scope':'The general contact clauses of Poisson Theorem 3.2 for every rank at least three: unique positive contact, stationarity, and transcendence of both mass and activity.','public_joint_module':'PoissonGeneralContactClosure','joint_endpoint':r['name'],'public_declarations_across_both_supplements_and_joint_endpoint':41,'public_proofs_across_both_supplements_and_joint_endpoint':37,'public_definitions_across_both_supplements':4,'axioms':r['axioms'],'activity_receipt_sha256':sha(P/'ACTIVITY-CLOSURE-RECEIPT.json'),'uniqueness_receipt_path':'../uniqueness/GENERAL-UNIQUENESS-AUDIT.json','uniqueness_receipt_sha256':sha(U/'GENERAL-UNIQUENESS-AUDIT.json'),'lean_version':a['lean_version'],'lean_binary_sha256':a['lean_binary_sha256'],'files':{x:sha(P/x) for x in files}}
(P/'GENERAL-CONTACT-CLOSURE-RECEIPT.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps({k:rec[k] for k in ['status','joint_endpoint','public_declarations_across_both_supplements_and_joint_endpoint','axioms']}))
