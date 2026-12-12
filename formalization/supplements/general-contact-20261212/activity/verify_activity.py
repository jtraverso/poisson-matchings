"""Check strict receipts and complete public endpoint audit; no compilation."""
from pathlib import Path
import hashlib,json,re
P=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
modules=['QuadraticAlgebraicity','PoissonGeneralActivity','PoissonGeneralActivityPublicClient']
anchors={};receipts={}
for m in modules:
 path=P/(m+'-receipt.json');r=json.loads(path.read_text());receipts[m]=r
 assert r['schema']=='poisson-general-activity-strict-v1'
 assert r['status']=='PASS' and r['exit_code']==0 and r['source_and_dependencies_unchanged']
 assert r['source_sha256']==sha(P/(m+'.lean'))
 assert r['olean_sha256']==sha(P/'.build'/(m+'.olean'))
 assert r['log_sha256']==sha(P/r['log'])
 assert r['base_manifest_sha256']==sha(P/'BASE-DEPENDENCIES.json')
 assert r['driver_sha256']==sha(P/'compile_activity.py')
 anchors[path.name]=sha(path)
 for item in [m+'.lean',r['log']]:anchors[item]=sha(P/item)
allowed={'propext','Classical.choice','Quot.sound'}
names=json.loads((P/'PUBLIC-ENDPOINT-NAMES.json').read_text());rows=[]
for line in (P/receipts[modules[-1]]['log']).read_text().splitlines():
 if line.startswith('IV_ENDPOINT_AUDIT_PASS '):rows.append(json.loads(line.split(' ',1)[1]))
assert [x['name'] for x in rows]==names
for row in rows:
 assert set(row['axioms'])<=allowed
 assert row['kind'] in ['theorem','definition'] and row['module'] in modules[:2]
 assert row['type'] and '⋯' not in row['type'] and '…' not in row['type']
actual=['UnifiedPSD.GeneralMassActivityAlgebra.isAlgebraic_of_quadratic']
actual+=['UnifiedPSD.GeneralActivityContact.'+x for x in re.findall(r'^(?:theorem|def) (\w+)',(P/'PoissonGeneralActivity.lean').read_text(),re.M)]
assert actual==names
for m in modules[:2]:
 assert not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s|debug\.skipKernelTC',(P/(m+'.lean')).read_text(),re.M)
(P/'PUBLIC-ENDPOINTS.json').write_text(json.dumps(rows,ensure_ascii=False,indent=2)+'\n')
for name in ['BASE-DEPENDENCIES.json','PUBLIC-ENDPOINT-NAMES.json','PUBLIC-ENDPOINTS.json','compile_activity.py','verify_activity.py']:anchors[name]=sha(P/name)
base=json.loads((P/'BASE-DEPENDENCIES.json').read_text())
result={'schema':'poisson-general-activity-closure-v1','status':'PASS','source_anchor':base['source_anchor'],'repository':base['repository'],'frozen_source_modified':False,'scope':'Activity transcendence at every positive stationary Poisson contact and actual-optimum specialization for every rank at least three.','uniqueness_claimed_here':False,'new_public_declarations':len(rows),'new_public_theorems':sum(x['kind']=='theorem' for x in rows),'new_public_definitions':sum(x['kind']=='definition' for x in rows),'permitted_axioms':sorted(allowed),'observed_axioms':sorted(set().union(*(set(x['axioms']) for x in rows))),'frozen_dependency_modules_checked':len(base['modules']),'strict_compile_modules':modules,'public_import':'PoissonGeneralActivity','lean_version':receipts[modules[-1]]['lean_version'],'lean_binary_sha256':receipts[modules[-1]]['lean_binary_sha256'],'anchors':anchors}
(P/'ACTIVITY-CLOSURE-RECEIPT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','new_public_declarations','new_public_theorems','new_public_definitions','observed_axioms','frozen_dependency_modules_checked']}))
