from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / 'formal-closure-20261210'
MODULES = ['OddHeterogeneous', 'UnrestrictedMass', 'RescaledUpperLimit',
           'K5Example', 'PoissonAuxiliary', 'AuxiliaryPublicClient']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

rows = json.loads((HERE/'PUBLIC-DECLARATIONS.json').read_text())
receipts = {}
errors = []
for name in MODULES:
    r = json.loads((HERE/(name+'-receipt.json')).read_text())
    source = HERE/(name+'.lean')
    obj = HERE/'.build'/(name+'.olean')
    log = HERE/r['log']
    if r['status'] != 'PASS' or r['exit_code'] or r['warnings']:
        errors.append(name+': strict compilation failed')
    if sha(source) != r['source_sha256'] or sha(obj) != r.get('olean_sha256'):
        errors.append(name+': source/object changed')
    if sha(log) != r['log_sha256']:
        errors.append(name+': log changed')
    if re.search(r'\b(sorry|admit|native_decide)\b|(?m:^\s*(?:axiom|opaque|constant)\s)',source.read_text()):
        errors.append(name+': unexpected proof escape or declaration')
    receipts[name] = r

client = HERE/receipts['AuxiliaryPublicClient']['log']
actual = []
for line in client.read_text().splitlines():
    if line.startswith('IV_ENDPOINT_AUDIT_PASS '):
        actual.append(json.loads(line.split(' ',1)[1]))
if [r['name'] for r in rows] != [r['name'] for r in actual]:
    errors.append('public declaration list does not match client output')
for expected, result in zip(rows,actual):
    if expected['kind'] != result['kind'] or expected['module'] != result['module']:
        errors.append(expected['name']+': module/kind mismatch')
    if set(result['axioms']) - ALLOWED:
        errors.append(expected['name']+': unexpected transitive axiom')

direct = {}
for module in MODULES:
    text = (HERE/(module+'.lean')).read_text()
    for dependency in re.findall(r'^(?:public\s+)?import\s+(?:all\s+)?([\w.]+)',text,re.M):
        if dependency in MODULES:
            continue
        if dependency == 'Mathlib':
            source = BASE/'lean/.lake/packages/mathlib/Mathlib.lean'
            obj = BASE/'lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean'
        else:
            source = BASE/'lean'/(dependency.replace('.','/')+'.lean')
            obj = BASE/'lean/.lake/build/lib/lean'/(dependency.replace('.','/')+'.olean')
        direct[dependency] = {'source_sha256':sha(source),'olean_sha256':sha(obj),
                              'source_origin':'Paper IV sourceA; Poisson modules match v1.0 blobs'}

out = {'schema':'poisson-auxiliary-wrapper-audit-v1',
       'status':'PASS' if not errors else 'FAIL','errors':errors,
       'source_anchor':'6b69e4838e5e7d8d45680404d9a174fc4eefe6a1',
       'poisson_anchor':'b36f9d30eed01e28f190079b8a2dd646171d9695',
       'lean_binary_sha256':sha(BASE/'runtime/lean-4.35.0-rc3-linux/bin/lean'),
       'mathlib_commit':'c55e6e786f49471c72fbddbec5415808896aec1e',
       'source_modules':4,'public_declarations':len(actual),
       'public_theorems':sum(r['kind']=='theorem' for r in actual),
       'public_definitions':sum(r['kind']=='definition' for r in actual),
       'allowed_axioms':sorted(ALLOWED),'receipts':receipts,
       'direct_base_dependencies':direct,'declarations':actual,
       'source_manifest':{p.name:sha(p) for p in sorted(HERE.glob('*.lean'))}}
(HERE/'AUXILIARY-LEAN-AUDIT.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in
                 {'receipts','declarations','source_manifest','direct_base_dependencies'}},indent=2))
if errors:
    raise SystemExit(1)
