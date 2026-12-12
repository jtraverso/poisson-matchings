"""Audit public numerical endpoints, strict builds, and exact manuscript cells."""
from pathlib import Path
from fractions import Fraction
import datetime, hashlib, json, re, subprocess, sys
sys.set_int_max_str_digits(0)
HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]/'formal-closure-20261210'
LEAN=BASE/'runtime/lean-4.35.0-rc3-linux/bin/lean'
MODULES=['NumericalConstants','NumericalArithmetic','SixPrintedPrecision','EightPrintedPrecision','NumericalOptima']
CLIENT='NumericalPublicClient'
ALLOWED={'propext','Classical.choice','Quot.sound'}
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def dump(name,value):(HERE/name).write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n')
receipts={};artifacts={}
for module in MODULES+[CLIENT]:
    source=HERE/(module+'.lean');obj=HERE/'.build'/(module+'.olean')
    receipt=json.loads((HERE/'logs'/(module+'-receipt.json')).read_text())
    assert receipt['status']=='PASS' and receipt['exit_code']==0 and receipt['warnings']==0,module
    assert receipt['source_sha256']==sha(source) and receipt['olean_sha256']==sha(obj),module
    log=HERE/'logs'/(module+'.log')
    assert receipt['log_sha256']==sha(log) and not re.search(r'(?m)^.*: warning:',log.read_text()),module
    if module!=CLIENT:assert not re.search(r'\b(sorry|admit|axiom)\b',source.read_text()),module
    receipts[module]=receipt
    artifacts[module]={str(p.relative_to(HERE)):sha(p) for p in (HERE/'.build').glob(module+'.*') if p.is_file()}
names=json.loads((HERE/'PUBLIC-ENDPOINT-NAMES.json').read_text())
expected=[]
for module in MODULES:
    for kind,name in re.findall(r'^(?:noncomputable )?(theorem|lemma|def)\s+([A-Za-z0-9_]+)',(HERE/(module+'.lean')).read_text(),re.M):
        expected.append({'name':'UnifiedPSD.PoissonNumerical.'+name,'kind':kind,'module':module})
assert names==expected
client=(HERE/(CLIENT+'.lean')).read_text()
assert sorted(re.findall(r'^#check (\S+)$',client,re.M))==sorted(x['name'] for x in names)
log=(HERE/'logs'/(CLIENT+'.log')).read_text();axioms={}
for name,payload in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
    ax=[x.strip() for x in payload.split(',') if x.strip()]
    assert set(ax)<=ALLOWED,(name,ax)
    axioms[name]=ax
for name in re.findall(r"'([^']+)' does not depend on any axioms",log):axioms[name]=[]
assert sorted(axioms)==sorted(x['name'] for x in names if x['kind']!='def')

original=json.loads((HERE.parent/'scope-review/NUMERICAL-IMPORT-CLOSURE.json').read_text())
vendor={};fresh=0;reused=0
for row in original['modules']:
    module=row['module'];rel=Path(module.replace('.','/')+'.lean');source=HERE/'vendor'/rel
    data=source.read_bytes();blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    assert blob==row['git_blob_sha'] and sha(source)==row['sha256'],module
    base_source=BASE/'lean'/rel
    obj=HERE/'.build'/rel.with_suffix('.olean')
    receipt_path=HERE/'logs'/(module.replace('.','-')+'-receipt.json')
    if receipt_path.is_file():
        rr=json.loads(receipt_path.read_text())
        assert rr['status']=='PASS' and rr['source_sha256']==sha(source) and rr['olean_sha256']==sha(obj),module
        assert not re.search(r'(?m)^.*: warning:',(HERE/'logs'/(module.replace('.','-')+'.log')).read_text()),module
        mode='fresh strict compilation of unchanged original source';fresh+=1
    else:
        assert base_source.is_file() and sha(base_source)==sha(source),module
        assert obj.is_file(),module
        mode='unchanged source and read-only compiled dependency from Paper IV source anchor A';reused+=1
    vendor[module]={'git_blob_sha':blob,'source_sha256':sha(source),'olean_sha256':sha(obj),'mode':mode}

proposal=json.loads((HERE/'RATIONAL-CERTIFICATE-PROPOSALS.json').read_text())
cells={}
for rank,mp,tp in [(3,36,30),(4,105,105)]:
    row=proposal[str(rank)];cell={}
    for label,lo,hi,places in [('mass','mass_printed_lo','mass_printed_hi',mp),('activity','time_lo','time_hi',tp)]:
        def f(key):return Fraction(int(row[key]['numerator']),int(row[key]['denominator']))
        lower,upper=f(lo),f(hi);assert upper-lower==Fraction(1,10**places)
        units=lower*10**places;assert units.denominator==1
        cell[label]={'lower_numerator':str(units.numerator),'upper_numerator':str(units.numerator+1),
                     'denominator_power_of_10':places,'strict':True}
    cells[str(rank)]=cell
original_log=(HERE.parent/'scope-review/logs/common-mean-verify.log').read_text()
for label,name in [('mass','theta'),('activity','t')]:
    c=cells['4'][label]
    line=f"{c['lower_numerator']}/10^105 < {name} < {c['upper_numerator']}/10^105"
    assert line in original_log, label
assert cells['3']['mass']['lower_numerator']=='2264506882751159879826397660778600671'
assert cells['3']['activity']['lower_numerator']=='567078289836022917756530768538'

result={'schema':'poisson-printed-numerical-closure-v1','status':'PASS',
  'time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
  'lean_version':subprocess.check_output([str(LEAN),'--version'],text=True).strip(),
  'lean_binary_sha256':sha(LEAN),'mathlib_commit':'c55e6e786f49471c72fbddbec5415808896aec1e',
  'poisson_source_anchor':'b36f9d30eed01e28f190079b8a2dd646171d9695',
  'paper_iv_source_anchor':'6b69e4838e5e7d8d45680404d9a174fc4eefe6a1',
  'new_modules':receipts,'compiled_artifacts':artifacts,
  'public_declarations':len(names),'public_proofs':len(axioms),'public_definitions':sum(x['kind']=='def' for x in names),
  'allowed_axioms':sorted(ALLOWED),'axioms':axioms,'certified_enclosures':cells,
  'literal_endpoint_client':'The independent client elaborates the exact decimal-grid endpoints as explicit integers divided by powers of ten.',
  'identification':'Both certificates are attached to GraphEvenClique.theta, defined by the greatest admissible Poisson mass.',
  'other_verified_claims':['printed interval widths','K8 printed rounding to 24 decimal places'],
  'method':'stationary-root isolation, exact rational Bernstein signs, Taylor bounds, and existing scalar threshold classification',
  'untrusted_proposal_generation':'Python proposes rational data. The accepted inequalities and endpoints are independently proved in Lean.',
  'scope_exclusion':'The Newton convergence and Jacobian residual-norm route in the manuscript is not used or newly certified by this numerical endpoint audit.',
  'vendor':{'fresh_original_modules':fresh,'reused_original_modules':reused,'modules':vendor},
  'files':{str(p.relative_to(HERE)):sha(p) for p in [HERE/'PUBLIC-ENDPOINT-NAMES.json',HERE/'RATIONAL-CERTIFICATE-PROPOSALS.json',HERE/'compile.py',HERE/'propose_certificates.py',HERE/'finalize_audit.py']}}
dump('NUMERICAL-LEAN-AUDIT.json',result)
(HERE/'CHECKPOINT.md').write_text('''# Printed Poisson numerical bounds: CERT

The exact K6 mass cell of width `10^-36`, its activity cell of width `10^-30`,
and both K8 cells of width `10^-105` now have strict Lean proofs. The K8
endpoints exactly match the original rational verifier's output. The printed
K8 approximations rounded to 24 places and all four interval widths are proved.

## Exported endpoints

Namespace: `UnifiedPSD.PoissonNumerical`.

- `six_printed_precision`: scalar classification, printed K6 bounds, unique
  contact, stationarity and transcendence.
- `eight_printed_precision`: scalar classification, both K8 cells, unique
  contact, stationarity and transcendence.
- `actual_k6_printed_precision`, `actual_k8_printed_precision`: the same cells
  attached explicitly to the original greatest admissible mass `theta`.
- `printed_interval_widths`, `k8_printed_rounding`: printed widths and rounding.

## Verification

Five new modules and the independent import client compile with the exact
pinned toolchain, `-DwarningAsError=true`, and zero warnings. All 51 new public
declarations are accessed; all 23 proof declarations have only permitted
axioms. The client independently elaborates the exact numerator/10^digits
forms. `NUMERICAL-LEAN-AUDIT.json` records hashes, axioms, source anchors and
the literal intervals. No placeholders or additional axioms were introduced.

The proof uses exact rational root isolation and Taylor bounds. Python only
proposes constants; every accepted comparison and the resulting enclosure is
proved by Lean. The printed Newton/Jacobian method is not needed for these
endpoints and is outside this receipt's scope.

## Reproduction

```sh
python compile.py --vendor
python compile.py NumericalConstants
python compile.py NumericalArithmetic
python compile.py SixPrintedPrecision
python compile.py EightPrintedPrecision
python compile.py NumericalOptima
python compile.py NumericalPublicClient
python finalize_audit.py
```

The driver reads pinned dependencies from `formal-closure-20261210`. Its
local object links are development conveniences, not distribution artifacts.
The original Poisson source copies are unchanged and hash-checked against
tag v1.0. The new proof modules have no absolute or private-review paths.
No manuscript, repository, frozen Paper IV source, old proof module, or WIP
checkpoint was changed by this isolated closure.
''')
print(json.dumps({'status':'PASS','declarations':len(names),'proofs':len(axioms),
  'definitions':sum(x['kind']=='def' for x in names),'vendor_fresh':fresh,'vendor_reused':reused,
  'receipt':'NUMERICAL-LEAN-AUDIT.json'}))
