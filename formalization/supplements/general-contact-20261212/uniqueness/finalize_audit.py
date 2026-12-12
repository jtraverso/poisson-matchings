"""Validate the isolated strict compilation and complete public proof client."""
from pathlib import Path
import datetime, hashlib, json, re, subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1] / 'formal-closure-20261210'
LEAN = ROOT / 'runtime/lean-4.35.0-rc3-linux/bin/lean'
MODULES = ['GeneralContactUniqueness', 'PoissonGeneralUniqueness']
CLIENT = 'UniquenessPublicClient'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def dump(name, obj):
    (HERE/name).write_text(json.dumps(obj, ensure_ascii=False, indent=2)+'\n')

names = []
proofs = []
receipts = {}
for module in MODULES + [CLIENT]:
    source = HERE/(module+'.lean')
    receipt = json.loads((HERE/(module+'.receipt.json')).read_text())
    assert receipt['status']=='PASS' and receipt['exit_code']==0, module
    assert receipt['source_sha256']==sha(source), module
    assert receipt['olean_sha256']==sha(source.with_suffix('.olean')), module
    assert receipt['log_sha256']==sha(source.with_suffix('.compile.log')), module
    receipts[module] = receipt
    if module==CLIENT: continue
    code=source.read_text()
    assert not re.search(r'\b(sorry|admit|axiom)\b', code), module
    for kind, name in re.findall(r'^(?:noncomputable )?(theorem|lemma|def)\s+([A-Za-z0-9_]+)', code, re.M):
        qname='UnifiedPSD.GeneralContactUniqueness.'+name
        names.append({'name':qname, 'kind':kind, 'module':module})
        if kind!='def': proofs.append(qname)

client=(HERE/(CLIENT+'.lean')).read_text()
checked=re.findall(r'^#check (\S+)$',client,re.M)
assert sorted(checked)==sorted(row['name'] for row in names)
log=(HERE/(CLIENT+'.compile.log')).read_text()
axioms={}
for name, payload in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
    ax=[x.strip() for x in payload.split(',') if x.strip()]
    assert set(ax)<=ALLOWED, (name,ax)
    axioms[name]=ax
for name in re.findall(r"'([^']+)' does not depend on any axioms",log):
    axioms[name]=[]
assert sorted(axioms)==sorted(proofs), {'found':len(axioms),'expected':len(proofs)}

base={}
for module in ['GeneralMassContact','GraphEvenClique','Poisson.GeneralContactAlgebra',
               'Poisson.GeneralMassProfile','Poisson.GeneralMassOptimum']:
    relative=Path(module.replace('.','/'))
    source=ROOT/'lean'/relative.with_suffix('.lean')
    obj=ROOT/'lean/.lake/build/lib/lean'/relative.with_suffix('.olean')
    row={'source':str(source.relative_to(ROOT)), 'source_sha256':sha(source),
         'olean_sha256':sha(obj)}
    receipt=ROOT/'logs'/(module.replace('.','-')+'-strict-direct-receipt.json')
    if receipt.is_file():
        row['strict_receipt']=str(receipt.relative_to(ROOT))
        row['strict_receipt_sha256']=sha(receipt)
    base[module]=row

mathlib={}
for relative in ['Mathlib/Algebra/Polynomial/RuleOfSigns',
                 'Mathlib/Data/List/SignVariations',
                 'Mathlib/Analysis/Calculus/LocalExtr/Rolle']:
    root=ROOT/'lean/.lake/packages/mathlib'
    mathlib[relative.replace('/','.')]= {
        'source_sha256':sha(root/(relative+'.lean')),
        'olean_sha256':sha(root/'.lake/build/lib/lean'/(relative+'.olean'))}

dump('PUBLIC-ENDPOINT-NAMES.json',names)
dump('BASE-DEPENDENCIES.json',{
    'schema':'poisson-general-uniqueness-base-v1',
    'repository':'jtraverso/lovasz-theta',
    'source_anchor':'6b69e4838e5e7d8d45680404d9a174fc4eefe6a1',
    'prefix':'preprints/PSD-QUADRATIC-IV/05_formalization/source/',
    'scope':'selected directly used frozen source/object anchors, not a new full dependency rebuild',
    'modules':base,'mathlib_modules':mathlib,
    'mathlib_commit':'c55e6e786f49471c72fbddbec5415808896aec1e'})
result={
    'schema':'poisson-general-contact-uniqueness-audit-v1',
    'status':'PASS',
    'time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'lean_version':subprocess.check_output([str(LEAN),'--version'],text=True).strip(),
    'lean_binary_sha256':sha(LEAN),
    'source_anchor':'6b69e4838e5e7d8d45680404d9a174fc4eefe6a1',
    'repository':'jtraverso/lovasz-theta',
    'strict_compilation':receipts,
    'public_declarations':len(names),'public_proofs':len(proofs),
    'public_definitions':len(names)-len(proofs),
    'allowed_axioms':sorted(ALLOWED),'axioms':axioms,
    'claims':{
        'general_feasible_profile_positive_contact_uniqueness':'CERT',
        'actual_theta_positive_contact_uniqueness_all_r_ge_3':'CERT',
        'actual_theta_exists_unique_positive_contact_all_r_ge_3':'CERT'},
    'full_paper_scope':'This receipt closes the focal uniqueness gap only; activity transcendence is audited independently.',
    'files':{name:sha(HERE/name) for name in ['PUBLIC-ENDPOINT-NAMES.json','BASE-DEPENDENCIES.json',
                                            'compile.py','finalize_audit.py']}}
dump('GENERAL-UNIQUENESS-AUDIT.json',result)
(HERE/'CHECKPOINT.md').write_text('''# General contact uniqueness: isolated formal closure

**Status: CERT / PASS.** All new modules and the independent import client
compile with the pinned Lean 4.35.0-rc3 and `-DwarningAsError=true`.

## Mathematical result

`UnifiedPSD.GeneralContactUniqueness.existsUniqueTheta` proves existence and
uniqueness of the positive scalar contact for the actual optimal Poisson mass
at every rank `r >= 3`. The parameter `theta` is the original greatest
admissible mass selected by `general_common_mean_optimum`.

`theta_positive_contact_unique` states uniqueness directly;
`general_mass_positive_contact_unique` works for every feasible mass in the
open top layer; `layerProfile_contact_unique` gives the deletion-parameter form.

The proof computes the coefficients of `H' - a H`, bounds their sign changes
by two using the affine coefficient-sign identity, and invokes Mathlib's
Descartes theorem. Two distinct positive contacts would be stationary points
of the globally bounded normalized profile; Rolle between zero and the first
contact supplies a third distinct positive root, a contradiction.

## Verification and public access

- Two proof modules compiled strictly without warnings or placeholders.
- All 28 public declarations are accessed by an independent importing client.
- All 25 theorem/lemma axiom reports are checked against the allowed set
  `{propext, Classical.choice, Quot.sound}`; three further declarations are definitions.
- The client also elaborates the exact all-rank `existsUniqueTheta` statement.
- `GENERAL-UNIQUENESS-AUDIT.json` records source, object, log and compiler hashes.
- `BASE-DEPENDENCIES.json` records selected frozen source/object anchors and
  the relevant Mathlib theorem modules.

## Reproduction

From this directory run, in order:

```sh
python compile.py GeneralContactUniqueness.lean
python compile.py PoissonGeneralUniqueness.lean
python compile.py UniquenessPublicClient.lean
python finalize_audit.py
```

The local driver reads the unchanged pinned runtime and compiled dependencies
from `formal-closure-20261210`; its paths are development conveniences.
The two `.lean` proof modules themselves contain no private paths or private
review dependencies and can be integrated in a properly pinned Lean project.

All work remains isolated here. No manuscript, repository, frozen source,
existing compiled dependency, publication reference or private WIP was changed.
The distinct activity-transcendence gap is handled by the parallel activity
modules and is not represented as part of this receipt.
''')
print(json.dumps({'status':'PASS','public_declarations':len(names),'public_proofs':len(proofs),
                  'public_definitions':len(names)-len(proofs),'receipt':'GENERAL-UNIQUENESS-AUDIT.json'}))
