"""Check strict compilation, all public declarations and the kernel axiom closure."""
from pathlib import Path
import datetime,hashlib,json,re,subprocess
from compile import HERE,BASE,LEAN,MODULES,CLIENT
ALLOWED={'propext','Classical.choice','Quot.sound'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
receipts={};artifacts={};names=[]
for module in MODULES+[CLIENT]:
    source=HERE/(module+'.lean');obj=HERE/'.build'/(module+'.olean')
    log=HERE/'logs'/(module+'.log')
    r=json.loads((HERE/'logs'/(module+'-receipt.json')).read_text())
    assert r['status']=='PASS' and r['exit_code']==0 and r['warnings']==0,module
    assert r['source_sha256']==sha(source) and r['olean_sha256']==sha(obj),module
    assert r['log_sha256']==sha(log),module
    assert not re.search(r'(?m)^.*: warning:',log.read_text()),module
    receipts[module]=r
    artifacts[module]={str(p.relative_to(HERE)):sha(p) for p in sorted((HERE/'.build').glob(module+'.*')) if p.is_file()}
    if module==CLIENT:continue
    text=source.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',text),module
    assert not re.search(r'(?m)^private\s+(def|theorem|lemma|abbrev)\b',text),module
    assert '@[expose] public section' in text,module
    for kind,name in re.findall(r'(?m)^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(def|abbrev|theorem|lemma)\s+([A-Za-z_][A-Za-z_0-9]*)',text):
        names.append({'module':module,'kind':kind,'name':'UnifiedPSD.PoissonNumericalAuxiliary.'+name})
assert json.loads((HERE/'PUBLIC-DECLARATIONS.json').read_text())==names
client=(HERE/(CLIENT+'.lean')).read_text()
assert 'import all' not in client
for directive in ['check','print axioms']:
    assert sorted(re.findall(r'^#'+directive+r' (\S+)$',client,re.M))==sorted(x['name'] for x in names),directive
log=(HERE/'logs'/(CLIENT+'.log')).read_text();axioms={}
for name,payload in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
    ax=[x.strip() for x in payload.split(',') if x.strip()]
    assert set(ax)<=ALLOWED,(name,ax)
    axioms[name]=ax
for name in re.findall(r"'([^']+)' does not depend on any axioms",log):axioms[name]=[]
assert sorted(axioms)==sorted(x['name'] for x in names)
upstream_path=HERE.parent/'numerical/NUMERICAL-LEAN-AUDIT.json'
upstream=json.loads(upstream_path.read_text())
assert upstream['status']=='PASS'
immutable={}
for name,r in upstream['new_modules'].items():
    path=upstream_path.parent/r['source'];obj=upstream_path.parent/'.build'/(name+'.olean')
    assert sha(path)==r['source_sha256'] and sha(obj)==r['olean_sha256'],name
    immutable[name]={'source_sha256':sha(path),'olean_sha256':sha(obj)}
claims={
 'U-NEWTON':{
  'status':'CERT_LEAN','endpoints':['newton_rectangle_partials','newton_C2_positive','newton_corner_signs',
  'newton_root_exists','newton_smaller_root_formula','newton_branch_spec','massBranch_hasDerivAt','contactBranch_hasDerivAt'],
  'scope':'Closed rectangle [3.256,3.257] x [1.581,1.582]; explicit smaller root branch, Pm<-90, Pt>9/10, positive discriminant and denominator, both printed derivative identities including interval endpoints.'},
 'U-RESIDUAL':{
  'status':'CERT_LEAN','endpoints':['contact_jacobian_entries','remainderDF_identity','remainderDF_norm_bound',
    'printed_jacobian_bound','printed_jacobian_sup_bound','contact_residual_error_bound','exists_optimal_contact_residual_certificate'],
  'scope':'Actual Frechet derivative of F on the printed closed contact rectangle. Each entry <=1/25 in absolute value gives operator norm <=2/25<1/10. The real product norm is the maximum norm. The 10/9 estimate applies to every approximate point in the box and the existing optimal contact.'},
 'U-CAP-ROOT':{
  'status':'CERT_LEAN','endpoints':['capEnvelope_identity','cap_lower_certificate','cap_upper_certificate',
    'capGap_strictMono','cap_envelope_unique_root','cap_root_printed_precision'],
  'scope':'Unique envelope equality on the three-full-plus-one-residual branch [24/7,25/7], bracket (3.46024006152665915,3.46024006152665925), rounding 3.4602400615266592. This is the manuscript envelope root, not an identification of the open capped optimum.'},
 'U-CAP-RATIONAL':{
  'status':'CERT_LEAN','endpoints':['capEnvelope_identity','cap_margin_certificate','cap_rational_printed_margin'],
  'original_endpoints':['PoissonRoute.eight_perfect_residual_laplace','PoissonRoute.eight_three_caps_laplace_bound'],
  'scope':'New strict margin H(3.460241)-E(3.460241)>4/10^7. Original public theorems certify the exact 105-test expression and coefficients (1,6,6,24,8,60); the new model spells out that same expression.'},
 'U-K8-MARGINS':{
  'status':'CERT_LEAN','endpoints':['quartic_dyadic32_lower_bracket','quartic_dyadic32_upper_bracket',
    'quartic_dyadic32_width','quartic_printed_lower_margin','quartic_printed_upper_margin'],
  'scope':'Exact printed degree20 margins >10^-13 and >4*10^-14 at the original verifier dyadic brackets of level32. taylorLower21 is S20 (terms0..20), and geometricTaylor20 is the displayed geometric-remainder T20. Endpoint signs, containment and width are proved; no empirical floating-point test is used.'}}
for claim in claims.values():
    for endpoint in claim['endpoints']:
        assert 'UnifiedPSD.PoissonNumericalAuxiliary.'+endpoint in axioms,endpoint
source=HERE.parent/'scope-review/inputs/poisson-matchings-en.md'
result={'schema':'poisson-auxiliary-numerical-closure-v1','status':'PASS',
 'time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'lean_version':subprocess.check_output([str(LEAN),'--version'],text=True).strip(),
 'lean_binary_sha256':sha(LEAN),'mathlib_commit':'c55e6e786f49471c72fbddbec5415808896aec1e',
 'poisson_source_anchor':'b36f9d30eed01e28f190079b8a2dd646171d9695',
 'paper_iv_source_anchor':'6b69e4838e5e7d8d45680404d9a174fc4eefe6a1',
 'manuscript':{'path':str(source),'sha256':sha(source),
   'url':'https://github.com/jtraverso/poisson-matchings/blob/b36f9d30eed01e28f190079b8a2dd646171d9695/preprints/POISSON/01_manuscript/poisson-matchings-en.md'},
 'new_modules':receipts,'compiled_artifacts':artifacts,
 'public_declarations':len(names),'public_proofs':sum(x['kind'] in ['theorem','lemma'] for x in names),
 'public_definitions':sum(x['kind'] in ['def','abbrev'] for x in names),
 'public_client':'AuxiliaryPublicClient.lean; only public imports; #check and #print axioms for every named declaration; eight explicit endpoint examples.',
 'allowed_axioms':sorted(ALLOWED),'axioms':axioms,'claims':claims,
 'immutable_numerical_dependency':{'receipt':str(upstream_path),'sha256':sha(upstream_path),'modules':immutable},
 'method':'Exact rational interval bounds proved in Lean; rigorous Taylor bounds; Frechet calculus and convex-set mean value inequality; algebraic root selection and implicit differentiation; IVT and strict monotonicity for the envelope.',
 'proposal_generation':'propose_auxiliary_certificates.py only proposes rational data and proof text. Every accepted inequality is checked by Lean; no Python result is an axiom.',
 'scope':'Closes the printed mathematical claims listed above. Does not assert a Newton convergence rate or optimality of the capped-envelope root.',
 'files':{name:sha(HERE/name) for name in ['PUBLIC-DECLARATIONS.json','compile.py','propose_auxiliary_certificates.py','finalize_audit.py']}}
(HERE/'AUXILIARY-NUMERICAL-LEAN-AUDIT.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':'PASS','modules':len(MODULES),'declarations':len(names),'proofs':result['public_proofs'],
 'definitions':result['public_definitions'],'axiom_reports':len(axioms),'receipt_sha256':sha(HERE/'AUXILIARY-NUMERICAL-LEAN-AUDIT.json')},ensure_ascii=False))
