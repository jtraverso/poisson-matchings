"""Propose exact rational certificates; Lean independently checks acceptance."""
from pathlib import Path
from fractions import Fraction as F
from math import factorial
import importlib.util, json, sys
sys.set_int_max_str_digits(0)
HERE=Path(__file__).resolve().parent
script=HERE.parent/'scope-review/inputs/scripts/common-mean-verify.py'
spec=importlib.util.spec_from_file_location('original_k8_verifier',script)
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)

def stationary(r,m,t):
    if r==3:
        k,a,b=m/5,(2*m-3)/15,(m-2)/15
        return (2*a-k*k)+(3*b-k*a)*t-k*b*t*t
    k,a,b,c=m/7,(3*m-6)/35,(3*m-8)/105,(m-3)/105
    return (2*a-k*k)+(3*b-k*a)*t+(4*c-k*b)*t*t-k*c*t*t*t
def profile(r,m,t):
    if r==3:return 1+m*t/5+(2*m-3)*t*t/15+(m-2)*t**3/15
    return 1+m*t/7+(3*m-6)*t*t/35+(3*m-8)*t**3/105+(m-3)*t**4/105
def cell(x,places):
    scale=10**places;i=x*scale//1
    return F(i,scale),F(i+1,scale)
def larger_root(r,m,places):
    lo,hi=(F(1,2),F(3,5)) if r==3 else (F('1.581109654113'),F('1.581109654177'))
    assert stationary(r,m,lo)>0>stationary(r,m,hi)
    for _ in range(5*places):
        mid=(lo+hi)/2
        if stationary(r,m,mid)>0:lo=mid
        else:hi=mid
    a,b=cell((lo+hi)/2,places)
    assert stationary(r,m,a)>0>stationary(r,m,b)
    return a,b
def lower_exp(y,n):return sum((y**j/F(factorial(j)) for j in range(n)),F(0))
def upper_exp(y,n):return lower_exp(y,n)+y**n*(n+1)/F(factorial(n)*n)
def frac(x):return {'numerator':str(x.numerator),'denominator':str(x.denominator)}
def lean(x):return f'({x.numerator} / {x.denominator} : ℝ)'

m8,t8=mod.trial_center(160)
m8lo,m8hi=cell(m8,112)
m8outlo,m8outhi=cell(m8,105)
t8lo,t8hi=cell(t8,105)
specs={3:{'mass_lo':F('2.264506882751159879826397660778600671'),
          'mass_hi':F('2.264506882751159879826397660778600672'),
          'mass_printed_lo':F('2.264506882751159879826397660778600671'),
          'mass_printed_hi':F('2.264506882751159879826397660778600672'),
          'time_lo':F('0.567078289836022917756530768538'),
          'time_hi':F('0.567078289836022917756530768539'),
          'root_places':60,'exp_places':48,'taylor_terms':42},
       4:{'mass_lo':m8lo,'mass_hi':m8hi,'mass_printed_lo':m8outlo,'mass_printed_hi':m8outhi,
          'time_lo':t8lo,'time_hi':t8hi,'root_places':130,'exp_places':120,'taylor_terms':80}}
result={}
lines=['module','public import Mathlib.Basic.Real.Basic','','@[expose] public section','','namespace UnifiedPSD.PoissonNumerical','']
for r,row in specs.items():
    a,b=larger_root(r,row['mass_lo'],row['root_places'])
    ahi,bhi=larger_root(r,row['mass_hi'],row['root_places'])
    row.update(root_lo=a,root_hi=b,obstruction_time=(ahi+bhi)/2)
    elo,_=cell(row['mass_lo']*a/(2*r-1),row['exp_places'])
    _,ehi=cell(row['mass_hi']*row['obstruction_time']/(2*r-1),row['exp_places'])
    row.update(exp_lo=elo,exp_hi=ehi)
    lower_margin=lower_exp(elo,row['taylor_terms'])-profile(r,row['mass_lo'],b)
    upper_margin=profile(r,row['mass_hi'],row['obstruction_time'])-upper_exp(ehi,row['taylor_terms'])
    assert lower_margin>0 and upper_margin>0
    if r==3:assert min(lower_margin,upper_margin)>F(1,10**40)
    for t,sgn in [(row['time_lo'],1),(row['time_hi'],-1)]:
        f0=stationary(r,row['mass_lo'],t);f2=stationary(r,row['mass_hi'],t)
        f1=4*stationary(r,(row['mass_lo']+row['mass_hi'])/2,t)-f0-f2
        assert min(sgn*f0,sgn*f1,sgn*f2)>0
    lines += [f'noncomputable def {name}{r} : ℝ := {lean(value)}' for name,value in row.items() if isinstance(value,F)]
    result[str(r)]={key:(frac(value) if isinstance(value,F) else value) for key,value in row.items()}
    result[str(r)]['proposal_checks']={'positive_peak_lower_margin':frac(lower_margin),
      'positive_obstruction_margin':frac(upper_margin),'time_endpoint_bernstein_signs':'PASS-RATIONAL; Lean acceptance is recorded separately in NUMERICAL-LEAN-AUDIT.json'}
    print('rank',r,'terms',row['taylor_terms'],'mass width',row['mass_hi']-row['mass_lo'],
          'output width',row['mass_printed_hi']-row['mass_printed_lo'],'time width',row['time_hi']-row['time_lo'])
lines+=['','end UnifiedPSD.PoissonNumerical','']
(HERE/'NumericalConstants.lean').write_text('\n'.join(lines))
(HERE/'RATIONAL-CERTIFICATE-PROPOSALS.json').write_text(json.dumps(result,indent=2)+'\n')
