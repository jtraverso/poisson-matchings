"""Propose rational interval certificates. Every arithmetic claim is checked by Lean."""
from dataclasses import dataclass
from fractions import Fraction as R
from math import factorial
from pathlib import Path
HERE=Path(__file__).resolve().parent
@dataclass(frozen=True)
class E:
    op:str
    a:object
    b:object=None
    def __add__(x,y):return E('+',x,lift(y))
    __radd__=__add__
    def __neg__(x):return E('-',lift(0),x)
    def __sub__(x,y):return E('-',x,lift(y))
    def __rsub__(x,y):return E('-',lift(y),x)
    def __mul__(x,y):return E('*',x,lift(y))
    __rmul__=__mul__
    def __truediv__(x,y):return x*R(1,y)
    def __pow__(x,n):
        if n==0:return lift(1)
        if n==1:return x
        return x**(n-1)*x

def lift(x):return x if isinstance(x,E) else E('const',R(x))
def q(x):
    x=R(x)
    return f'({x.numerator} / {x.denominator} : ℝ)' if x.denominator!=1 else f'({x.numerator} : ℝ)'
def expr(e):
    if e.op=='var':return e.a
    if e.op=='const':return q(e.a)
    return f'({expr(e.a)} {e.op} {expr(e.b)})'

class Certificate:
    def __init__(self,variables):self.variables=variables;self.nodes={};self.lines=[]
    def node(self,e):
        if e in self.nodes:return self.nodes[e]
        if e.op=='var':return (e.a,'h'+e.a,*self.variables[e.a])
        if e.op=='const':return(q(e.a),f'(by norm_num : {q(e.a)} ≤ {q(e.a)} ∧ {q(e.a)} ≤ {q(e.a)})',e.a,e.a)
        x,hx,lx,ux=self.node(e.a);y,hy,ly,uy=self.node(e.b)
        if e.op=='+':l,u=lx+ly,ux+uy
        elif e.op=='-':l,u=lx-uy,ux-ly
        else:
            ps=[a*b for a in [lx,ux] for b in [ly,uy]];l,u=min(ps),max(ps)
        n=len(self.nodes);v=f'v{n}';h=f'h{n}'
        self.lines.append(f'  let {v} : ℝ := {x} {e.op} {y}')
        self.lines.append(f'  have {h} : {q(l)} ≤ {v} ∧ {v} ≤ {q(u)} := by')
        self.lines.append(f'    dsimp only [{v}]')
        if e.op=='*':
            self.lines.append(f'    exact interval_mul {hx} {hy}')
            self.lines.extend('      (by norm_num)' for _ in range(4))
        else:
            uses=[]
            for nm in [hx,hy]:
                if not nm.startswith('(by norm_num'):uses.extend([nm+'.1',nm+'.2'])
            self.lines.append('    constructor <;> '+('linarith only ['+','.join(uses)+']' if uses else 'norm_num'))
        val=v,h,l,u;self.nodes[e]=val;return val
    def theorem(self,name,e,defs,conclusion):
        v,h,l,u=self.node(e)
        vartext=' '.join(self.variables)
        pre=[f'theorem {name} ({vartext} : ℝ)']
        for var,(lo,hi) in self.variables.items():
            if name=='A00_bound_rational' and var=='m':continue
            pre.append(f'    (h{var} : {q(lo)} ≤ {var} ∧ {var} ≤ {q(hi)})')
        pre.append(f'    : {conclusion} := by')
        post=[f'  change {q(l)} ≤ {expr(e)} ∧ {expr(e)} ≤ {q(u)} at {h}',
              f'  have hid : {expr(e)} = {defs[0]} := by',
              '    unfold '+' '.join(defs[1:]),'    ring',f'  rw [hid] at {h}']
        if conclusion.startswith('|'):post.append(f'  exact interval_abs_le {h} (by norm_num) (by norm_num)')
        else:post.append(f'  linarith only [{h}.1,{h}.2]')
        return '\n'.join(pre+self.lines+post)+'\n'

m,t,e=[E('var',v) for v in ('m','t','e')]
c2=((t+3)*t+9)*t+15;c1=3*(((t+12)*t+27)*t+42);c0=84*((t+2)*t+3)
pm=2*c2*m-c1;pt=(3*t*t+6*t+9)*m*m-3*(3*t*t+24*t+27)*m+168*(t+1)
hm=t/7+3*t*t/35+3*t*t*t/105+t*t*t*t/105
ht=m/7+2*(3*m-6)*t/35+3*(3*m-8)*t*t/105+4*(m-3)*t*t*t/105
M=(R('3.256263243110'),R('3.256263243111'));T=(R('1.581109654113'),R('1.581109654177'))
Ebound=(R('2.08652775142987'),R('2.08652775149248'))
head='module\npublic import ContactModels\n\n@[expose] public section\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\nnamespace UnifiedPSD.PoissonNumericalAuxiliary\n\n'
text=head
text+=Certificate({'m':(R('3.256'),R('3.257')),'t':(R('1.581'),R('1.582'))}).theorem('newton_Pm_lt',pm,['Pm m t','Pm','C2','C1'],'Pm m t < -90')+'\n'
text+=Certificate({'m':(R('3.256'),R('3.257')),'t':(R('1.581'),R('1.582'))}).theorem('newton_Pt_gt',pt,['Pt m t','Pt','C2t','C1t','C0t'],'(9/10 : ℝ) < Pt m t')+'\n'
for name,ast in [('A00',1-7*(hm-t*e/7)),('A01',-7*(ht-m*e/7)),('A10',-443*(hm-t*e/7)-506*pm/735),('A11',1-443*(ht-m*e/7)-506*pt/735)]:
    defs=[f'{name} m t e',name]
    if name in ['A00','A10']:defs+=['Hm']
    else:defs+=['Ht']
    if name=='A10':defs+=['Pm','C2','C1']
    if name=='A11':defs+=['Pt','C2t','C1t','C0t']
    text+=Certificate({'m':M,'t':T,'e':Ebound}).theorem(name+'_bound_rational',ast,defs,f'|{name} m t e| ≤ (1/25 : ℝ)')+'\n'
text+='end UnifiedPSD.PoissonNumericalAuxiliary\n'
(HERE/'ContactIntervals.lean').write_text(text)
print('ContactIntervals',len(text),'bytes')

from decimal import Decimal,localcontext
args=set([R(25,42),R(25,28),R(25,21)])
points=[R('3.46024006152665915'),R('3.46024006152665925'),R('3.460241')]
for point in points:
    args.update(R(25,12)*(point-a) for a in [R(24,7),R(22,7),R(3)])
args=sorted(args);ids={x:i for i,x in enumerate(args)}
text='module\npublic import CapEnvelopeModels\n\n@[expose] public section\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\nnamespace UnifiedPSD.PoissonNumericalAuxiliary\nopen UnifiedPSD.PoissonNumerical\n\n'
for i,x in enumerate(args):
    with localcontext() as c:
        c.prec=90
        v=(Decimal(x.numerator)/Decimal(x.denominator)).exp()
        k=int(v*10**24)
    lo=R(k,10**24);hi=R(k+1,10**24)
    text+=f'''theorem cap_exp_{i} :
    {q(lo)} ≤ Real.exp {q(x)} ∧ Real.exp {q(x)} ≤ {q(hi)} := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

'''
for label,point,stmt in zip(['lower','upper','margin'],points,
    ['capGap capRootLower < 0','0 < capGap capRootUpper','(4/10^7 : ℝ) < capGap (3460241/10^6)']):
    use=[R(25,12)*(point-a) for a in [R(24,7),R(22,7),R(3)]]+[R(25,42),R(25,28),R(25,21)]
    text+=f'theorem cap_{label}_certificate : {stmt} := by\n'
    for x in use:text+=f'  have h{ids[x]} := cap_exp_{ids[x]}\n'
    text+='  norm_num [capGap,capAffine,capEnvelope,capRootLower,capRootUpper] at ⊢\n'
    text+='  linarith only ['+','.join(f'h{ids[x]}.{1 if label=="lower" else 2}' for x in use)+']\n\n'
text+='theorem cap_exponential_coarse_bound : Real.exp (25/21 : ℝ) ≤ 10/3 := by\n'
text+=f'  linarith only [cap_exp_{ids[R(25,21)]}.2]\n\n'
text+='end UnifiedPSD.PoissonNumericalAuxiliary\n'
(HERE/'CapEnvelopeCertificates.lean').write_text(text)
print('CapEnvelopeCertificates',len(text),'bytes')
