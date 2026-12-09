/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.Closure

@[expose] public section
open Set
namespace PoissonRoute

private noncomputable abbrev contactPoly (m t : ℝ) :=
  1+(m/7)*t+((3*m-6)/35)*t^2+((3*m-8)/105)*t^3+((m-3)/105)*t^4
private noncomputable abbrev contactCubic (m t : ℝ) :=
  let k := m/7
  let a := (3*m-6)/35
  let b := (3*m-8)/105
  let c := (m-3)/105
  (2*a-k^2)+(3*b-k*a)*t+(4*c-k*b)*t^2+(-k*c)*t^3

private noncomputable abbrev ml : ℝ := 3256263243110/10^12
private noncomputable abbrev mr : ℝ := 3256263243111/10^12
private noncomputable abbrev xa : ℝ := 81868/100000
private noncomputable abbrev xb : ℝ := 81869/100000
private noncomputable abbrev xc : ℝ := 1581109654113/10^12
private noncomputable abbrev xd : ℝ := 1581109654177/10^12

/-- Positivity of a quadratic from its three Bernstein coefficients. -/
private theorem quad_pos {m : ℝ} (hm : m ∈ Icc ml mr) (f : ℝ → ℝ)
    (h0 : 0 < f ml) (h1 : 0 ≤ 4*f ((ml+mr)/2)-f ml-f mr) (h2 : 0 < f mr)
    (hid : (mr-ml)^2*f m = f ml*(mr-m)^2 +
      (4*f ((ml+mr)/2)-f ml-f mr)*(mr-m)*(m-ml)+f mr*(m-ml)^2) : 0 < f m := by
  have ha := sub_nonneg.mpr hm.1
  have hb := sub_nonneg.mpr hm.2
  rcases hm.1.eq_or_lt with he|he
  · simpa [← he] using h0
  have hp := sub_pos.mpr he
  apply pos_of_mul_pos_right (a := (mr-ml)^2) _ (sq_nonneg _)
  rw [hid]
  positivity

private theorem cubic_roots {A B C D x y z : ℝ} (hD : D ≠ 0) (hxy : x < y) (hyz : y < z)
    (hx : A+B*x+C*x^2+D*x^3=0) (hy : A+B*y+C*y^2+D*y^3=0)
    (hz : A+B*z+C*z^2+D*z^3=0) {t : ℝ} (ht : A+B*t+C*t^2+D*t^3=0) :
    t=x ∨ t=y ∨ t=z := by
  have diff (u v : ℝ) (hu : A+B*u+C*u^2+D*u^3=0) (hv : A+B*v+C*v^2+D*v^3=0)
      (huv : u < v) : B+C*(u+v)+D*(u^2+u*v+v^2)=0 :=
    (mul_eq_zero.mp (show (u-v)*(B+C*(u+v)+D*(u^2+u*v+v^2))=0 by
      linear_combination hu-hv)).resolve_left (sub_ne_zero.mpr huv.ne)
  have h1 := diff x y hx hy hxy
  have h2 := diff y z hy hz hyz
  have h3 : C+D*(x+y+z)=0 := (mul_eq_zero.mp (show (x-z)*(C+D*(x+y+z))=0 by
    linear_combination h1-h2)).resolve_left (sub_ne_zero.mpr (hxy.trans hyz).ne)
  have fac : D*(t-x)*(t-y)*(t-z)=0 := by
    linear_combination ht-hx-(t-x)*h1-(t-x)*(t-y)*h3
  simpa [mul_eq_zero,hD,sub_eq_zero,or_assoc] using fac

private theorem critical_points {m : ℝ} (hm : m ∈ Icc ml mr) :
    ∃ y ∈ Icc xa xb, ∃ z ∈ Icc xc xd, ∀ t : ℝ, 0<t → contactCubic m t=0 → t=y ∨ t=z := by
  have sign : 0 < contactCubic m (-1) ∧ 0 < -contactCubic m 0 ∧
      0 < -contactCubic m xa ∧ 0 < contactCubic m xb ∧
      0 < contactCubic m xc ∧ 0 < -contactCubic m xd := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals
      apply quad_pos hm (f := fun u => _)
      all_goals first | norm_num [contactCubic,ml,mr,xa,xb,xc,xd] <;> done
                      | dsimp [contactCubic]; ring
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := sign
  have hcont : Continuous (contactCubic m) := by unfold contactCubic; fun_prop
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ)≤0) hcont.continuousOn
    (show 0 ∈ Icc _ _ from ⟨(neg_pos.mp h1).le,h0.le⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc (by norm_num [xa,xb] : xa≤xb) hcont.continuousOn
    (show 0 ∈ Icc _ _ from ⟨(neg_pos.mp h2).le,h3.le⟩)
  obtain ⟨z,hz,ez⟩ := intermediate_value_Icc' (by norm_num [xc,xd] : xc≤xd) hcont.continuousOn
    (show 0 ∈ Icc _ _ from ⟨(neg_pos.mp h5).le,h4.le⟩)
  refine ⟨y,hy,z,hz,?_⟩
  intro t ht eqt
  have hd : -(m/7)*((m-3)/105) ≠ 0 := by
    have : 3 < m := lt_of_lt_of_le (by norm_num [ml]) hm.1
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  have hxy := hx.2.trans_lt ((show 0<xa by norm_num [xa]).trans_le hy.1)
  have hyz := hy.2.trans_lt ((show xb<xc by norm_num [xb,xc]).trans_le hz.1)
  dsimp only [contactCubic] at ex ey ez eqt
  exact (cubic_roots hd hxy hyz ex ey ez eqt).resolve_left (ne_of_gt (lt_of_le_of_lt hx.2 ht))

private theorem small_strict {m t : ℝ} (hm : m ∈ Icc ml mr) (ht : t ∈ Icc xa xb) :
    contactPoly m t < Real.exp ((m/7)*t) := by
  have hm0 : 3 ≤ m := (by norm_num [ml] : (3:ℝ) ≤ ml).trans hm.1
  have ht0 : 0 ≤ t := (by norm_num [xa] : (0:ℝ)≤xa).trans ht.1
  have bound : contactPoly m t ≤ contactPoly mr xb := by
    dsimp [contactPoly]
    gcongr <;> first | exact hm.2 | exact ht.2
  apply bound.trans_lt
  apply lt_of_lt_of_le _ ((Real.sum_le_exp_of_nonneg (n:=12)
    (by norm_num [ml,xa] : 0 ≤ (ml/7)*xa)).trans (Real.exp_le_exp.mpr ?_))
  · norm_num [Finset.sum_range_succ,Nat.factorial,contactPoly,mr,ml,xa,xb]
  · gcongr <;> first | exact hm.1 | exact ht.1

private theorem compare_stationary {m : ℝ} (hm : 0 < m) :
    (∀ t : ℝ, 0 ≤ t → contactPoly m t ≤ Real.exp ((m/7)*t)) ↔
    (∀ t : ℝ, 0 < t → contactCubic m t=0 → contactPoly m t ≤ Real.exp ((m/7)*t)) :=
  by simpa only [contactCubic, neg_mul, ← sub_eq_add_neg] using
      quartic_exp_iff_stationary (m/7) ((3*m-6)/35) ((3*m-8)/105) ((m-3)/105) (div_pos hm (by norm_num))

private theorem contact_stationary {m t : ℝ} (ht : 0 < t)
    (good : ∀ u : ℝ, 0 ≤ u → contactPoly m u ≤ Real.exp ((m/7)*u))
    (eq : contactPoly m t = Real.exp ((m/7)*t)) : contactCubic m t=0 := by
  let f := fun u : ℝ => contactPoly m u - Real.exp ((m/7)*u)
  have hmax : IsMaxOn f (Ioi 0) t := by
    rw [isMaxOn_iff]
    intro u hu
    simpa only [f,eq,sub_self,sub_nonpos] using good u hu.le
  have hz := (hmax.isLocalMax (Ioi_mem_nhds ht)).deriv_eq_zero
  let k := m/7
  let a := (3*m-6)/35
  let b := (3*m-8)/105
  let c := (m-3)/105
  have u := hasDerivAt_id' t
  have qa := ((hasDerivAt_const t (1:ℝ)).add (u.const_mul k)).add ((u.pow 2).const_mul a)
  have qp := (qa.add ((u.pow 3).const_mul b)).add ((u.pow 4).const_mul c)
  have der : HasDerivAt f (k+2*a*t+3*b*t^2+4*c*t^3-Real.exp (k*t)*k) t := by
    convert qp.sub (u.const_mul k).exp using 1
    ring
  rw [der.deriv, show k=m/7 from rfl, ← eq] at hz
  apply (mul_eq_zero.mp (show t*contactCubic m t=0 by
    dsimp only [k,a,b,c,contactPoly] at hz
    dsimp only [contactCubic]
    linear_combination hz)).resolve_left ht.ne'

private theorem contact_box {θ : ℝ} (hl : ml ≤ θ) (hr : θ < mr)
    (classify : ∀ m ∈ Icc ml mr,
      (∀ t : ℝ, 0 ≤ t → contactPoly m t ≤ Real.exp ((m/7)*t)) ↔ m ≤ θ) :
    ∃ t ∈ Icc xc xd, contactPoly θ t = Real.exp ((θ/7)*t) ∧
      ∀ u : ℝ, 0 < u → contactPoly θ u = Real.exp ((θ/7)*u) → u=t := by
  let S : Set (ℝ × ℝ) := ((Icc ml mr) ×ˢ (Icc xc xd)) ∩
    {p | Real.exp ((p.1/7)*p.2) ≤ contactPoly p.1 p.2}
  have cS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (by fun_prop) (by unfold contactPoly; fun_prop))
  have incl : Ioc θ mr ⊆ Prod.fst '' S := by
    intro m hm
    have hm' : m ∈ Icc ml mr := ⟨hl.trans hm.1.le,hm.2⟩
    have hnot := (classify m hm').not.mpr hm.1.not_ge
    rw [compare_stationary ((by norm_num [ml] : (0:ℝ) < ml).trans_le hm'.1)] at hnot
    push Not at hnot
    obtain ⟨t,ht,hq,hbad⟩ := hnot
    obtain ⟨y,hy,z,hz,test⟩ := critical_points hm'
    rcases test t ht hq with rfl | rfl
    · exact (hbad.not_ge (small_strict hm' hy).le).elim
    · exact ⟨(m,t),⟨⟨hm',hz⟩,hbad.le⟩,rfl⟩
  have hcl := closure_minimal incl (cS.image continuous_fst).isClosed
  rw [closure_Ioc hr.ne] at hcl
  obtain ⟨⟨m,t⟩,⟨⟨_,ht⟩,hge⟩,hme⟩ := hcl (left_mem_Icc.mpr hr.le)
  change m = θ at hme
  subst m
  have good := (classify θ ⟨hl,hr.le⟩).mpr le_rfl
  have pos : 0 < t := (by norm_num [xc] : (0:ℝ) < xc).trans_le ht.1
  have eq := (good t pos.le).antisymm hge
  refine ⟨t,ht,eq,?_⟩
  obtain ⟨y,hy,z,hz,test⟩ := critical_points ⟨hl,hr.le⟩
  have large {u : ℝ} (hu : 0<u) (he : contactPoly θ u=Real.exp ((θ/7)*u)) : u=z := by
    apply (test u hu (contact_stationary hu good he)).resolve_left
    rintro rfl
    exact (small_strict ⟨hl,hr.le⟩ hy).ne he
  exact fun u hu he => (large hu he).trans (large pos eq).symm

/-- The sharp eight-vertex mass has exactly one positive contact activity.
The contact is localized in a rational interval and the first derivatives agree there. -/
theorem eight_threshold_unique_contact {θ : ℝ}
    (threshold : ∀ m : ℝ, 3 ≤ m → m ≤ 4 →
      ((∀ t : ℝ, 0 ≤ t →
        1+m*t/7+(3*m-6)*t^2/35+(3*m-8)*t^3/105+(m-3)*t^4/105 ≤ Real.exp (m*t/7)) ↔ m ≤ θ)) :
    ∃ t : ℝ, (1581109654113/10^12:ℝ) ≤ t ∧ t ≤ 1581109654177/10^12 ∧
      (∀ u : ℝ, 0 < u →
        (1+θ*u/7+(3*θ-6)*u^2/35+(3*θ-8)*u^3/105+(θ-3)*u^4/105 = Real.exp (θ*u/7) ↔ u=t)) ∧
      θ/7 + 2*((3*θ-6)/35)*t + 3*((3*θ-8)/105)*t^2 + 4*((θ-3)/105)*t^3 =
        (θ/7)*Real.exp (θ*t/7) := by
  have hml : ml ≤ θ := (threshold ml (by norm_num [ml]) (by norm_num [ml])).mp eight_precision_feasible
  have hmr : θ < mr := by
    by_contra! hb
    exact (eight_precision_obstruction (μ:=mr) (by norm_num [mr]) le_rfl).not_ge
      ((threshold mr (by norm_num [mr]) (by norm_num [mr])).mpr hb _ (by norm_num))
  have classify (m : ℝ) (hm : m ∈ Icc ml mr) := threshold m
    ((by norm_num [ml] : (3:ℝ) ≤ ml).trans hm.1) (hm.2.trans (by norm_num [mr]))
  have hclass (m : ℝ) (hm : m ∈ Icc ml mr) :
      (∀ t : ℝ, 0 ≤ t → contactPoly m t ≤ Real.exp ((m/7)*t)) ↔ m ≤ θ := by
    simpa only [contactPoly,div_mul_eq_mul_div] using classify m hm
  obtain ⟨t,ht,he,un⟩ := contact_box hml hmr hclass
  have ht0 := (by norm_num [xc] : (0:ℝ) < xc).trans_le ht.1
  have deriv_eq := contact_stationary ht0 ((hclass θ ⟨hml,hmr.le⟩).mpr le_rfl) he
  refine ⟨t,ht.1,ht.2,?_,?_⟩
  · intro u hu'
    simpa only [contactPoly,div_mul_eq_mul_div] using
      (show contactPoly θ u=Real.exp ((θ/7)*u) ↔ u=t from
        ⟨un u hu',fun h => h ▸ he⟩)
  · rw [← div_mul_eq_mul_div, ← he]
    dsimp only [contactPoly,contactCubic] at *
    linear_combination t*deriv_eq

end PoissonRoute
