/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.SixRay
import all Poisson.MassThreshold
import all Poisson.ContactTranscendence

@[expose] public section
open Set
namespace PoissonRoute

/-- After removing the positive factors from the derivative of the normalized
ray, the remaining polynomial has degree two. -/
noncomputable def sixStationary (m t : ℝ) : ℝ :=
  let k := m/5
  let a := (2*m-3)/15
  let b := (m-2)/15
  (2*a-k^2)+(3*b-k*a)*t-k*b*t^2

private noncomputable abbrev sixGood (m : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → sixLayerRay m t ≤ Real.exp ((m/5)*t)
private noncomputable abbrev lo : ℝ := 226450688275115987982639766077860/10^32
private noncomputable abbrev hi : ℝ := 226450688275115987982639766077861/10^32
private noncomputable abbrev x₁ : ℝ := 276260/10^6
private noncomputable abbrev x₂ : ℝ := 276261/10^6
private noncomputable abbrev x₃ : ℝ := 56707828983602291775653076853799/10^32
private noncomputable abbrev x₄ : ℝ := 56707828983602291775653076853862/10^32
private noncomputable abbrev l₃ : ℝ := 567078289836022917756530768537999002441485/10^42
private noncomputable abbrev l₄ : ℝ := 567078289836022917756530768537999002441486/10^42

private theorem six_reduce {m : ℝ} (hm : 0 < m) :
    sixGood m ↔ ∀ t : ℝ, 0<t → sixStationary m t=0 →
      sixLayerRay m t ≤ Real.exp ((m/5)*t) := by
  simpa [sixGood,sixStationary,sixLayerRay,sub_eq_add_neg] using
    quartic_exp_iff_stationary (m/5) ((2*m-3)/15) ((m-2)/15) 0 (by positivity)

private theorem six_locate {m l r : ℝ} (hm : 2 < m)
    (hl : x₂ < l) (hr : l ≤ r)
    (sg : sixStationary m x₁ < 0 ∧ 0 < sixStationary m x₂ ∧
      0 < sixStationary m l ∧ sixStationary m r < 0) :
    ∃ y ∈ Icc x₁ x₂, ∃ z ∈ Icc l r,
      ∀ t : ℝ, sixStationary m t=0 → t=y ∨ t=z := by
  have hc : Continuous (sixStationary m) := by unfold sixStationary; fun_prop
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc (by norm_num [x₁,x₂] : x₁≤x₂) hc.continuousOn
    (show 0 ∈ Icc _ _ from ⟨sg.1.le,sg.2.1.le⟩)
  obtain ⟨z,hz,ez⟩ := intermediate_value_Icc' hr hc.continuousOn
    (show 0 ∈ Icc _ _ from ⟨sg.2.2.2.le,sg.2.2.1.le⟩)
  refine ⟨y,hy,z,hz,?_⟩
  intro t et
  have ne := sub_ne_zero.mpr ((hy.2.trans_lt (hl.trans_le hz.1)).ne)
  let B := 3*((m-2)/15)-(m/5)*((2*m-3)/15)
  let C := -(m/5)*((m-2)/15)
  have hC : C ≠ 0 := by dsimp [C]; exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  have fac : (y-z)*(B+C*(y+z))=0 := by
    unfold sixStationary at ey ez; dsimp [B,C]; linear_combination ey-ez
  have cb := (mul_eq_zero.mp fac).resolve_left ne
  have ht : C*(t-y)*(t-z)=0 := by
    unfold sixStationary at et ey; dsimp [B,C] at cb ⊢
    linear_combination et-ey-(t-y)*cb
  simpa [mul_eq_zero,hC,sub_eq_zero] using ht

private theorem six_bernstein {m : ℝ} (hm : m ∈ Icc lo hi) (f : ℝ → ℝ)
    (h0 : 0 < f lo) (h1 : 0 ≤ 4*f ((lo+hi)/2)-f lo-f hi) (h2 : 0 < f hi)
    (hid : (hi-lo)^2*f m = f lo*(hi-m)^2 +
      (4*f ((lo+hi)/2)-f lo-f hi)*(hi-m)*(m-lo)+f hi*(m-lo)^2) : 0 < f m := by
  rcases hm.1.eq_or_lt with he|he
  · simpa [←he] using h0
  have hp := sub_pos.mpr he
  have hq := sub_nonneg.mpr hm.2
  apply pos_of_mul_pos_right (a := (hi-lo)^2) _ (sq_nonneg _)
  rw [hid]
  positivity

private theorem six_roots {m : ℝ} (hm : m ∈ Icc lo hi) :
    ∃ y ∈ Icc x₁ x₂, ∃ z ∈ Icc x₃ x₄, ∀ t : ℝ, sixStationary m t=0 → t=y ∨ t=z := by
  apply six_locate ((by norm_num [lo] : (2:ℝ)<lo).trans_le hm.1)
    (by norm_num [x₂,x₃]) (by norm_num [x₃,x₄])
  refine ⟨neg_pos.mp ?_,?_,?_,neg_pos.mp ?_⟩
  all_goals
    apply six_bernstein hm (f := fun u => _)
    all_goals first | norm_num [sixStationary,lo,hi,x₁,x₂,x₃,x₄] <;> done
                    | dsimp [sixStationary]; ring

private theorem six_mono {m n u v : ℝ} (hm : 2 ≤ m) (hn : m ≤ n) (hu : 0 ≤ u) (hv : u ≤ v) :
    sixLayerRay m u ≤ sixLayerRay n v := by
  have : 0 ≤ 2*m-3 := by linarith
  have : 0 ≤ m-2 := by linarith
  have : 0 ≤ m := by linarith
  unfold sixLayerRay
  gcongr <;> linarith

private theorem six_small {m t : ℝ} (hm : m ∈ Icc lo hi) (ht : t ∈ Icc x₁ x₂) :
    sixLayerRay m t < Real.exp ((m/5)*t) := by
  have hm2 := (by norm_num [lo] : (2:ℝ)≤lo).trans hm.1
  have ht0 := (by norm_num [x₁] : (0:ℝ)≤x₁).trans ht.1
  apply (six_mono hm2 hm.2 ht0 ht.2).trans_lt
  apply lt_of_lt_of_le _ ((Real.sum_le_exp_of_nonneg (n:=12)
    (by norm_num [lo,x₁] : 0 ≤ (lo/5)*x₁)).trans (Real.exp_le_exp.mpr ?_))
  · norm_num [Finset.sum_range_succ,Nat.factorial,sixLayerRay,lo,hi,x₁,x₂]
  · gcongr <;> first | exact hm.1 | exact ht.1

private theorem six_lo_good : sixGood lo := by
  apply (six_reduce (by norm_num [lo] : (0:ℝ)<lo)).mpr
  intro t ht hq
  obtain ⟨y,hy,z,hz,roots⟩ := six_locate (m:=lo) (l:=l₃) (r:=l₄) (by norm_num [lo])
    (by norm_num [x₂,l₃]) (by norm_num [l₃,l₄]) (by norm_num [sixStationary,lo,x₁,x₂,l₃,l₄])
  rcases roots t hq with rfl | rfl
  · exact (six_small ⟨le_rfl,by norm_num [lo,hi]⟩ hy).le
  · apply (six_mono (by norm_num [lo] : (2:ℝ)≤lo) le_rfl ht.le hz.2).trans
    apply le_trans _ ((Real.sum_le_exp_of_nonneg (n:=28)
      (by norm_num [lo,l₃] : 0 ≤ (lo/5)*l₃)).trans (Real.exp_le_exp.mpr ?_))
    · norm_num [Finset.sum_range_succ,Nat.factorial,sixLayerRay,lo,l₃,l₄]
    · exact mul_le_mul_of_nonneg_left hz.1 (by norm_num [lo])

private theorem six_hi_bad : ¬ sixGood hi := by
  intro h
  let t : ℝ := 5670782898360229177565307/10^25
  have he := Real.exp_bound' (x:=(hi/5)*t) (n:=28) (by norm_num [hi,t]) (by norm_num [hi,t]) (by decide)
  have hf := h t (by norm_num [t])
  norm_num [sixLayerRay,Finset.sum_range_succ,Nat.factorial,hi,t] at he hf
  linarith only [he,hf]

private theorem six_downward {m n : ℝ} (hm : 2 ≤ m) (hmn : m ≤ n) (hn : n ≤ 3)
    (h : sixGood n) : sixGood m := by
  have hnu : 0 < n := by linarith
  let q := m/n
  have hq : 0 ≤ q := div_nonneg (by linarith) hnu.le
  have hq' : q ≤ 1 := (div_le_one hnu).mpr hmn
  have eq : q*n=m := div_mul_cancel₀ _ hnu.ne'
  intro u hu
  have h₂ := mul_le_mul_of_nonneg_right
    (thin_coefficient 2 (a:=2*n-3) (ν:=n) (by linarith) (by linarith) hq hq') (sq_nonneg u)
  have h₃ := mul_le_mul_of_nonneg_right
    (thin_coefficient 3 (a:=3*n-6) (ν:=n) (by linarith) (by linarith) hq hq') (pow_nonneg hu 3)
  have H : sixLayerRay (q*n) u ≤ sixLayerRay n (q*u) := by
    unfold sixLayerRay
    linear_combination (1/15:ℝ)*h₂ + (1/45:ℝ)*h₃
  rw [eq] at H
  exact H.trans ((h _ (mul_nonneg hq hu)).trans_eq (by congr 1; rw [←eq]; ring))

private theorem six_threshold :
    ∃ θ ∈ Ico lo hi, ∀ m ∈ Icc (2:ℝ) 3, sixGood m ↔ m ≤ θ := by
  let S : Set ℝ := Icc (2:ℝ) 3 ∩ ⋂ (u : ℝ) (_ : 0 ≤ u), {m : ℝ | sixLayerRay m u ≤ Real.exp ((m/5)*u)}
  have mem (m : ℝ) : m ∈ S ↔ m ∈ Icc (2:ℝ) 3 ∧ sixGood m := by simp [S,sixGood]
  have closed : IsClosed S := isClosed_Icc.inter (isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_le (by unfold sixLayerRay; fun_prop) (by fun_prop))
  have hl : lo ∈ S := (mem _).mpr ⟨⟨by norm_num [lo],by norm_num [lo]⟩,six_lo_good⟩
  have bounded : BddAbove S := ⟨3,fun m h => ((mem m).mp h).1.2⟩
  have hθ := (mem _).mp (closed.csSup_mem ⟨_,hl⟩ bounded)
  have cls (m : ℝ) (hm : m ∈ Icc (2:ℝ) 3) : sixGood m ↔ m ≤ sSup S :=
    ⟨fun hg => le_csSup bounded ((mem _).mpr ⟨hm,hg⟩),fun le => six_downward hm.1 le hθ.1.2 hθ.2⟩
  refine ⟨sSup S,⟨le_csSup bounded hl,?_⟩,cls⟩
  exact lt_of_not_ge (fun h => six_hi_bad ((cls hi ⟨by norm_num [hi],by norm_num [hi]⟩).mpr h))

private theorem six_contact_stationary {m t : ℝ} (ht : 0 < t)
    (good : ∀ u : ℝ, 0 ≤ u → sixLayerRay m u ≤ Real.exp ((m/5)*u))
    (eq : sixLayerRay m t = Real.exp ((m/5)*t)) : sixStationary m t=0 := by
  let f := fun u : ℝ => sixLayerRay m u - Real.exp ((m/5)*u)
  have hmax : IsMaxOn f (Ioi 0) t := by
    rw [isMaxOn_iff]
    intro u hu
    simpa only [f,eq,sub_self,sub_nonpos] using good u hu.le
  have hz := (hmax.isLocalMax (Ioi_mem_nhds ht)).deriv_eq_zero
  let k := m/5
  let a := (2*m-3)/15
  let b := (m-2)/15
  have u := hasDerivAt_id' t
  have qa := ((hasDerivAt_const t (1:ℝ)).add (u.const_mul k)).add ((u.pow 2).const_mul a)
  have qp := qa.add ((u.pow 3).const_mul b)
  have der : HasDerivAt f (k+2*a*t+3*b*t^2-Real.exp (k*t)*k) t := by
    convert qp.sub (u.const_mul k).exp using 1
    · funext v; rfl
    · ring
  rw [der.deriv, show k=m/5 from rfl, ← eq] at hz
  apply (mul_eq_zero.mp (show t*sixStationary m t=0 by
    dsimp only [k,a,b,sixLayerRay] at hz
    dsimp only [sixStationary]
    linear_combination hz)).resolve_left ht.ne'

private theorem six_box {θ : ℝ} (hl : lo ≤ θ) (hr : θ < hi)
    (classify : ∀ m ∈ Icc lo hi,
      (∀ t : ℝ, 0 ≤ t → sixLayerRay m t ≤ Real.exp ((m/5)*t)) ↔ m ≤ θ) :
    ∃ t ∈ Icc x₃ x₄, sixLayerRay θ t = Real.exp ((θ/5)*t) ∧
      ∀ u : ℝ, 0 < u → sixLayerRay θ u = Real.exp ((θ/5)*u) → u=t := by
  let S : Set (ℝ × ℝ) := ((Icc lo hi) ×ˢ (Icc x₃ x₄)) ∩
    {p | Real.exp ((p.1/5)*p.2) ≤ sixLayerRay p.1 p.2}
  have cS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (by fun_prop) (by unfold sixLayerRay; fun_prop))
  have incl : Ioc θ hi ⊆ Prod.fst '' S := by
    intro m hm
    have hm' : m ∈ Icc lo hi := ⟨hl.trans hm.1.le,hm.2⟩
    have hnot := (classify m hm').not.mpr hm.1.not_ge
    change ¬ sixGood m at hnot
    rw [six_reduce ((by norm_num [lo] : (0:ℝ) < lo).trans_le hm'.1)] at hnot
    push Not at hnot
    obtain ⟨t,ht,hq,hbad⟩ := hnot
    obtain ⟨y,hy,z,hz,test⟩ := six_roots hm'
    rcases test t hq with rfl | rfl
    · exact (hbad.not_ge (six_small hm' hy).le).elim
    · exact ⟨(m,t),⟨⟨hm',hz⟩,hbad.le⟩,rfl⟩
  have hcl := closure_minimal incl (cS.image continuous_fst).isClosed
  rw [closure_Ioc hr.ne] at hcl
  obtain ⟨⟨m,t⟩,⟨⟨_,ht⟩,hge⟩,hme⟩ := hcl (left_mem_Icc.mpr hr.le)
  change m = θ at hme
  subst m
  have good := (classify θ ⟨hl,hr.le⟩).mpr le_rfl
  have pos : 0 < t := (by norm_num [x₃] : (0:ℝ) < x₃).trans_le ht.1
  have eq := (good t pos.le).antisymm hge
  refine ⟨t,ht,eq,?_⟩
  obtain ⟨y,hy,z,hz,test⟩ := six_roots ⟨hl,hr.le⟩
  have large {u : ℝ} (hu : 0<u) (he : sixLayerRay θ u=Real.exp ((θ/5)*u)) : u=z := by
    apply (test u (six_contact_stationary hu good he)).resolve_left
    rintro rfl
    exact (six_small ⟨hl,hr.le⟩ hy).ne he
  exact fun u hu he => (large hu he).trans (large pos eq).symm

private theorem six_alg_partner {m t : ℝ} (hm : 2 < m) (ht : 0 < t)
    (hq : sixStationary m t=0) : IsAlgebraic ℚ m ↔ IsAlgebraic ℚ t := by
  let D := algebraicClosure ℚ ℝ
  have hp : (t^2+2*t+3)*m^2-(2*t^2+18*t+20)*m+30*(t+1)=0 := by
    unfold sixStationary at hq
    linear_combination -75*hq
  constructor
  · intro ha
    let z : D := ⟨m, mem_algebraicClosure_iff.mpr ha⟩
    apply algebraic_of_cubic (z^2-2*z) (2*z^2-18*z+30) (3*z^2-20*z+30) 0
    · intro hz
      have hz' := congrArg (fun a : D ↦ (a:ℝ)) hz
      change m^2-2*m=0 at hz'
      nlinarith [mul_pos (show 0 < m by linarith) (sub_pos.mpr hm)]
    · change (m^2-2*m)*t^3+(2*m^2-18*m+30)*t^2+(3*m^2-20*m+30)*t+0=0
      linear_combination t*hp
  · intro ha
    let z : D := ⟨t, mem_algebraicClosure_iff.mpr ha⟩
    apply algebraic_of_cubic (z^2+2*z+3) (-(2*z^2+18*z+20)) (30*(z+1)) 0
    · intro hz
      have hz' := congrArg (fun a : D ↦ (a:ℝ)) hz
      change t^2+2*t+3=0 at hz'
      exact (show 0 < t^2+2*t+3 by positivity).ne' hz'
    · change (t^2+2*t+3)*m^3+(-(2*t^2+18*t+20))*m^2+30*(t+1)*m+0=0
      linear_combination m*hp

/-- Both coordinates of a positive six-vertex tangency are transcendental. -/
theorem six_positive_tangency_transcendental {m t : ℝ} (hm : 2 < m) (ht : 0 < t)
    (hv : sixLayerRay m t = Real.exp ((m/5)*t))
    (hs : sixStationary m t=0) : Transcendental ℚ m ∧ Transcendental ℚ t := by
  have partner := six_alg_partner hm ht hs
  have bad (hm' : IsAlgebraic ℚ m) (ht' : IsAlgebraic ℚ t) : False := by
    let D := algebraicClosure ℚ ℝ
    let a : D := ⟨m, mem_algebraicClosure_iff.mpr hm'⟩
    let b : D := ⟨t, mem_algebraicClosure_iff.mpr ht'⟩
    have : 0 < m := by linarith
    apply real_exp_transcendental (x := (m/5)*t) (by positivity)
      (mem_algebraicClosure_iff.mp ((a/5)*b : D).property)
    rw [←hv]
    exact mem_algebraicClosure_iff.mp
      (1+(a/5)*b+((2*a-3)/15)*b^2+((a-2)/15)*b^3 : D).property
  exact ⟨fun h => bad h (partner.mp h),fun h => bad (partner.mpr h) h⟩

/-- The six-vertex scalar optimum and its sole positive contact activity, both
certified in rational intervals, with the threshold classification on the whole
two-to-three range and the stationarity equation at equality. -/
theorem six_threshold_contact_precision :
    ∃ θ t : ℝ, 226450688275115987982639766077860/10^32 < θ ∧ θ < 226450688275115987982639766077861/10^32 ∧
      56707828983602291775653076853799/10^32 < t ∧ t < 56707828983602291775653076853862/10^32 ∧
      Transcendental ℚ θ ∧ Transcendental ℚ t ∧
      (∀ m : ℝ, 2 ≤ m → m ≤ 3 →
        ((∀ u : ℝ, 0 ≤ u → sixLayerRay m u ≤ Real.exp ((m/5)*u)) ↔ m ≤ θ)) ∧
      (∀ u : ℝ, 0 < u → (sixLayerRay θ u = Real.exp ((θ/5)*u) ↔ u=t)) ∧
      sixStationary θ t=0 := by
  obtain ⟨θ,hθ,cls⟩ := six_threshold
  have cl (m : ℝ) (hm : m ∈ Icc lo hi) := cls m
    ⟨(by norm_num [lo] : (2:ℝ)≤lo).trans hm.1,hm.2.trans (by norm_num [hi] : hi≤3)⟩
  obtain ⟨t,ht,eq,unique⟩ := six_box hθ.1 hθ.2 cl
  have tp : 0<t := (by norm_num [x₃] : (0:ℝ)<x₃).trans_le ht.1
  have mp : 2<θ := (by norm_num [lo] : (2:ℝ)<lo).trans_le hθ.1
  have hs := six_contact_stationary tp ((cl θ ⟨hθ.1,hθ.2.le⟩).mpr le_rfl) eq
  obtain ⟨ma,ta⟩ := six_positive_tangency_transcendental mp tp eq hs
  have irr (q : ℚ) (x : ℝ) (h : Transcendental ℚ x) : (q:ℝ) ≠ x :=
    fun e => h (e ▸ isAlgebraic_ratCast ℚ q)
  have ml : lo ≠ θ := by
    convert irr (226450688275115987982639766077860/10^32) θ ma using 1; norm_num [lo]
  have tl : x₃ ≠ t := by
    convert irr (56707828983602291775653076853799/10^32) t ta using 1; norm_num [x₃]
  have tr : x₄ ≠ t := by
    convert irr (56707828983602291775653076853862/10^32) t ta using 1; norm_num [x₄]
  exact ⟨θ,t,lt_of_le_of_ne hθ.1 ml,hθ.2,lt_of_le_of_ne ht.1 tl,
    lt_of_le_of_ne ht.2 tr.symm,ma,ta,fun m h₂ h₃ => cls m ⟨h₂,h₃⟩,
    fun u hu => ⟨unique u hu,fun e => e ▸ eq⟩,hs⟩

/-- A shorter decimal isolation of the same certified threshold. -/
theorem six_threshold_contact :
    ∃ θ t : ℝ, 2264506882751/10^12 < θ ∧ θ < 2264506882752/10^12 ∧
      567078289826/10^12 < t ∧ t < 567078289888/10^12 ∧
      Transcendental ℚ θ ∧ Transcendental ℚ t ∧
      (∀ m : ℝ, 2 ≤ m → m ≤ 3 →
        ((∀ u : ℝ, 0 ≤ u → sixLayerRay m u ≤ Real.exp ((m/5)*u)) ↔ m ≤ θ)) ∧
      (∀ u : ℝ, 0 < u → (sixLayerRay θ u = Real.exp ((θ/5)*u) ↔ u=t)) ∧
      sixStationary θ t=0 := by
  obtain ⟨θ,t,θl,θu,tl,tu,hθ,ht,cls,eq,st⟩ := six_threshold_contact_precision
  exact ⟨θ,t,lt_trans (by norm_num) θl,lt_trans θu (by norm_num),
    lt_trans (by norm_num) tl,lt_trans tu (by norm_num),hθ,ht,cls,eq,st⟩

end PoissonRoute
