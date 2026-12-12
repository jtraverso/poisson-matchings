module
import all Mathlib.Basic.Real.Basic
public import ContactIntervals
public import ContactDerivatives

@[expose] public section

set_option maxHeartbeats 0

open Set Filter
open scoped Topology

namespace UnifiedPSD.PoissonNumericalAuxiliary

noncomputable def discriminant (t : ℝ) : ℝ := C1 t^2-4*(C2 t*C0 t)
noncomputable def massBranch (t : ℝ) : ℝ := 2*C0 t/(C1 t+Real.sqrt (discriminant t))
noncomputable def contactBranch (t : ℝ) : ℝ := H (massBranch t) t*Real.exp (-t*massBranch t/7)

theorem newton_rectangle_partials {m t : ℝ}
    (hm : (3256/1000:ℝ) ≤ m ∧ m ≤ 3257/1000)
    (ht : (1581/1000:ℝ) ≤ t ∧ t ≤ 1582/1000) :
    Pm m t < -90 ∧ (9/10:ℝ) < Pt m t := by
  constructor
  · apply newton_Pm_lt m t <;> norm_num at * <;> assumption
  · apply newton_Pt_gt m t <;> norm_num at * <;> assumption

theorem newton_C2_positive {t : ℝ} (ht : (1581/1000:ℝ) ≤ t) : 0 < C2 t := by
  have ht0 : 0 < t := by linarith only [ht]
  unfold C2
  positivity

theorem newton_corner_signs :
    0 < P (3256/1000) (1581/1000) ∧ P (3257/1000) (1582/1000) < 0 := by
  norm_num [P,C2,C1,C0]

theorem newton_activity_strictMono {m : ℝ} (hm : (3256/1000:ℝ) ≤ m ∧ m ≤ 3257/1000) :
    StrictMonoOn (P m) (Icc (1581/1000:ℝ) (1582/1000)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun t _ => (hasDerivAt_P_activity m t).continuousAt.continuousWithinAt
  · intro t ht
    rw [(hasDerivAt_P_activity m t).deriv]
    have ht' : t ∈ Icc (1581/1000:ℝ) (1582/1000) := interior_subset ht
    have h := (newton_rectangle_partials hm ht').2
    linarith only [h]

theorem newton_root_exists {t : ℝ} (ht : (1581/1000:ℝ) ≤ t ∧ t ≤ 1582/1000) :
    ∃ m : ℝ, (3256/1000:ℝ) < m ∧ m < 3257/1000 ∧ P m t = 0 := by
  have hlt : (1581/1000:ℝ) ≤ 1582/1000 := by norm_num
  have hL := (newton_activity_strictMono (m := 3256/1000) (by norm_num)).monotoneOn
    (left_mem_Icc.mpr hlt) ht ht.1
  have hU := (newton_activity_strictMono (m := 3257/1000) (by norm_num)).monotoneOn
    ht (right_mem_Icc.mpr hlt) ht.2
  have hLpos : 0 < P (3256/1000) t := lt_of_lt_of_le newton_corner_signs.1 hL
  have hUneg : P (3257/1000) t < 0 := lt_of_le_of_lt hU newton_corner_signs.2
  have hc : ContinuousOn (fun m => P m t) (Icc (3256/1000:ℝ) (3257/1000)) :=
    fun m _ => (hasDerivAt_P_mass m t).continuousAt.continuousWithinAt
  obtain ⟨m,hm,hzero⟩ := intermediate_value_Icc' (by norm_num : (3256/1000:ℝ) ≤ 3257/1000) hc
    (show (0:ℝ) ∈ Icc (P (3257/1000) t) (P (3256/1000) t) from ⟨hUneg.le,hLpos.le⟩)
  have hl : (3256/1000:ℝ) < m := by
    by_contra! h
    have he : m = 3256/1000 := le_antisymm h hm.1
    rw [he] at hzero
    linarith only [hzero,hLpos]
  have hu : m < (3257/1000:ℝ) := by
    by_contra! h
    have he : m = 3257/1000 := le_antisymm hm.2 h
    rw [he] at hzero
    linarith only [hzero,hUneg]
  exact ⟨m,hl,hu,hzero⟩

theorem newton_smaller_root_formula {m t : ℝ}
    (hm : (3256/1000:ℝ) ≤ m ∧ m ≤ 3257/1000)
    (ht : (1581/1000:ℝ) ≤ t ∧ t ≤ 1582/1000) (hp : P m t = 0) :
    massBranch t = m ∧ 0 < discriminant t ∧
      0 < C1 t+Real.sqrt (discriminant t) := by
  have hPm := (newton_rectangle_partials hm ht).1
  have hs : 0 < C1 t-2*C2 t*m := by unfold Pm at hPm; linarith only [hPm]
  have hd : discriminant t = (C1 t-2*C2 t*m)^2 := by
    unfold discriminant
    unfold P at hp
    linear_combination (-4*C2 t)*hp
  have hdpos : 0 < discriminant t := by rw [hd]; exact sq_pos_of_pos hs
  have hc1 : 0 < C1 t := by
    have ht0 : 0 < t := by linarith only [ht.1]
    unfold C1
    positivity
  have hden : 0 < C1 t+Real.sqrt (discriminant t) :=
    add_pos_of_pos_of_nonneg hc1 (Real.sqrt_nonneg _)
  refine ⟨?_,hdpos,hden⟩
  unfold massBranch
  apply (div_eq_iff hden.ne').mpr
  rw [hd,Real.sqrt_sq_eq_abs,abs_of_pos hs]
  unfold P at hp
  nlinarith only [hp]

theorem newton_branch_spec {t : ℝ} (ht : (1581/1000:ℝ) ≤ t ∧ t ≤ 1582/1000) :
    (3256/1000:ℝ) < massBranch t ∧ massBranch t < 3257/1000 ∧
      P (massBranch t) t = 0 ∧ 0 < discriminant t ∧
      0 < C1 t+Real.sqrt (discriminant t) := by
  obtain ⟨m,hml,hmu,hp⟩ := newton_root_exists ht
  obtain ⟨hb,hd,hden⟩ := newton_smaller_root_formula ⟨hml.le,hmu.le⟩ ht hp
  rw [hb]
  exact ⟨hml,hmu,hp,hd,hden⟩

theorem massBranch_differentiableAt {t : ℝ}
    (ht : (1581/1000:ℝ) ≤ t ∧ t ≤ 1582/1000) : DifferentiableAt ℝ massBranch t := by
  have hb := newton_branch_spec ht
  have hc0 : DifferentiableAt ℝ C0 t := by unfold C0; fun_prop
  have hc1 : DifferentiableAt ℝ C1 t := by unfold C1; fun_prop
  have hd : DifferentiableAt ℝ discriminant t := by unfold discriminant C1 C2 C0; fun_prop
  unfold massBranch
  exact (hc0.const_mul 2).div (hc1.add (hd.sqrt hb.2.2.2.1.ne')) hb.2.2.2.2.ne'

theorem rationalized_quadratic_root {a b c s : ℝ}
    (hs : s^2=b^2-4*a*c) (hden : b+s ≠ 0) :
    a*(2*c/(b+s))^2-b*(2*c/(b+s))+c = 0 := by
  field_simp [hden]
  linear_combination c*hs

theorem massBranch_polynomial {t : ℝ} (hd : 0 ≤ discriminant t)
    (hden : C1 t+Real.sqrt (discriminant t) ≠ 0) : P (massBranch t) t = 0 := by
  have hs : (Real.sqrt (discriminant t))^2=C1 t^2-4*C2 t*C0 t := by
    rw [Real.sq_sqrt hd]
    unfold discriminant
    ring
  exact rationalized_quadratic_root hs hden

theorem massBranch_hasDerivAt {t : ℝ}
    (ht : (1581/1000:ℝ) ≤ t ∧ t ≤ 1582/1000) :
    HasDerivAt massBranch (-Pt (massBranch t) t/Pm (massBranch t) t) t := by
  have hd := (massBranch_differentiableAt ht).hasDerivAt
  have hp := (hasFDerivAt_P (massBranch t,t)).comp_hasDerivAt (f := fun z => (massBranch z,z)) t
    (hd.prodMk (hasDerivAt_id t))
  have hzero : HasDerivAt (fun z => P (massBranch z) z) 0 t := by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    have hb := newton_branch_spec ht
    have hcD : ContinuousAt discriminant t := by unfold discriminant C1 C2 C0; fun_prop
    have hcN : ContinuousAt (fun z => C1 z+Real.sqrt (discriminant z)) t := by
      unfold discriminant C1 C2 C0
      fun_prop
    filter_upwards [hcD.eventually (lt_mem_nhds hb.2.2.2.1),
      hcN.eventually (lt_mem_nhds hb.2.2.2.2)] with z hzD hzN
    exact massBranch_polynomial hzD.le hzN.ne' 
  have he := hp.unique hzero
  simp only [row_apply,mul_one] at he
  have hb := newton_branch_spec ht
  have hpm : Pm (massBranch t) t ≠ 0 :=
    (lt_trans ((newton_rectangle_partials ⟨hb.1.le,hb.2.1.le⟩ ht).1) (by norm_num)).ne
  apply hd.congr_deriv
  apply (eq_div_iff hpm).mpr
  nlinarith only [he]

theorem contactBranch_hasDerivAt {t : ℝ}
    (ht : (1581/1000:ℝ) ≤ t ∧ t ≤ 1582/1000) :
    HasDerivAt contactBranch
      (Real.exp (-t*massBranch t/7)*(-Pt (massBranch t) t/Pm (massBranch t) t)*
        (t*C2 t/105-t*H (massBranch t) t/7)) t := by
  have hd := massBranch_hasDerivAt ht
  have hH := (hasFDerivAt_H (massBranch t,t)).comp_hasDerivAt (f := fun z => (massBranch z,z)) t
    (hd.prodMk (hasDerivAt_id t))
  have hE := ((((hasDerivAt_id t).mul hd).neg).div_const 7).exp
  have hR := hH.mul hE
  have hs := stationary_derivative_identity (massBranch t) t
  rw [(newton_branch_spec ht).2.2.1] at hs
  simp only [mul_zero,zero_div] at hs
  convert hR using 1
  · funext z
    simp only [contactBranch,Pi.mul_apply,Pi.neg_apply,Function.comp_apply,id_eq]
    congr 1
    congr 1
    ring
  · simp only [row_apply,mul_one,one_mul,Pi.mul_apply,Pi.neg_apply,Function.comp_apply,id_eq]
    rw [Hm_identity]
    rw [show -(t*massBranch t)/7 = -t*massBranch t/7 by ring]
    linear_combination -Real.exp (-t*massBranch t/7)*hs

end UnifiedPSD.PoissonNumericalAuxiliary
