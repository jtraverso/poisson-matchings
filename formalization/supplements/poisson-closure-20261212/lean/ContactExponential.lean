module
import all Mathlib.Basic.Real.Basic
public import ContactIntervals

@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UnifiedPSD.PoissonNumericalAuxiliary
open UnifiedPSD.PoissonNumerical

theorem contact_exp_lower_rational :
    (208652775142987/10^14 : ℝ) ≤
      taylorLower 22 ((3256263243110/10^12)*(1581109654113/10^12)/7) := by
  norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem contact_exp_upper_rational :
    taylorUpper 22 ((3256263243111/10^12)*(1581109654177/10^12)/7) ≤
      (208652775149248/10^14 : ℝ) := by
  norm_num [taylorUpper,taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem contact_exp_bounds {m t : ℝ}
    (hm : (3256263243110/10^12 : ℝ) ≤ m ∧ m ≤ 3256263243111/10^12)
    (ht : (1581109654113/10^12 : ℝ) ≤ t ∧ t ≤ 1581109654177/10^12) :
    (208652775142987/10^14 : ℝ) ≤ Real.exp (m*t/7) ∧
      Real.exp (m*t/7) ≤ 208652775149248/10^14 := by
  have hm0 : 0 ≤ m := by linarith only [hm.1]
  have ht0 : 0 ≤ t := by linarith only [ht.1]
  have hlo := mul_le_mul hm.1 ht.1 (by norm_num : (0:ℝ) ≤ 1581109654113/10^12) hm0
  have hhi := mul_le_mul hm.2 ht.2 ht0 (by norm_num : (0:ℝ) ≤ 3256263243111/10^12)
  constructor
  · apply contact_exp_lower_rational.trans
    apply (taylorLower_le_exp (by norm_num) 22).trans
    apply Real.exp_le_exp.mpr
    linarith only [hlo]
  · apply le_trans _ contact_exp_upper_rational
    apply le_trans _ (exp_le_taylorUpper (by norm_num) (by norm_num) (by decide : 0 < 22))
    apply Real.exp_le_exp.mpr
    linarith only [hhi]

theorem contact_jacobian_entries {m t : ℝ} (hx : (m,t) ∈ contactBox) :
    |A00 m t (Real.exp (m*t/7))| ≤ 1/25 ∧
    |A01 m t (Real.exp (m*t/7))| ≤ 1/25 ∧
    |A10 m t (Real.exp (m*t/7))| ≤ 1/25 ∧
    |A11 m t (Real.exp (m*t/7))| ≤ 1/25 := by
  rcases hx with ⟨hm,ht⟩
  have he := contact_exp_bounds hm ht
  refine ⟨?_,?_,?_,?_⟩
  · apply A00_bound_rational m t _ <;> norm_num at * <;> assumption
  · apply A01_bound_rational m t _ <;> norm_num at * <;> assumption
  · apply A10_bound_rational m t _ <;> norm_num at * <;> assumption
  · apply A11_bound_rational m t _ <;> norm_num at * <;> assumption

end UnifiedPSD.PoissonNumericalAuxiliary
