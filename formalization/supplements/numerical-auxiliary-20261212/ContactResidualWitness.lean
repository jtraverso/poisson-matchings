module
import all Mathlib.Basic.Real.Basic
public import EightPrintedPrecision
public import NewtonBranch
public import ResidualJacobian

@[expose] public section

set_option maxHeartbeats 0

namespace UnifiedPSD.PoissonNumericalAuxiliary
open UnifiedPSD.PoissonNumerical

/-- The residual certificate applies to the already certified optimal K8 contact,
not merely to a hypothetical zero of the two equations. -/
theorem exists_optimal_contact_residual_certificate :
    ∃ m t : ℝ, (m,t) ∈ contactBox ∧ contactF (m,t) = 0 ∧ massBranch t = m ∧
      (∀ z : ℝ, 3 ≤ z → z ≤ 4 →
        ((∀ u : ℝ, 0 ≤ u → profile8 z u ≤ Real.exp ((z/7)*u)) ↔ z ≤ m)) ∧
      (∀ x₀ : ℝ × ℝ, x₀ ∈ contactBox →
        ‖(m,t)-x₀‖ ≤ (10/9 : ℝ)*‖newtonJ (contactF x₀)‖) := by
  obtain ⟨m,t,ml,mh,tl,th,_,_,cls,unique,hs⟩ := eight_printed_precision
  have hbox : (m,t) ∈ contactBox := by
    change ((3256263243110/10^12:ℝ) ≤ m ∧ m ≤ 3256263243111/10^12) ∧
      ((1581109654113/10^12:ℝ) ≤ t ∧ t ≤ 1581109654177/10^12)
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact (by norm_num [mass_printed_lo4] : (3256263243110/10^12:ℝ) ≤ mass_printed_lo4).trans ml.le
    · exact mh.le.trans (by norm_num [mass_printed_hi4])
    · exact (by norm_num [time_lo4] : (1581109654113/10^12:ℝ) ≤ time_lo4).trans tl.le
    · exact th.le.trans (by norm_num [time_hi4])
  have ht0 : 0 < t := (by norm_num [time_lo4] : (0:ℝ) < time_lo4).trans tl
  have he : H m t = Real.exp (m*t/7) := by
    simpa only [H,div_mul_eq_mul_div] using (unique t ht0).mpr rfl
  have hp : P m t = 0 := by
    rw [stationary_identity] at hs
    linarith only [hs]
  have hz : contactF (m,t) = 0 := by
    apply Prod.ext
    · exact sub_eq_zero.mpr he
    · change -P m t/735 = 0
      rw [hp]
      norm_num
  have hwm : (3256/1000:ℝ) ≤ m ∧ m ≤ 3257/1000 := by
    rcases hbox with ⟨hm,_⟩
    constructor <;> linarith only [hm.1,hm.2]
  have hwt : (1581/1000:ℝ) ≤ t ∧ t ≤ 1582/1000 := by
    rcases hbox with ⟨_,ht⟩
    constructor <;> linarith only [ht.1,ht.2]
  exact ⟨m,t,hbox,hz,(newton_smaller_root_formula hwm hwt hp).1,cls,
    fun x₀ hx₀ => contact_residual_error_bound hbox hx₀ hz⟩

end UnifiedPSD.PoissonNumericalAuxiliary
