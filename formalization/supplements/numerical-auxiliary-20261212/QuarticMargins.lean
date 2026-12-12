module
public import ContactModels

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UnifiedPSD.PoissonNumericalAuxiliary
open UnifiedPSD.PoissonNumerical

noncomputable def quarticMassLower : ℝ := 3256263243110/10^12
noncomputable def quarticMassUpper : ℝ := 3256263243111/10^12
noncomputable def quarticTimeLower : ℝ := 1581109654113/10^12
noncomputable def quarticTimeUpper : ℝ := 1581109654177/10^12
noncomputable def quarticDyadic32 (k : ℕ) : ℝ :=
  quarticTimeLower+(quarticTimeUpper-quarticTimeLower)*(k/2^32)
noncomputable def geometricTaylor20 (x : ℝ) : ℝ :=
  taylorLower 21 x+x^21/(Nat.factorial 21:ℝ)/(1-x/22)

theorem quartic_dyadic32_lower_bracket :
    0 < stationary8 quarticMassLower (quarticDyadic32 28258504) ∧
    stationary8 quarticMassLower (quarticDyadic32 28258505) < 0 ∧
    quarticTimeLower ≤ quarticDyadic32 28258504 ∧
    quarticDyadic32 28258504 < quarticDyadic32 28258505 ∧
    quarticDyadic32 28258505 ≤ quarticTimeUpper := by
  norm_num [stationary8,quarticMassLower,quarticDyadic32,quarticTimeLower,quarticTimeUpper]

theorem quartic_dyadic32_upper_bracket :
    0 < stationary8 quarticMassUpper (quarticDyadic32 4229362863) ∧
    stationary8 quarticMassUpper (quarticDyadic32 4229362864) < 0 ∧
    quarticTimeLower ≤ quarticDyadic32 4229362863 ∧
    quarticDyadic32 4229362863 < quarticDyadic32 4229362864 ∧
    quarticDyadic32 4229362864 ≤ quarticTimeUpper := by
  norm_num [stationary8,quarticMassUpper,quarticDyadic32,quarticTimeLower,quarticTimeUpper]

theorem quartic_dyadic32_width (k : ℕ) :
    quarticDyadic32 (k+1)-quarticDyadic32 k =
      (quarticTimeUpper-quarticTimeLower)/2^32 := by
  unfold quarticDyadic32
  push_cast
  ring

theorem quartic_printed_lower_margin :
    (1/10^13:ℝ) <
      taylorLower 21 (quarticMassLower*quarticDyadic32 28258504/7)-
        profile8 quarticMassLower (quarticDyadic32 28258505) := by
  norm_num [taylorLower,profile8,quarticMassLower,quarticDyadic32,
    quarticTimeLower,quarticTimeUpper,Finset.sum_range_succ,Nat.factorial]

theorem quartic_printed_upper_margin :
    (4/10^14:ℝ) <
      profile8 quarticMassUpper (quarticDyadic32 4229362863)-
        geometricTaylor20 (quarticMassUpper*quarticDyadic32 4229362864/7) := by
  norm_num [geometricTaylor20,taylorLower,profile8,quarticMassUpper,quarticDyadic32,
    quarticTimeLower,quarticTimeUpper,Finset.sum_range_succ,Nat.factorial]

end UnifiedPSD.PoissonNumericalAuxiliary
