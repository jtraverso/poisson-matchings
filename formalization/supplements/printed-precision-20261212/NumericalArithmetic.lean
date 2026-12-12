module
public import Poisson.Analytic
public import NumericalConstants

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped BigOperators

namespace UnifiedPSD.PoissonNumerical

noncomputable def profile6 (m t : ℝ) : ℝ :=
  1 + (m/5)*t + ((2*m-3)/15)*t^2 + ((m-2)/15)*t^3

noncomputable def profile8 (m t : ℝ) : ℝ :=
  1 + (m/7)*t + ((3*m-6)/35)*t^2 + ((3*m-8)/105)*t^3 + ((m-3)/105)*t^4

noncomputable def stationary6 (m t : ℝ) : ℝ :=
  let k := m/5
  let a := (2*m-3)/15
  let b := (m-2)/15
  (2*a-k^2)+(3*b-k*a)*t-k*b*t^2

noncomputable def stationary8 (m t : ℝ) : ℝ :=
  let k := m/7
  let a := (3*m-6)/35
  let b := (3*m-8)/105
  let c := (m-3)/105
  (2*a-k^2)+(3*b-k*a)*t+(4*c-k*b)*t^2+(-k*c)*t^3

noncomputable def taylorLower (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, x^j / (j.factorial : ℝ)

noncomputable def taylorUpper (n : ℕ) (x : ℝ) : ℝ :=
  taylorLower n x + x^n * (n+1) / ((n.factorial : ℝ) * n)

theorem taylorLower_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    taylorLower n x ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx n

theorem exp_le_taylorUpper {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {n : ℕ} (hn : 0 < n) : Real.exp x ≤ taylorUpper n x :=
  Real.exp_bound' hx0 hx1 hn

theorem six_peak_lower_certificate :
    (1 / 10^40 : ℝ) < taylorLower 42 exp_lo3 - profile6 mass_lo3 root_hi3 := by
  norm_num [taylorLower, profile6, exp_lo3, mass_lo3, root_hi3,
    Finset.sum_range_succ, Nat.factorial]

theorem six_obstruction_upper_certificate :
    (1 / 10^40 : ℝ) < profile6 mass_hi3 obstruction_time3 - taylorUpper 42 exp_hi3 := by
  norm_num [taylorUpper, taylorLower, profile6, mass_hi3, obstruction_time3, exp_hi3,
    Finset.sum_range_succ, Nat.factorial]

theorem eight_peak_lower_certificate :
    profile8 mass_lo4 root_hi4 < taylorLower 80 exp_lo4 := by
  norm_num [taylorLower, profile8, exp_lo4, mass_lo4, root_hi4,
    Finset.sum_range_succ, Nat.factorial]

theorem eight_obstruction_upper_certificate :
    taylorUpper 80 exp_hi4 < profile8 mass_hi4 obstruction_time4 := by
  norm_num [taylorUpper, taylorLower, profile8, mass_hi4, obstruction_time4, exp_hi4,
    Finset.sum_range_succ, Nat.factorial]

end UnifiedPSD.PoissonNumerical
