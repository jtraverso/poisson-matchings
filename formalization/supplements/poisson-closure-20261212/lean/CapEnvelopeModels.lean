module
public import IntervalCertificates

@[expose] public section

namespace UnifiedPSD.PoissonNumericalAuxiliary
open UnifiedPSD.PoissonNumerical

noncomputable def capEnvelope (m : ℝ) : ℝ :=
  (Real.exp ((25/12)*(m-24/7)) + 6*Real.exp (25/42) +
   6*Real.exp ((25/12)*(m-22/7)) + 24*Real.exp (25/28) +
   8*Real.exp ((25/12)*(m-3)) + 60*Real.exp (25/21))/105
noncomputable def capAffine (m : ℝ) : ℝ := (1505981-482225*(4-m))/435456
noncomputable def capGap (m : ℝ) : ℝ := capAffine m-capEnvelope m
noncomputable def capEnvelopeOriginal (m : ℝ) : ℝ :=
  let a := Real.exp (-(25/12)/7)
  let b := Real.exp (-(25/12)*(25/7-m))
  Real.exp ((25/12)*(4/7))*(a^3*b+6*a^2+6*a*b+24*a+8*b+60)/105

noncomputable def capRootLower : ℝ := 346024006152665915/10^17
noncomputable def capRootUpper : ℝ := 346024006152665925/10^17
noncomputable def capRootRounded : ℝ := 34602400615266592/10^16

theorem exp_square_enclosure {x l u : ℝ} {n : ℕ}
    (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (hn : 0 < n)
    (hl : l ≤ (taylorLower n (x/2))^2)
    (hu : (taylorUpper n (x/2))^2 ≤ u) : l ≤ Real.exp x ∧ Real.exp x ≤ u := by
  have hx : 0 ≤ x/2 := by positivity
  have hl0 : 0 ≤ taylorLower n (x/2) := by unfold taylorLower; positivity
  have hL := mul_self_le_mul_self hl0 (taylorLower_le_exp hx n)
  have hU := mul_self_le_mul_self (Real.exp_pos (x/2)).le
    (exp_le_taylorUpper hx (by linarith) hn)
  rw [exp_double]
  constructor <;> nlinarith only [hl,hu,hL,hU]

theorem capEnvelope_identity (m : ℝ) : capEnvelopeOriginal m = capEnvelope m := by
  have h1 : Real.exp ((25/12)*(4/7)) *
      ((Real.exp (-(25/12)/7))^3*Real.exp (-(25/12)*(25/7-m))) =
      Real.exp ((25/12)*(m-24/7)) := by
    rw [←Real.exp_nat_mul, ←Real.exp_add, ←Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp ((25/12)*(4/7)) * (Real.exp (-(25/12)/7))^2 =
      Real.exp (25/42) := by
    rw [←Real.exp_nat_mul, ←Real.exp_add]
    congr 1
    norm_num
  have h3 : Real.exp ((25/12)*(4/7)) *
      (Real.exp (-(25/12)/7)*Real.exp (-(25/12)*(25/7-m))) =
      Real.exp ((25/12)*(m-22/7)) := by
    rw [←Real.exp_add, ←Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp ((25/12)*(4/7)) * Real.exp (-(25/12)/7) = Real.exp (25/28) := by
    rw [←Real.exp_add]
    congr 1
    norm_num
  have h5 : Real.exp ((25/12)*(4/7)) * Real.exp (-(25/12)*(25/7-m)) =
      Real.exp ((25/12)*(m-3)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  have h6 : Real.exp ((25/12)*(4/7)) = Real.exp (25/21) := by congr 1; norm_num
  unfold capEnvelopeOriginal capEnvelope
  linear_combination (1/105:ℝ)*h1+(2/35:ℝ)*h2+(2/35:ℝ)*h3+
    (8/35:ℝ)*h4+(8/105:ℝ)*h5+(4/7:ℝ)*h6

end UnifiedPSD.PoissonNumericalAuxiliary
