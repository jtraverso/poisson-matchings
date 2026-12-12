module
public import SixWideStationarySigns

open Set PoissonRoute UnifiedPSD.PoissonSixWideSigns

#check UnifiedPSD.PoissonSixWideSigns.sixPrintedStationary
#check UnifiedPSD.PoissonSixWideSigns.sixPrintedStationary_eq_original
#check UnifiedPSD.PoissonSixWideSigns.six_printed_at_zero_negative
#check UnifiedPSD.PoissonSixWideSigns.six_printed_at_half_positive
#check UnifiedPSD.PoissonSixWideSigns.six_printed_at_three_fifths_negative
#check UnifiedPSD.PoissonSixWideSigns.six_printed_wide_interval_signs
#check UnifiedPSD.PoissonSixWideSigns.six_original_wide_interval_signs
#check UnifiedPSD.PoissonSixWideSigns.six_printed_mass_hasDerivAt
#check UnifiedPSD.PoissonSixWideSigns.six_printed_mass_derivative_formula
#check UnifiedPSD.PoissonSixWideSigns.six_printed_mass_derivative_bound
#check UnifiedPSD.PoissonSixWideSigns.six_printed_mass_derivative_positive

#print axioms UnifiedPSD.PoissonSixWideSigns.sixPrintedStationary
#print axioms UnifiedPSD.PoissonSixWideSigns.sixPrintedStationary_eq_original
#print axioms UnifiedPSD.PoissonSixWideSigns.six_printed_at_zero_negative
#print axioms UnifiedPSD.PoissonSixWideSigns.six_printed_at_half_positive
#print axioms UnifiedPSD.PoissonSixWideSigns.six_printed_at_three_fifths_negative
#print axioms UnifiedPSD.PoissonSixWideSigns.six_printed_wide_interval_signs
#print axioms UnifiedPSD.PoissonSixWideSigns.six_original_wide_interval_signs
#print axioms UnifiedPSD.PoissonSixWideSigns.six_printed_mass_hasDerivAt
#print axioms UnifiedPSD.PoissonSixWideSigns.six_printed_mass_derivative_formula
#print axioms UnifiedPSD.PoissonSixWideSigns.six_printed_mass_derivative_bound
#print axioms UnifiedPSD.PoissonSixWideSigns.six_printed_mass_derivative_positive

example {m : ℝ} (hm : m ∈ Icc (2264/1000:ℝ) (2265/1000)) :
    (-3*m^2+20*m-30+(-2*m^2+18*m-30)*0-m*(m-2)*0^2) < 0 ∧
      0 < (-3*m^2+20*m-30+(-2*m^2+18*m-30)*(1/2)-m*(m-2)*(1/2)^2) ∧
      (-3*m^2+20*m-30+(-2*m^2+18*m-30)*(3/5)-m*(m-2)*(3/5)^2) < 0 := by
  simpa only [sixPrintedStationary] using six_printed_wide_interval_signs hm

example {m : ℝ} (hm : m ∈ Icc (2264/1000:ℝ) (2265/1000)) :
    sixStationary m 0 < 0 ∧ 0 < sixStationary m (1/2) ∧ sixStationary m (3/5) < 0 :=
  six_original_wide_interval_signs hm

example {m t : ℝ} (hm : m ∈ Icc (2264/1000:ℝ) (2265/1000))
    (ht : t ∈ Icc (0:ℝ) (3/5)) :
    0 < deriv (fun u : ℝ => -3*u^2+20*u-30+(-2*u^2+18*u-30)*t-u*(u-2)*t^2) m := by
  simpa only [sixPrintedStationary] using six_printed_mass_derivative_positive hm ht
