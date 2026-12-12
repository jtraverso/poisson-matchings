import NumericalOptima

#check UnifiedPSD.PoissonNumerical.mass_lo3
#check UnifiedPSD.PoissonNumerical.mass_hi3
#check UnifiedPSD.PoissonNumerical.mass_printed_lo3
#check UnifiedPSD.PoissonNumerical.mass_printed_hi3
#check UnifiedPSD.PoissonNumerical.time_lo3
#check UnifiedPSD.PoissonNumerical.time_hi3
#check UnifiedPSD.PoissonNumerical.root_lo3
#check UnifiedPSD.PoissonNumerical.root_hi3
#check UnifiedPSD.PoissonNumerical.obstruction_time3
#check UnifiedPSD.PoissonNumerical.exp_lo3
#check UnifiedPSD.PoissonNumerical.exp_hi3
#check UnifiedPSD.PoissonNumerical.mass_lo4
#check UnifiedPSD.PoissonNumerical.mass_hi4
#check UnifiedPSD.PoissonNumerical.mass_printed_lo4
#check UnifiedPSD.PoissonNumerical.mass_printed_hi4
#check UnifiedPSD.PoissonNumerical.time_lo4
#check UnifiedPSD.PoissonNumerical.time_hi4
#check UnifiedPSD.PoissonNumerical.root_lo4
#check UnifiedPSD.PoissonNumerical.root_hi4
#check UnifiedPSD.PoissonNumerical.obstruction_time4
#check UnifiedPSD.PoissonNumerical.exp_lo4
#check UnifiedPSD.PoissonNumerical.exp_hi4
#check UnifiedPSD.PoissonNumerical.profile6
#check UnifiedPSD.PoissonNumerical.profile8
#check UnifiedPSD.PoissonNumerical.stationary6
#check UnifiedPSD.PoissonNumerical.stationary8
#check UnifiedPSD.PoissonNumerical.taylorLower
#check UnifiedPSD.PoissonNumerical.taylorUpper
#check UnifiedPSD.PoissonNumerical.taylorLower_le_exp
#print axioms UnifiedPSD.PoissonNumerical.taylorLower_le_exp
#check UnifiedPSD.PoissonNumerical.exp_le_taylorUpper
#print axioms UnifiedPSD.PoissonNumerical.exp_le_taylorUpper
#check UnifiedPSD.PoissonNumerical.six_peak_lower_certificate
#print axioms UnifiedPSD.PoissonNumerical.six_peak_lower_certificate
#check UnifiedPSD.PoissonNumerical.six_obstruction_upper_certificate
#print axioms UnifiedPSD.PoissonNumerical.six_obstruction_upper_certificate
#check UnifiedPSD.PoissonNumerical.eight_peak_lower_certificate
#print axioms UnifiedPSD.PoissonNumerical.eight_peak_lower_certificate
#check UnifiedPSD.PoissonNumerical.eight_obstruction_upper_certificate
#print axioms UnifiedPSD.PoissonNumerical.eight_obstruction_upper_certificate
#check UnifiedPSD.PoissonNumerical.quadratic_positive_on
#print axioms UnifiedPSD.PoissonNumerical.quadratic_positive_on
#check UnifiedPSD.PoissonNumerical.six_lower_feasible
#print axioms UnifiedPSD.PoissonNumerical.six_lower_feasible
#check UnifiedPSD.PoissonNumerical.six_upper_infeasible
#print axioms UnifiedPSD.PoissonNumerical.six_upper_infeasible
#check UnifiedPSD.PoissonNumerical.six_contact_printed_bounds
#print axioms UnifiedPSD.PoissonNumerical.six_contact_printed_bounds
#check UnifiedPSD.PoissonNumerical.six_printed_precision
#print axioms UnifiedPSD.PoissonNumerical.six_printed_precision
#check UnifiedPSD.PoissonNumerical.profile8_mono
#print axioms UnifiedPSD.PoissonNumerical.profile8_mono
#check UnifiedPSD.PoissonNumerical.eight_lower_feasible
#print axioms UnifiedPSD.PoissonNumerical.eight_lower_feasible
#check UnifiedPSD.PoissonNumerical.eight_upper_infeasible
#print axioms UnifiedPSD.PoissonNumerical.eight_upper_infeasible
#check UnifiedPSD.PoissonNumerical.eight_contact_printed_bounds
#print axioms UnifiedPSD.PoissonNumerical.eight_contact_printed_bounds
#check UnifiedPSD.PoissonNumerical.eight_printed_precision
#print axioms UnifiedPSD.PoissonNumerical.eight_printed_precision
#check UnifiedPSD.PoissonNumerical.general_ray_three
#print axioms UnifiedPSD.PoissonNumerical.general_ray_three
#check UnifiedPSD.PoissonNumerical.general_ray_four
#print axioms UnifiedPSD.PoissonNumerical.general_ray_four
#check UnifiedPSD.PoissonNumerical.classification_eq_theta
#print axioms UnifiedPSD.PoissonNumerical.classification_eq_theta
#check UnifiedPSD.PoissonNumerical.actual_k6_printed_precision
#print axioms UnifiedPSD.PoissonNumerical.actual_k6_printed_precision
#check UnifiedPSD.PoissonNumerical.actual_k8_printed_precision
#print axioms UnifiedPSD.PoissonNumerical.actual_k8_printed_precision
#check UnifiedPSD.PoissonNumerical.printed_interval_widths
#print axioms UnifiedPSD.PoissonNumerical.printed_interval_widths
#check UnifiedPSD.PoissonNumerical.k8_printed_rounding
#print axioms UnifiedPSD.PoissonNumerical.k8_printed_rounding

open UnifiedPSD.PoissonNumerical UnifiedPSD.GraphEvenClique

example : ∃ t : ℝ, (2264506882751159879826397660778600671/10^36 : ℝ) < theta 3 (by decide) ∧
    theta 3 (by decide) < (2264506882751159879826397660778600672/10^36 : ℝ) ∧
    (567078289836022917756530768538/10^30 : ℝ) < t ∧ t < (567078289836022917756530768539/10^30 : ℝ) := by
  obtain ⟨t,ml,mh,tl,th,_,_,_⟩ := actual_k6_printed_precision
  refine ⟨t,?_,?_,?_,?_⟩
  · convert ml using 1
    norm_num [mass_lo3]
  · convert mh using 1
    norm_num [mass_hi3]
  · convert tl using 1
    norm_num [time_lo3]
  · convert th using 1
    norm_num [time_hi3]

example : ∃ t : ℝ, (3256263243110708124369221482629113026424322478723144660593560541472726247568580844636942391508742977761046/10^105 : ℝ) < theta 4 (by decide) ∧
    theta 4 (by decide) < (3256263243110708124369221482629113026424322478723144660593560541472726247568580844636942391508742977761047/10^105 : ℝ) ∧
    (1581109654157750614150658525788967852457624032567870317892261551229180158326647702234421127520456103104917/10^105 : ℝ) < t ∧ t < (1581109654157750614150658525788967852457624032567870317892261551229180158326647702234421127520456103104918/10^105 : ℝ) := by
  obtain ⟨t,ml,mh,tl,th,_,_,_⟩ := actual_k8_printed_precision
  refine ⟨t,?_,?_,?_,?_⟩
  · convert ml using 1
    norm_num [mass_printed_lo4]
  · convert mh using 1
    norm_num [mass_printed_hi4]
  · convert tl using 1
    norm_num [time_lo4]
  · convert th using 1
    norm_num [time_hi4]
