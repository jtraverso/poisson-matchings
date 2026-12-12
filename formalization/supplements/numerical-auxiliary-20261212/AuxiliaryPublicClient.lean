module
public import ContactResidualWitness
public import CapEnvelopeRoot
public import QuarticMargins

open UnifiedPSD.PoissonNumericalAuxiliary

#check UnifiedPSD.PoissonNumericalAuxiliary.affine_interval
#check UnifiedPSD.PoissonNumericalAuxiliary.interval_mul
#check UnifiedPSD.PoissonNumericalAuxiliary.interval_abs_le
#check UnifiedPSD.PoissonNumericalAuxiliary.exp_double
#check UnifiedPSD.PoissonNumericalAuxiliary.C2
#check UnifiedPSD.PoissonNumericalAuxiliary.C1
#check UnifiedPSD.PoissonNumericalAuxiliary.C0
#check UnifiedPSD.PoissonNumericalAuxiliary.C2t
#check UnifiedPSD.PoissonNumericalAuxiliary.C1t
#check UnifiedPSD.PoissonNumericalAuxiliary.C0t
#check UnifiedPSD.PoissonNumericalAuxiliary.P
#check UnifiedPSD.PoissonNumericalAuxiliary.Pm
#check UnifiedPSD.PoissonNumericalAuxiliary.Pt
#check UnifiedPSD.PoissonNumericalAuxiliary.H
#check UnifiedPSD.PoissonNumericalAuxiliary.Hm
#check UnifiedPSD.PoissonNumericalAuxiliary.Ht
#check UnifiedPSD.PoissonNumericalAuxiliary.A00
#check UnifiedPSD.PoissonNumericalAuxiliary.A01
#check UnifiedPSD.PoissonNumericalAuxiliary.A10
#check UnifiedPSD.PoissonNumericalAuxiliary.A11
#check UnifiedPSD.PoissonNumericalAuxiliary.newtonBox
#check UnifiedPSD.PoissonNumericalAuxiliary.contactBox
#check UnifiedPSD.PoissonNumericalAuxiliary.Hm_identity
#check UnifiedPSD.PoissonNumericalAuxiliary.stationary_identity
#check UnifiedPSD.PoissonNumericalAuxiliary.stationary_derivative_identity
#check UnifiedPSD.PoissonNumericalAuxiliary.newton_Pm_lt
#check UnifiedPSD.PoissonNumericalAuxiliary.newton_Pt_gt
#check UnifiedPSD.PoissonNumericalAuxiliary.A00_bound_rational
#check UnifiedPSD.PoissonNumericalAuxiliary.A01_bound_rational
#check UnifiedPSD.PoissonNumericalAuxiliary.A10_bound_rational
#check UnifiedPSD.PoissonNumericalAuxiliary.A11_bound_rational
#check UnifiedPSD.PoissonNumericalAuxiliary.row
#check UnifiedPSD.PoissonNumericalAuxiliary.row_apply
#check UnifiedPSD.PoissonNumericalAuxiliary.hasFDerivAt_P
#check UnifiedPSD.PoissonNumericalAuxiliary.hasFDerivAt_H
#check UnifiedPSD.PoissonNumericalAuxiliary.hasFDerivAt_contact_exp
#check UnifiedPSD.PoissonNumericalAuxiliary.hasDerivAt_P_mass
#check UnifiedPSD.PoissonNumericalAuxiliary.hasDerivAt_P_activity
#check UnifiedPSD.PoissonNumericalAuxiliary.contact_exp_lower_rational
#check UnifiedPSD.PoissonNumericalAuxiliary.contact_exp_upper_rational
#check UnifiedPSD.PoissonNumericalAuxiliary.contact_exp_bounds
#check UnifiedPSD.PoissonNumericalAuxiliary.contact_jacobian_entries
#check UnifiedPSD.PoissonNumericalAuxiliary.discriminant
#check UnifiedPSD.PoissonNumericalAuxiliary.massBranch
#check UnifiedPSD.PoissonNumericalAuxiliary.contactBranch
#check UnifiedPSD.PoissonNumericalAuxiliary.newton_rectangle_partials
#check UnifiedPSD.PoissonNumericalAuxiliary.newton_C2_positive
#check UnifiedPSD.PoissonNumericalAuxiliary.newton_corner_signs
#check UnifiedPSD.PoissonNumericalAuxiliary.newton_activity_strictMono
#check UnifiedPSD.PoissonNumericalAuxiliary.newton_root_exists
#check UnifiedPSD.PoissonNumericalAuxiliary.newton_smaller_root_formula
#check UnifiedPSD.PoissonNumericalAuxiliary.newton_branch_spec
#check UnifiedPSD.PoissonNumericalAuxiliary.massBranch_differentiableAt
#check UnifiedPSD.PoissonNumericalAuxiliary.rationalized_quadratic_root
#check UnifiedPSD.PoissonNumericalAuxiliary.massBranch_polynomial
#check UnifiedPSD.PoissonNumericalAuxiliary.massBranch_hasDerivAt
#check UnifiedPSD.PoissonNumericalAuxiliary.contactBranch_hasDerivAt
#check UnifiedPSD.PoissonNumericalAuxiliary.matrix2
#check UnifiedPSD.PoissonNumericalAuxiliary.newtonJ
#check UnifiedPSD.PoissonNumericalAuxiliary.contactF
#check UnifiedPSD.PoissonNumericalAuxiliary.residualMap
#check UnifiedPSD.PoissonNumericalAuxiliary.contactDF
#check UnifiedPSD.PoissonNumericalAuxiliary.remainderDF
#check UnifiedPSD.PoissonNumericalAuxiliary.hasFDerivAt_contactF
#check UnifiedPSD.PoissonNumericalAuxiliary.remainderDF_identity
#check UnifiedPSD.PoissonNumericalAuxiliary.hasFDerivAt_residualMap
#check UnifiedPSD.PoissonNumericalAuxiliary.row_norm_bound
#check UnifiedPSD.PoissonNumericalAuxiliary.matrix2_norm_bound
#check UnifiedPSD.PoissonNumericalAuxiliary.remainderDF_norm_bound
#check UnifiedPSD.PoissonNumericalAuxiliary.printed_jacobian_bound
#check UnifiedPSD.PoissonNumericalAuxiliary.printed_jacobian_sup_bound
#check UnifiedPSD.PoissonNumericalAuxiliary.contact_residual_error_bound
#check UnifiedPSD.PoissonNumericalAuxiliary.capEnvelope
#check UnifiedPSD.PoissonNumericalAuxiliary.capAffine
#check UnifiedPSD.PoissonNumericalAuxiliary.capGap
#check UnifiedPSD.PoissonNumericalAuxiliary.capEnvelopeOriginal
#check UnifiedPSD.PoissonNumericalAuxiliary.capRootLower
#check UnifiedPSD.PoissonNumericalAuxiliary.capRootUpper
#check UnifiedPSD.PoissonNumericalAuxiliary.capRootRounded
#check UnifiedPSD.PoissonNumericalAuxiliary.exp_square_enclosure
#check UnifiedPSD.PoissonNumericalAuxiliary.capEnvelope_identity
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_0
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_1
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_2
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_3
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_4
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_5
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_6
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_7
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_8
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_9
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_10
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_11
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_lower_certificate
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_upper_certificate
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_margin_certificate
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_exponential_coarse_bound
#check UnifiedPSD.PoissonNumericalAuxiliary.capEnvelopeSlope
#check UnifiedPSD.PoissonNumericalAuxiliary.hasDerivAt_capEnvelope
#check UnifiedPSD.PoissonNumericalAuxiliary.hasDerivAt_capGap
#check UnifiedPSD.PoissonNumericalAuxiliary.capEnvelopeSlope_bound
#check UnifiedPSD.PoissonNumericalAuxiliary.capGap_strictMono
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_envelope_unique_root
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_root_printed_precision
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_rational_printed_margin
#check UnifiedPSD.PoissonNumericalAuxiliary.quarticMassLower
#check UnifiedPSD.PoissonNumericalAuxiliary.quarticMassUpper
#check UnifiedPSD.PoissonNumericalAuxiliary.quarticTimeLower
#check UnifiedPSD.PoissonNumericalAuxiliary.quarticTimeUpper
#check UnifiedPSD.PoissonNumericalAuxiliary.quarticDyadic32
#check UnifiedPSD.PoissonNumericalAuxiliary.geometricTaylor20
#check UnifiedPSD.PoissonNumericalAuxiliary.quartic_dyadic32_lower_bracket
#check UnifiedPSD.PoissonNumericalAuxiliary.quartic_dyadic32_upper_bracket
#check UnifiedPSD.PoissonNumericalAuxiliary.quartic_dyadic32_width
#check UnifiedPSD.PoissonNumericalAuxiliary.quartic_printed_lower_margin
#check UnifiedPSD.PoissonNumericalAuxiliary.quartic_printed_upper_margin
#check UnifiedPSD.PoissonNumericalAuxiliary.exists_optimal_contact_residual_certificate

-- Kernel axiom reports for every named declaration, including definitions.
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.affine_interval
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.interval_mul
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.interval_abs_le
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.exp_double
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.C2
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.C1
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.C0
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.C2t
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.C1t
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.C0t
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.P
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.Pm
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.Pt
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.H
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.Hm
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.Ht
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.A00
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.A01
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.A10
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.A11
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.newtonBox
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.contactBox
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.Hm_identity
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.stationary_identity
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.stationary_derivative_identity
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.newton_Pm_lt
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.newton_Pt_gt
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.A00_bound_rational
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.A01_bound_rational
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.A10_bound_rational
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.A11_bound_rational
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.row
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.row_apply
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.hasFDerivAt_P
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.hasFDerivAt_H
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.hasFDerivAt_contact_exp
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.hasDerivAt_P_mass
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.hasDerivAt_P_activity
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.contact_exp_lower_rational
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.contact_exp_upper_rational
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.contact_exp_bounds
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.contact_jacobian_entries
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.discriminant
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.massBranch
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.contactBranch
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.newton_rectangle_partials
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.newton_C2_positive
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.newton_corner_signs
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.newton_activity_strictMono
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.newton_root_exists
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.newton_smaller_root_formula
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.newton_branch_spec
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.massBranch_differentiableAt
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.rationalized_quadratic_root
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.massBranch_polynomial
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.massBranch_hasDerivAt
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.contactBranch_hasDerivAt
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.matrix2
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.newtonJ
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.contactF
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.residualMap
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.contactDF
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.remainderDF
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.hasFDerivAt_contactF
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.remainderDF_identity
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.hasFDerivAt_residualMap
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.row_norm_bound
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.matrix2_norm_bound
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.remainderDF_norm_bound
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.printed_jacobian_bound
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.printed_jacobian_sup_bound
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.contact_residual_error_bound
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.capEnvelope
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.capAffine
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.capGap
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.capEnvelopeOriginal
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.capRootLower
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.capRootUpper
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.capRootRounded
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.exp_square_enclosure
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.capEnvelope_identity
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_0
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_1
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_2
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_3
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_4
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_5
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_6
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_7
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_8
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_9
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_10
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exp_11
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_lower_certificate
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_upper_certificate
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_margin_certificate
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_exponential_coarse_bound
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.capEnvelopeSlope
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.hasDerivAt_capEnvelope
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.hasDerivAt_capGap
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.capEnvelopeSlope_bound
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.capGap_strictMono
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_envelope_unique_root
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_root_printed_precision
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_rational_printed_margin
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.quarticMassLower
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.quarticMassUpper
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.quarticTimeLower
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.quarticTimeUpper
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.quarticDyadic32
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.geometricTaylor20
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.quartic_dyadic32_lower_bracket
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.quartic_dyadic32_upper_bracket
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.quartic_dyadic32_width
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.quartic_printed_lower_margin
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.quartic_printed_upper_margin
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.exists_optimal_contact_residual_certificate

example {m t : ℝ} (hm : (3256/1000:ℝ) ≤ m ∧ m ≤ 3257/1000)
    (ht : (1581/1000:ℝ) ≤ t ∧ t ≤ 1582/1000) :
    Pm m t < -90 ∧ (9/10:ℝ) < Pt m t := newton_rectangle_partials hm ht

example {t : ℝ} (ht : (1581/1000:ℝ) ≤ t ∧ t ≤ 1582/1000) :
    HasDerivAt massBranch (-Pt (massBranch t) t/Pm (massBranch t) t) t :=
  massBranch_hasDerivAt ht

example {t : ℝ} (ht : (1581/1000:ℝ) ≤ t ∧ t ≤ 1582/1000) :
    HasDerivAt contactBranch
      (Real.exp (-t*massBranch t/7)*(-Pt (massBranch t) t/Pm (massBranch t) t)*
        (t*C2 t/105-t*H (massBranch t) t/7)) t := contactBranch_hasDerivAt ht

example :
    sSup ((fun x : ℝ × ℝ =>
      ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)-newtonJ.comp (fderiv ℝ contactF x)‖) '' contactBox) <
        (1/10 : ℝ) := printed_jacobian_sup_bound

example {x x₀ : ℝ × ℝ} (hx : x ∈ contactBox) (hx₀ : x₀ ∈ contactBox)
    (hzero : contactF x = 0) :
    ‖x-x₀‖ ≤ (10/9:ℝ)*‖newtonJ (contactF x₀)‖ := contact_residual_error_bound hx hx₀ hzero

example : ∃! m : ℝ, m ∈ Set.Icc (24/7:ℝ) (25/7) ∧ capEnvelopeOriginal m = capAffine m :=
  cap_envelope_unique_root

example {m : ℝ} (hm : m ∈ Set.Icc (24/7:ℝ) (25/7))
    (heq : capEnvelopeOriginal m = capAffine m) :
    capRootLower < m ∧ m < capRootUpper ∧ |m-capRootRounded| < (1/(2*10^16):ℝ) :=
  cap_root_printed_precision hm heq

example : (4/10^7:ℝ) < capAffine (3460241/10^6)-capEnvelopeOriginal (3460241/10^6) :=
  cap_rational_printed_margin
