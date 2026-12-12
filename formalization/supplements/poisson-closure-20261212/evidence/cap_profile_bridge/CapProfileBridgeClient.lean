module
public import CapProfileBridge

#check UnifiedPSD.PoissonNumericalAuxiliary.capAffine_profile_identity
#check UnifiedPSD.PoissonNumericalAuxiliary.cap_profile_printed_margin
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.capAffine_profile_identity
#print axioms UnifiedPSD.PoissonNumericalAuxiliary.cap_profile_printed_margin

example :
    (4/10^7 : ℝ) <
      UnifiedPSD.PoissonNumerical.profile8 (3460241/10^6) (25/12) -
        UnifiedPSD.PoissonNumericalAuxiliary.capEnvelopeOriginal (3460241/10^6) :=
  UnifiedPSD.PoissonNumericalAuxiliary.cap_profile_printed_margin
