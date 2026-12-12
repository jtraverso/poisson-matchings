module
public import CapEnvelopeRoot

@[expose] public section

namespace UnifiedPSD.PoissonNumericalAuxiliary

/-- The affine envelope comparison is the manuscript's quartic at activity 25/12. -/
theorem capAffine_profile_identity (m : ℝ) :
    capAffine m = UnifiedPSD.PoissonNumerical.profile8 m (25/12) := by
  unfold capAffine UnifiedPSD.PoissonNumerical.profile8
  ring

/-- The printed strict margin, stated directly with the manuscript profile. -/
theorem cap_profile_printed_margin :
    (4/10^7 : ℝ) <
      UnifiedPSD.PoissonNumerical.profile8 (3460241/10^6) (25/12) -
        capEnvelopeOriginal (3460241/10^6) := by
  rw [← capAffine_profile_identity]
  exact cap_rational_printed_margin

end UnifiedPSD.PoissonNumericalAuxiliary
