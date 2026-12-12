import PoissonGeneralActivity
import PoissonGeneralUniqueness

namespace UnifiedPSD.PoissonGeneralContactClosure
open PoissonRoute GraphEvenClique GeneralActivityContact GeneralContactUniqueness

/-- The general contact part of Poisson Theorem 3.2: there is exactly one
positive contact, and every positive contact is tangent with both coordinates
transcendental. The mass is the actual common-test optimum. -/
theorem unique_tangent_transcendental_contact (s : ℕ) (hs : 3 ≤ s) :
    (∃! t : ℝ, 0 < t ∧
      generalLayerRay s (theta s (by omega)) t =
        Real.exp (theta s (by omega) / (2 * s - 1) * t)) ∧
    ∀ t : ℝ, 0 < t →
      generalLayerRay s (theta s (by omega)) t =
        Real.exp (theta s (by omega) / (2 * s - 1) * t) →
      HasDerivAt (generalLayerRay s (theta s (by omega)))
        (theta s (by omega) / (2 * s - 1) *
          Real.exp (theta s (by omega) / (2 * s - 1) * t)) t ∧
      Transcendental ℚ (theta s (by omega)) ∧ Transcendental ℚ t := by
  refine ⟨existsUniqueTheta s hs, ?_⟩
  intro t ht hv
  obtain ⟨u, hu, hvu, hdu, hθ, htu⟩ := exists_optimal_contact_transcendental s hs
  have hEq : t = u := theta_positive_contact_unique s hs ht hu hv hvu
  subst t
  exact ⟨hdu, hθ, htu⟩

end UnifiedPSD.PoissonGeneralContactClosure

#print axioms UnifiedPSD.PoissonGeneralContactClosure.unique_tangent_transcendental_contact
