import GeneralContactUniqueness

namespace UnifiedPSD.GeneralContactUniqueness

open PoissonRoute GraphEvenClique GeneralMassContact

/-- General uniqueness for a feasible common-mean mass in the open top layer.
The full scalar inequality is assumed; the positive contacts themselves need
not be given with derivative certificates. -/
theorem general_mass_positive_contact_unique {r : ℕ} (hr : 3 ≤ r) {m : ℝ}
    (hmlo : (r : ℝ) - 1 < m) (hmhi : m ≤ r)
    (hpass : ∀ t : ℝ, 0 < t → generalLayerRay r m t ≤
      Real.exp (m / (2 * r - 1) * t))
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hue : generalLayerRay r m u = Real.exp (m / (2 * r - 1) * u))
    (hve : generalLayerRay r m v = Real.exp (m / (2 * r - 1) * v)) :
    u = v := by
  apply layerProfile_contact_unique hr (d := (r : ℝ) - m)
    (sub_nonneg.mpr hmhi) (by linarith) ?_ hu hv ?_ ?_
  · intro t ht
    simpa only [← generalLayerRay_eq_layerProfile, sub_sub_cancel] using hpass t ht
  · simpa only [← generalLayerRay_eq_layerProfile, sub_sub_cancel] using hue
  · simpa only [← generalLayerRay_eq_layerProfile, sub_sub_cancel] using hve

/-- The positive contact of the actual optimum is unique at every rank
at least three. There is no numerical bracket or finite-rank restriction. -/
theorem theta_positive_contact_unique (r : ℕ) (hr : 3 ≤ r)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hue : generalLayerRay r (theta r (by omega)) u =
      Real.exp (theta r (by omega) / (2 * r - 1) * u))
    (hve : generalLayerRay r (theta r (by omega)) v =
      Real.exp (theta r (by omega) / (2 * r - 1) * v)) :
    u = v := by
  have htheta := theta_spec r (show 2 ≤ r by omega)
  have hpass := (general_common_mean_mass_iff (show 2 ≤ r by omega)
    htheta.1.1.le htheta.1.2.le).mp htheta.2.1
  apply general_mass_positive_contact_unique hr htheta.1.1 htheta.1.2.le ?_ hu hv hue hve
  intro t ht
  simpa only [div_mul_eq_mul_div] using hpass t ht.le

/-- Existence and uniqueness of the positive contact at the optimal mass,
for every even order at least six. -/
theorem existsUniqueTheta (r : ℕ) (hr : 3 ≤ r) :
    ∃! t : ℝ, 0 < t ∧
      generalLayerRay r (theta r (by omega)) t =
        Real.exp (theta r (by omega) / (2 * r - 1) * t) := by
  obtain ⟨t, ht, hv⟩ := exists_positive_contact r hr
  refine ⟨t, ⟨ht, hv⟩, ?_⟩
  intro u hu
  exact theta_positive_contact_unique r hr hu.1 ht hu.2 hv

end UnifiedPSD.GeneralContactUniqueness
