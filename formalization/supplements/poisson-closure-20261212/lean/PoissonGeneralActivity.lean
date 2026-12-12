import GeneralMassContact
import QuadraticAlgebraicity

/-! General transcendence of positive stationary Poisson contact activities.
This supplement extends the frozen Paper IV source without changing it. -/

open scoped BigOperators
namespace UnifiedPSD.GeneralActivityContact
open PoissonRoute GraphEvenClique ExpPolynomialTangency GeneralMassTranscendence

noncomputable section

theorem ray_affine (s : ℕ) (m t : ℝ) :
    generalLayerRay s m t = generalLayerRay s 0 t +
      m * (generalLayerRay s 1 t - generalLayerRay s 0 t) := by
  unfold generalLayerRay
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ray_slope_positive (s : ℕ) (hs : 2 ≤ s) (t : ℝ) (ht : 0 < t) :
    0 < generalLayerRay s 1 t - generalLayerRay s 0 t := by
  have he : generalLayerRay s 1 t - generalLayerRay s 0 t =
      ∑ j ∈ Finset.range (s + 1), t ^ j *
        ((s.choose j : ℝ) * ((j : ℝ) / s) /
          ∏ i ∈ Finset.range j, blockProfile 2 s i) := by
    unfold generalLayerRay
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  apply Finset.sum_pos'
  · intro j _
    apply mul_nonneg (pow_nonneg ht.le j)
    apply div_nonneg
    · positivity
    · apply Finset.prod_nonneg
      intro i _
      unfold blockProfile
      positivity
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hd : 0 < blockProfile 2 s 0 := by
      unfold blockProfile
      simp only [Nat.reduceSub, Nat.mul_zero, Nat.sub_zero, Nat.choose_one_right]
      exact_mod_cast (show 0 < 2 * s - 1 by omega)
    simp only [pow_one, Nat.choose_one_right, Nat.cast_one, Finset.prod_range_one]
    exact mul_pos ht (div_pos (mul_pos hsR (div_pos zero_lt_one hsR)) hd)

/-- Derivative of the rational-coefficient profile with algebraic mass. -/
def rayDerivative (s : ℕ) (b : RealAlgebraic) (t : ℝ) : ℝ :=
  (layerPolynomial s b).derivative.eval₂ (algebraMap RealAlgebraic ℝ) t

theorem ray_hasDerivAt (s : ℕ) (b : RealAlgebraic) (t : ℝ) :
    HasDerivAt (generalLayerRay s (b : ℝ)) (rayDerivative s b t) t := by
  have hf : (fun x : ℝ => ((layerPolynomial s b).map
      (algebraMap RealAlgebraic ℝ)).eval x) = generalLayerRay s (b : ℝ) := by
    funext x
    simpa only [Polynomial.eval_map] using layerPolynomial_eval s b x
  have hpoly := ((layerPolynomial s b).map (algebraMap RealAlgebraic ℝ)).hasDerivAt t
  rw [hf] at hpoly
  simpa only [rayDerivative, Polynomial.derivative_map, Polynomial.eval_map] using hpoly

theorem ray_value_algebraic (s : ℕ) (b : RealAlgebraic) (t : ℝ)
    (ht : IsAlgebraic ℚ t) : IsAlgebraic ℚ (generalLayerRay s (b : ℝ) t) := by
  rw [← layerPolynomial_eval s b t]
  exact algebraic_eval (layerPolynomial s b) t ht

theorem ray_derivative_algebraic (s : ℕ) (b : RealAlgebraic) (t : ℝ)
    (ht : IsAlgebraic ℚ t) : IsAlgebraic ℚ (rayDerivative s b t) :=
  algebraic_eval (layerPolynomial s b).derivative t ht

/-- Eliminating the exponential gives a quadratic relation in retained mass. -/
theorem stationary_mass_relation (s : ℕ) (m t : ℝ)
    (hv : generalLayerRay s m t = Real.exp (m / (2 * s - 1) * t))
    (hd : HasDerivAt (generalLayerRay s m)
      (m / (2 * s - 1) * Real.exp (m / (2 * s - 1) * t)) t) :
    (-(generalLayerRay s 1 t - generalLayerRay s 0 t) / (2 * s - 1)) * m ^ 2 +
      (rayDerivative s 1 t - rayDerivative s 0 t -
        generalLayerRay s 0 t / (2 * s - 1)) * m + rayDerivative s 0 t = 0 := by
  have hd0 := ray_hasDerivAt s 0 t
  have hd1 := ray_hasDerivAt s 1 t
  have hlin := hd0.add ((hd1.sub hd0).const_mul m)
  have hf : (fun x : ℝ => generalLayerRay s 0 x +
      m * (generalLayerRay s 1 x - generalLayerRay s 0 x)) = generalLayerRay s m := by
    funext x
    exact (ray_affine s m x).symm
  change HasDerivAt (fun x : ℝ => generalLayerRay s 0 x +
      m * (generalLayerRay s 1 x - generalLayerRay s 0 x))
      (rayDerivative s 0 t + m * (rayDerivative s 1 t - rayDerivative s 0 t)) t at hlin
  rw [hf] at hlin
  have he := hlin.unique hd
  rw [← hv, ray_affine s m t] at he
  linear_combination he

/-- At every positive stationary contact, the activity is transcendental.
No rank bound beyond two, mass upper bound, or uniqueness assumption is used. -/
theorem activity_transcendental_of_contact (s : ℕ) (hs : 2 ≤ s)
    (m t : ℝ) (hm : 0 < m) (ht : 0 < t)
    (hv : generalLayerRay s m t = Real.exp (m / (2 * s - 1) * t))
    (hd : HasDerivAt (generalLayerRay s m)
      (m / (2 * s - 1) * Real.exp (m / (2 * s - 1) * t)) t) :
    Transcendental ℚ t := by
  intro hta
  have hv0 : IsAlgebraic ℚ (generalLayerRay s 0 t) := ray_value_algebraic s 0 t hta
  have hv1 : IsAlgebraic ℚ (generalLayerRay s 1 t) := ray_value_algebraic s 1 t hta
  have hd0 := ray_derivative_algebraic s 0 t hta
  have hd1 := ray_derivative_algebraic s 1 t hta
  have hB : IsAlgebraic ℚ (2 * (s : ℝ) - 1) :=
    ((isAlgebraic_natCast 2).mul (isAlgebraic_natCast s)).sub isAlgebraic_one
  have ha : IsAlgebraic ℚ
      (-(generalLayerRay s 1 t - generalLayerRay s 0 t) / (2 * s - 1)) := by
    rw [div_eq_mul_inv]
    exact (hv1.sub hv0).neg.mul hB.inv
  have hb : IsAlgebraic ℚ (rayDerivative s 1 t - rayDerivative s 0 t -
      generalLayerRay s 0 t / (2 * s - 1)) := by
    rw [div_eq_mul_inv]
    exact (hd1.sub hd0).sub (hv0.mul hB.inv)
  have hB0 : (2 * (s : ℝ) - 1) ≠ 0 := by
    have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have ha0 : -(generalLayerRay s 1 t - generalLayerRay s 0 t) / (2 * s - 1) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (ray_slope_positive s hs t ht).ne') hB0
  have hma := GeneralMassActivityAlgebra.isAlgebraic_of_quadratic ha hb hd0 ha0
    (stationary_mass_relation s m t hv hd)
  exact mass_transcendental_of_contact s hs m t hm ht hv hd hma

/-- Both coordinates of every positive stationary contact are transcendental. -/
theorem contact_coordinates_transcendental (s : ℕ) (hs : 2 ≤ s)
    (m t : ℝ) (hm : 0 < m) (ht : 0 < t)
    (hv : generalLayerRay s m t = Real.exp (m / (2 * s - 1) * t))
    (hd : HasDerivAt (generalLayerRay s m)
      (m / (2 * s - 1) * Real.exp (m / (2 * s - 1) * t)) t) :
    Transcendental ℚ m ∧ Transcendental ℚ t :=
  ⟨mass_transcendental_of_contact s hs m t hm ht hv hd,
    activity_transcendental_of_contact s hs m t hm ht hv hd⟩

/-- The general activity result at the actual optimal common-test mass. -/
theorem optimal_activity_transcendental (s : ℕ) (hs : 3 ≤ s) (t : ℝ) (ht : 0 < t)
    (hv : generalLayerRay s (theta s (by omega)) t =
      Real.exp (theta s (by omega) / (2 * s - 1) * t))
    (hd : HasDerivAt (generalLayerRay s (theta s (by omega)))
      (theta s (by omega) / (2 * s - 1) *
        Real.exp (theta s (by omega) / (2 * s - 1) * t)) t) :
    Transcendental ℚ t := by
  have hθ := theta_spec s (show 2 ≤ s by omega)
  have hsR : (3 : ℝ) ≤ s := by exact_mod_cast hs
  exact activity_transcendental_of_contact s (by omega) _ t
    (by linarith [hθ.1.1]) ht hv hd

/-- Every rank at least three has an optimal positive stationary contact with
both coordinates transcendental. Existence is inherited from frozen source A. -/
theorem exists_optimal_contact_transcendental (s : ℕ) (hs : 3 ≤ s) :
    ∃ t : ℝ, 0 < t ∧
      generalLayerRay s (theta s (by omega)) t =
        Real.exp (theta s (by omega) / (2 * s - 1) * t) ∧
      HasDerivAt (generalLayerRay s (theta s (by omega)))
        (theta s (by omega) / (2 * s - 1) *
          Real.exp (theta s (by omega) / (2 * s - 1) * t)) t ∧
      Transcendental ℚ (theta s (by omega)) ∧ Transcendental ℚ t := by
  obtain ⟨t, ht, hv, hd⟩ := GeneralMassContact.exists_stationary_contact s hs
  exact ⟨t, ht, hv, hd, GeneralMassContact.theta_transcendental s hs,
    optimal_activity_transcendental s hs t ht hv hd⟩

end
end UnifiedPSD.GeneralActivityContact

#print axioms UnifiedPSD.GeneralActivityContact.activity_transcendental_of_contact
#print axioms UnifiedPSD.GeneralActivityContact.contact_coordinates_transcendental
#print axioms UnifiedPSD.GeneralActivityContact.optimal_activity_transcendental
#print axioms UnifiedPSD.GeneralActivityContact.exists_optimal_contact_transcendental
