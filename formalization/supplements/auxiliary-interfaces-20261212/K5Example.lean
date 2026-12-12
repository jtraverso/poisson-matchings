module
public import Poisson.Odd

@[expose] public section

open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

theorem observed_inclusionMass {m : ℕ} (H T : Finset (Block m 2)) (hTH : T ⊆ H) :
    inclusionMass rowWeight (oddObserved H) T = inclusionMass rowWeight rowSample T := by
  classical
  unfold inclusionMass
  apply Finset.sum_congr rfl
  intro σ _
  have he : T ⊆ oddObserved H σ ↔ T ⊆ rowSample σ := by
    simp only [oddObserved, Finset.subset_inter_iff, hTH, true_and]
  simp only [he]

theorem k5_two_edge_inclusions (H : Finset (Block 3 2))
    (e f : Block 3 2) (he : e ∈ H) (hf : f ∈ H)
    (hne : e ≠ f) (hd : blockDisjoint e f) :
    inclusionMass rowWeight (oddObserved H) {e} = (1 / 5 : ℝ) ∧
    inclusionMass rowWeight (oddObserved H) {f} = (1 / 5 : ℝ) ∧
    inclusionMass rowWeight (oddObserved H) {e, f} = (1 / 15 : ℝ) := by
  classical
  have single (g : Block 3 2) (hg : g ∈ H) :
      inclusionMass rowWeight (oddObserved H) {g} = (1 / 5 : ℝ) := by
    rw [observed_inclusionMass H {g} (by simpa)]
    have hc : pairCompatible blockDisjoint ({g} : Finset (Block 3 2)) := by
      intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      exact (hab (ha.trans hb.symm)).elim
    rw [blocks_inclusionMass (by decide : 0 < 2), ite_eq_left hc]
    norm_num [blockProfile]
  refine ⟨single e he, single f hf, ?_⟩
  rw [observed_inclusionMass H {e, f}
    (Finset.insert_subset_iff.mpr ⟨he, Finset.singleton_subset_iff.mpr hf⟩)]
  have hc : pairCompatible blockDisjoint ({e, f} : Finset (Block 3 2)) := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hab rfl).elim
  rw [blocks_inclusionMass (by decide : 0 < 2), ite_eq_left hc]
  norm_num [blockProfile, hne]

theorem k5_two_edge_transform (H : Finset (Block 3 2))
    (e f : Block 3 2) (he : e ∈ H) (hf : f ∈ H)
    (hne : e ≠ f) (hd : blockDisjoint e f) (t : ℝ) :
    transform rowWeight (oddObserved H) {e, f} (fun _ => t) =
      1 + 2 * t / 5 + t ^ 2 / 15 := by
  classical
  obtain ⟨h1, h2, h12⟩ := k5_two_edge_inclusions H e f he hf hne hd
  have hw : (∑ σ : Equiv.Perm (Fin 3 × Fin 2), (rowWeight σ : ℝ)) = 1 := by
    simp [rowWeight, Nat.card_eq_fintype_card, nsmul_eq_mul, Fintype.card_ne_zero]
  have hexpand : transform rowWeight (oddObserved H) {e, f} (fun _ => t) =
      (∑ σ : Equiv.Perm (Fin 3 × Fin 2), rowWeight σ) +
      t * inclusionMass rowWeight (oddObserved H) {e} +
      t * inclusionMass rowWeight (oddObserved H) {f} +
      t ^ 2 * inclusionMass rowWeight (oddObserved H) {e, f} := by
    unfold transform inclusionMass
    simp only [Finset.prod_insert (by simpa : e ∉ ({f} : Finset (Block 3 2))),
      Finset.prod_singleton, Finset.singleton_subset_iff, Finset.insert_subset_iff]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases he' : e ∈ oddObserved H σ <;> by_cases hf' : f ∈ oddObserved H σ <;>
      simp [he', hf'] <;> ring
  rw [hexpand, hw, h1, h2, h12]
  ring

def k5First : Block 3 2 :=
  ⟨{((0 : Fin 3), (0 : Fin 2)), ((0 : Fin 3), (1 : Fin 2))}, by decide⟩

def k5Second : Block 3 2 :=
  ⟨{((1 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (1 : Fin 2))}, by decide⟩

noncomputable def k5ObservedEdges : Finset (Block 3 2) :=
  Finset.univ.filter fun e => ((2 : Fin 3), (1 : Fin 2)) ∉ e.val

theorem k5_hit_polynomial_positive (t : ℝ) :
    0 < 1 + 2 * t / 5 + t ^ 2 / 15 := by
  nlinarith [sq_nonneg (t + 3)]

theorem k5_hit_complex_roots :
    (∃ z : ℂ, 1 + 2 * z / 5 + z ^ 2 / 15 = 0 ∧ z.im ≠ 0) ∧
    (∀ z : ℂ, 1 + 2 * z / 5 + z ^ 2 / 15 = 0 → z.im ≠ 0) := by
  constructor
  · let z : ℂ := -3 + (Real.sqrt 6 : ℂ) * Complex.I
    have hs : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
    have hp : (15 : ℂ) + 6 * z + z ^ 2 = 0 := by
      calc
        _ = (Real.sqrt 6 : ℂ) ^ 2 * Complex.I ^ 2 + 6 := by dsimp [z]; ring
        _ = 0 := by rw [hs, Complex.I_sq]; norm_num
    refine ⟨z, ?_, ?_⟩
    · linear_combination hp / 15
    · simp [z]
  · intro z hz hzi
    have he : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [hzi]
    rw [he] at hz
    have hr : 1 + 2 * z.re / 5 + z.re ^ 2 / 15 = 0 := by exact_mod_cast hz
    exact (ne_of_gt (k5_hit_polynomial_positive z.re)) hr

/-- The printed K5 example: true marginals and joint probability, strictly
positive covariance, the exact hit polynomial and its negative discriminant.
The final positivity assertion excludes every real zero of that polynomial. -/
theorem k5_positive_covariance_nonreal_hit_example :
    inclusionMass rowWeight (oddObserved k5ObservedEdges) {k5First} = (1 / 5 : ℝ) ∧
    inclusionMass rowWeight (oddObserved k5ObservedEdges) {k5Second} = (1 / 5 : ℝ) ∧
    inclusionMass rowWeight (oddObserved k5ObservedEdges) {k5First, k5Second} = (1 / 15 : ℝ) ∧
    inclusionMass rowWeight (oddObserved k5ObservedEdges) {k5First, k5Second} -
      inclusionMass rowWeight (oddObserved k5ObservedEdges) {k5First} *
      inclusionMass rowWeight (oddObserved k5ObservedEdges) {k5Second} = (2 / 75 : ℝ) ∧
    (∀ t : ℝ, transform rowWeight (oddObserved k5ObservedEdges) {k5First, k5Second}
      (fun _ => t) = 1 + 2 * t / 5 + t ^ 2 / 15) ∧
    ((2 / 5 : ℝ) ^ 2 - 4 * (1 / 15 : ℝ) = -(8 / 75 : ℝ)) ∧
    (∀ t : ℝ, 0 < 1 + 2 * t / 5 + t ^ 2 / 15) ∧
    ((∃ z : ℂ, 1 + 2 * z / 5 + z ^ 2 / 15 = 0 ∧ z.im ≠ 0) ∧
      (∀ z : ℂ, 1 + 2 * z / 5 + z ^ 2 / 15 = 0 → z.im ≠ 0)) ∧
    PoissonOn rowWeight rowSample k5ObservedEdges (1 / 5 : ℝ) := by
  classical
  have he : k5First ∈ k5ObservedEdges := by simp [k5ObservedEdges, k5First]
  have hf : k5Second ∈ k5ObservedEdges := by simp [k5ObservedEdges, k5Second]
  have hne : k5First ≠ k5Second := by decide
  have hd : blockDisjoint k5First k5Second := by simp [blockDisjoint, k5First, k5Second]
  obtain ⟨h1, h2, h12⟩ := k5_two_edge_inclusions _ _ _ he hf hne hd
  refine ⟨h1, h2, h12, ?_, ?_, ?_, k5_hit_polynomial_positive, k5_hit_complex_roots, ?_⟩
  · rw [h1, h2, h12]
    norm_num
  · exact k5_two_edge_transform _ _ _ he hf hne hd
  · norm_num
  · have hp := odd_observed_poisson (by decide : 2 ≤ 3)
      ((2 : Fin 3), (1 : Fin 2)) k5ObservedEdges (by
        intro e he
        exact (Finset.mem_filter.mp he).2)
    simpa [blockProfile] using hp

end PoissonRoute

#print axioms PoissonRoute.k5_positive_covariance_nonreal_hit_example
