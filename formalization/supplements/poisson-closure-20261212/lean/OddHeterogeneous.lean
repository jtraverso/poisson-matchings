module
public import Poisson.Odd

@[expose] public section

open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

/-- The heterogeneous weighted exponential conclusion of Corollary 2.3,
for the same explicit law, normalization and exact marginals. -/
theorem odd_exact_rounding_exponential {m : ℕ} (hm : 2 ≤ m)
    (dummy : Fin m × Fin 2) (H : Finset (Block m 2))
    (havoid : ∀ e ∈ H, dummy ∉ e.val) (z : Block m 2 → ℝ)
    (hz : ∀ e, 0 ≤ z e)
    (hzcap : ∀ e ∈ H, z e ≤ 1 / blockProfile 2 m 0) :
    let p := 1 / blockProfile 2 m 0
    let q := fun e => if e ∈ H then z e / p else 0
    let S := oddObserved H
    (∀ σ T, 0 ≤ rowWeight σ * retentionWeight q (S σ) T) ∧
    (∑ σ, rowWeight σ * ∑ T ∈ (S σ).powerset, retentionWeight q (S σ) T) = 1 ∧
    (∀ e, (∑ σ, rowWeight σ * ∑ T ∈ (S σ).powerset,
      retentionWeight q (S σ) T * (if e ∈ T then (1 : ℝ) else 0)) =
        if e ∈ H then z e else 0) ∧
    (∑ σ, rowWeight σ * ∑ T ∈ (S σ).powerset,
      retentionWeight q (S σ) T * (T.card : ℝ)) = ∑ e ∈ H, z e ∧
    (∀ v : Block m 2 → ℝ, (∀ e, 0 ≤ v e) → (∀ e, v e ≤ 1) →
      ∀ l : ℝ, 0 ≤ l →
      (∑ σ, rowWeight σ * ∑ T ∈ (S σ).powerset,
        retentionWeight q (S σ) T * Real.exp (l * ∑ e ∈ T, v e)) ≤
          Real.exp ((∑ e ∈ H, z e * v e) * (Real.exp l - 1))) := by
  classical
  obtain ⟨hw, hn, he, hm', hp⟩ := odd_exact_rounding hm dummy H havoid z hz hzcap
  refine ⟨hw, hn, he, hm', ?_⟩
  intro v hv₀ hv₁ l hl
  have ha (e : Block m 2) : 0 ≤ Real.exp (l * v e) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hl (hv₀ e)))
  have hed (e : Block m 2) :
      Real.exp (l * v e) - 1 ≤ v e * (Real.exp l - 1) := by
    have hh := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ l)
      (sub_nonneg.mpr (hv₁ e)) (hv₀ e) (show (1-v e)+v e=1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hh
    rw [mul_comm l]
    linarith
  have hbound : (∑ e ∈ H, z e * (Real.exp (l * v e) - 1)) ≤
      (∑ e ∈ H, z e * v e) * (Real.exp l - 1) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hed e) (hz e)
  have hp' := (hp (fun e => Real.exp (l * v e) - 1) ha).trans
    (Real.exp_le_exp.mpr hbound)
  have hprod (T : Finset (Block m 2)) :
      (∏ e ∈ T, (1 + (Real.exp (l * v e) - 1))) =
        Real.exp (l * ∑ e ∈ T, v e) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro e _
    ring
  simpa only [hprod] using hp'

end PoissonRoute

#print axioms PoissonRoute.odd_exact_rounding_exponential
