/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.LawCriterion

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

/-- The finite activity transform is the actual joint exponential transform. -/
theorem joint_exponential_test {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E) (H : Finset E) (p : ℝ)
    (hp : PoissonOn w M H p) (h : E → ℝ) (hh : ∀ e, 0 ≤ h e) :
    (∑ ω, w ω * Real.exp (∑ e ∈ H, if e ∈ M ω then h e else 0)) ≤
      Real.exp (p * ∑ e ∈ H, (Real.exp (h e)-1)) := by
  have ha (e : E) : 0 ≤ Real.exp (h e) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (hh e))
  have hz := hp (fun e => Real.exp (h e)-1) ha
  unfold transform at hz
  convert hz using 1
  apply Finset.sum_congr rfl
  intro ω _
  congr 1
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e ∈ M ω <;> simp [he]

/-- Scalar Poisson-Chernoff transform for arbitrary edge weights between zero and one. -/
theorem weighted_positive_test {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E) (H : Finset E) (p : ℝ) (hp₀ : 0 ≤ p)
    (hp : PoissonOn w M H p) (v : E → ℝ) (hv₀ : ∀ e, 0 ≤ v e)
    (hv₁ : ∀ e, v e ≤ 1) (l : ℝ) (hl : 0 ≤ l) :
    (∑ ω, w ω * Real.exp (∑ e ∈ H, if e ∈ M ω then l*v e else 0)) ≤
      Real.exp ((p * ∑ e ∈ H, v e) * (Real.exp l - 1)) := by
  have hed (e : E) : Real.exp (l * v e) - 1 ≤ v e * (Real.exp l - 1) := by
    have hh := convexOn_exp.2
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ l)
      (sub_nonneg.mpr (hv₁ e)) (hv₀ e) (show (1-v e)+v e=1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hh
    rw [mul_comm l]
    linarith
  refine (joint_exponential_test w M H p hp (fun e => l*v e)
    (fun e => mul_nonneg hl (hv₀ e))).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun e _ => hed e)) hp₀

end PoissonRoute
