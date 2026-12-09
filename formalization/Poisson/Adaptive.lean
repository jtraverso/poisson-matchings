/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Mathlib

@[expose] public section
open scoped BigOperators

namespace PoissonRoute

/-- Finite-horizon composition on arbitrary finite histories. The propagated
mass is the original path weight times its accumulated test product. A budget
can depend on the current history; its decrease must cover the local log bound
on positive transitions. The terminal budget is nonnegative. -/
theorem adaptive_product_budget_initial {S : Type*} [Fintype S] (n : ℕ)
    (K Z : ℕ → S → S → ℝ) (v B L : ℕ → S → ℝ)
    (hv₀ : ∀ s, 0 ≤ v 0 s)
    (hK : ∀ i < n, ∀ s t, 0 ≤ K i s t) (hZ : ∀ i < n, ∀ s t, 0 ≤ Z i s t)
    (hnext : ∀ i < n, ∀ t, v (i+1) t = ∑ s, v i s * (K i s t * Z i s t))
    (hlocal : ∀ i < n, ∀ s, (∑ t, K i s t * Z i s t) ≤ Real.exp (L i s))
    (hbudget : ∀ i < n, ∀ s t, 0 < K i s t → L i s + B (i+1) t ≤ B i s)
    (hend : ∀ t, 0 ≤ B n t) :
    (∑ t, v n t) ≤ ∑ s, v 0 s * Real.exp (B 0 s) := by
  have hv (i : ℕ) (hi : i ≤ n) (s : S) : 0 ≤ v i s := by
    induction i generalizing s with
    | zero => exact hv₀ s
    | succ i ih =>
      have hlt : i < n := hi
      rw [hnext i hlt]
      exact Finset.sum_nonneg fun t _ =>
        mul_nonneg (ih hlt.le t) (mul_nonneg (hK i hlt t s) (hZ i hlt t s))
  let U := fun i => ∑ s, v i s * Real.exp (B i s)
  have step (i : ℕ) (hi : i < n) : U (i+1) ≤ U i := by
    have row (s : S) :
        (∑ t, (K i s t * Z i s t) * Real.exp (B (i+1) t)) ≤ Real.exp (B i s) := by
      calc
        _ ≤ ∑ t, (K i s t * Z i s t) * Real.exp (B i s - L i s) := by
          apply Finset.sum_le_sum
          intro t _
          by_cases h : K i s t = 0
          · simp [h]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hK i hi s t) (hZ i hi s t))
          apply Real.exp_le_exp.mpr
          linarith only [hbudget i hi s t (lt_of_le_of_ne (hK i hi s t) (Ne.symm h))]
        _ ≤ Real.exp (L i s) * Real.exp (B i s - L i s) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hlocal i hi s) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    unfold U
    simp_rw [hnext i hi, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro s _
    simpa only [mul_assoc,Finset.mul_sum] using mul_le_mul_of_nonneg_left (row s) (hv i hi.le s)
  have all_steps : ∀ i, i ≤ n → U i ≤ U 0 := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih => intro h; exact (step i h).trans (ih (Nat.le_of_succ_le h))
  exact (Finset.sum_le_sum (fun t _ => le_mul_of_one_le_right (hv n le_rfl t)
    (Real.one_le_exp (hend t)))).trans (all_steps n le_rfl)

/-- Compatibility form with nonnegativity specified at every time. -/
theorem adaptive_product_budget {S : Type*} [Fintype S] (n : ℕ)
    (K Z : ℕ → S → S → ℝ) (v B L : ℕ → S → ℝ)
    (hv : ∀ i s, 0 ≤ v i s)
    (hK : ∀ i < n, ∀ s t, 0 ≤ K i s t) (hZ : ∀ i < n, ∀ s t, 0 ≤ Z i s t)
    (hnext : ∀ i < n, ∀ t, v (i+1) t = ∑ s, v i s * (K i s t * Z i s t))
    (hlocal : ∀ i < n, ∀ s, (∑ t, K i s t * Z i s t) ≤ Real.exp (L i s))
    (hbudget : ∀ i < n, ∀ s t, 0 < K i s t → L i s + B (i+1) t ≤ B i s)
    (hend : ∀ t, 0 ≤ B n t) :
    (∑ t, v n t) ≤ ∑ s, v 0 s * Real.exp (B 0 s) :=
  adaptive_product_budget_initial n K Z v B L (hv 0) hK hZ hnext hlocal hbudget hend

end PoissonRoute
