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

private theorem binomial_hits_add (x y r : ℕ) :
    ((x+y).choose r : ℝ) = ∑ k ∈ Finset.range (r+1), (x.choose k : ℝ)*(y.choose (r-k):ℝ) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rfl

private theorem poisson_coefficient_convolution (a b : ℝ) (r : ℕ) :
    (∑ k ∈ Finset.range (r+1), (a^k/(k.factorial:ℝ))*(b^(r-k)/((r-k).factorial:ℝ))) =
      (a+b)^r/(r.factorial:ℝ) := by
  rw [add_pow,Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hk)
  have h' : (r.choose k:ℝ)*(k.factorial:ℝ)*((r-k).factorial:ℝ) = r.factorial := by exact_mod_cast h
  have hc : (r.choose k:ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (Finset.mem_range_succ_iff.mp hk))
  rw [← h']
  field_simp

/-- Conditional factorial-moment composition. The second law and its count
may depend on the entire first observation. The bounds are only needed up to
the requested order, and the zeroth-order inequalities cover normalization. -/
theorem conditional_factorial_budget {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (v : I → J → ℝ) (X : I → ℕ) (Y : I → J → ℕ)
    (A B : ℝ) (r : ℕ) (hw : ∀ i, 0 ≤ w i) (hAB : A ≤ B)
    (hX : ∀ k ≤ r, (∑ i, w i * ((X i).choose k : ℝ)) ≤ A^k/(k.factorial:ℝ))
    (hY : ∀ i k, k ≤ r →
      (∑ j, v i j * ((Y i j).choose k : ℝ)) ≤ (B-A)^k/(k.factorial:ℝ)) :
    (∑ i, w i * ∑ j, v i j * ((X i + Y i j).choose r : ℝ)) ≤ B^r/(r.factorial:ℝ) := by
  have row (i : I) : (∑ j, v i j * ((X i + Y i j).choose r : ℝ)) ≤
      ∑ k ∈ Finset.range (r+1), ((X i).choose k:ℝ)*((B-A)^(r-k)/((r-k).factorial:ℝ)) := by
    simp_rw [binomial_hits_add,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    calc
      _ = ((X i).choose k:ℝ) * ∑ j, v i j*((Y i j).choose (r-k):ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hY i _ (Nat.sub_le _ _)) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i, w i * ∑ k ∈ Finset.range (r+1),
        ((X i).choose k:ℝ)*((B-A)^(r-k)/((r-k).factorial:ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (hw i)
    _ = ∑ k ∈ Finset.range (r+1), (∑ i, w i * ((X i).choose k:ℝ)) *
        ((B-A)^(r-k)/((r-k).factorial:ℝ)) := by
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    _ ≤ ∑ k ∈ Finset.range (r+1), (A^k/(k.factorial:ℝ))*((B-A)^(r-k)/((r-k).factorial:ℝ)) := by
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hX k (Finset.mem_range_succ_iff.mp hk)) ?_
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr hAB) _) (Nat.cast_nonneg _)
    _ = _ := by rw [poisson_coefficient_convolution,add_sub_cancel]


/-- Finite-horizon factorial domination under a predictable remaining budget.
The tail law V,N is allowed to vary with time and history. Its one-step
identity is the ordinary conditional expectation of the factorial test of
the sum of the current count and the tail count. Only positive transitions
consume budget. A fixed R restricts every input to the orders actually used. -/
theorem adaptive_factorial_budget {S Ω : Type*} [Fintype S] [Fintype Ω]
    (n R : ℕ) (K : ℕ → S → S → ℝ) (X : ℕ → S → S → ℕ)
    (V : ℕ → S → Ω → ℝ) (N : ℕ → S → Ω → ℕ) (A B : ℕ → S → ℝ)
    (hK : ∀ i < n, ∀ s t, 0 ≤ K i s t)
    (hB : ∀ i ≤ n, ∀ s, 0 ≤ B i s)
    (hbudget : ∀ i < n, ∀ s t, 0 < K i s t → B (i+1) t ≤ B i s - A i s)
    (hX : ∀ i < n, ∀ s k, k ≤ R →
      (∑ t, K i s t * ((X i s t).choose k : ℝ)) ≤ (A i s)^k/(k.factorial:ℝ))
    (hnext : ∀ i < n, ∀ s k, k ≤ R →
      (∑ ω, V i s ω * ((N i s ω).choose k : ℝ)) =
        ∑ t, K i s t * ∑ ω, V (i+1) t ω * ((X i s t + N (i+1) t ω).choose k : ℝ))
    (hend : ∀ s k, k ≤ R → (∑ ω, V n s ω * ((N n s ω).choose k : ℝ)) ≤
      (B n s)^k/(k.factorial:ℝ)) :
    ∀ i ≤ n, ∀ s k, k ≤ R →
      (∑ ω, V i s ω * ((N i s ω).choose k : ℝ)) ≤ (B i s)^k/(k.factorial:ℝ) := by
  classical
  have back : ∀ d i : ℕ, i+d=n → ∀ s k, k ≤ R →
      (∑ ω, V i s ω * ((N i s ω).choose k : ℝ)) ≤ (B i s)^k/(k.factorial:ℝ) := by
    intro d
    induction d with
    | zero =>
        intro i hi
        simp only [Nat.add_zero] at hi
        subst i
        exact hend
    | succ d ih =>
        intro i hi s k hk
        have hin : i < n := by omega
        by_cases loc : A i s ≤ B i s
        swap
        · have hz (t : S) : K i s t = 0 := by
            by_contra h
            have hp := lt_of_le_of_ne (hK i hin s t) (Ne.symm h)
            exact loc (by linarith only [hB (i+1) (by omega) t, hbudget i hin s t hp])
          rw [hnext i hin s k hk]
          simp only [hz,zero_mul,Finset.sum_const_zero]
          exact div_nonneg (pow_nonneg (hB i hin.le s) _) (Nat.cast_nonneg _)
        have htail := ih (i+1) (by omega)
        let v := fun t ω => if 0 < K i s t then V (i+1) t ω else 0
        have hf (t : S) (j : ℕ) (hj : j ≤ k) :
            (∑ ω, v t ω * ((N (i+1) t ω).choose j : ℝ)) ≤
            (B i s-A i s)^j/(j.factorial:ℝ) := by
          by_cases h : 0 < K i s t
          · simp only [v,ite_eq_left h]
            exact (htail t j (hj.trans hk)).trans (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (hB _ (by omega) t) (hbudget i hin s t h) j) (Nat.cast_nonneg _))
          · simp only [v,ite_eq_right h,zero_mul,Finset.sum_const_zero]
            exact div_nonneg (pow_nonneg (sub_nonneg.mpr loc) _) (Nat.cast_nonneg _)
        rw [hnext i hin s k hk]
        calc
          _ = ∑ t, K i s t * ∑ ω, v t ω * ((X i s t + N (i+1) t ω).choose k : ℝ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases h : 0 < K i s t
            · simp [v,h]
            · have hz := le_antisymm (le_of_not_gt h) (hK i hin s t)
              simp [hz]
          _ ≤ _ := conditional_factorial_budget (K i s) v (X i s) (N (i+1)) (A i s) (B i s) k
            (hK i hin s) loc (fun j hj => hX i hin s j (hj.trans hk)) hf
  exact fun i hi => back (n-i) i (by omega)

end PoissonRoute
