/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

/-- Real mass of the Poisson atom at a nonnegative integer. -/
noncomputable def poissonWeight (s : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-s) * s ^ j / j.factorial

theorem poissonWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    0 ≤ poissonWeight s j := by unfold poissonWeight; positivity

theorem poissonWeight_hasSum {s : ℝ} (hs : 0 ≤ s) : HasSum (poissonWeight s) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure ⟨s, hs⟩

theorem poissonWeight_sum_le {s : ℝ} (hs : 0 ≤ s) (S : Finset ℕ) :
    ∑ j ∈ S, poissonWeight s j ≤ 1 :=
  sum_le_hasSum S (fun j _ => poissonWeight_nonneg hs j) (poissonWeight_hasSum hs)

/-- The elementary Stirling bound controls each Poisson atom uniformly in
the parameter. -/
theorem poisson_atom_le_inv_sqrt {j : ℕ} (hj : 0 < j) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u)*u^j/j.factorial ≤ 1/Real.sqrt (2*Real.pi*j) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hroot : 0 < Real.sqrt (2*Real.pi*j) := by positivity
  have hbase : u/(j:ℝ) ≤ Real.exp (u/j-1) := by
    linarith [Real.add_one_le_exp (u/j-1)]
  have hpower := pow_le_pow_left₀ (div_nonneg hu hj'.le) hbase j
  rw [div_pow, ← Real.exp_nat_mul] at hpower
  have harg : (j:ℝ)*(u/j-1) = u-j := by field_simp
  rw [harg] at hpower
  have hratio := (div_le_iff₀ (pow_pos hj' j)).mp hpower
  have hloc : Real.exp (-u)*u^j ≤ ((j:ℝ)/Real.exp 1)^j := by
    calc
      Real.exp (-u)*u^j ≤ Real.exp (-u)*(Real.exp (u-j)*(j:ℝ)^j) :=
        mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
      _ = Real.exp (-(j:ℝ))*(j:ℝ)^j := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf
      _ = _ := by
        rw [Real.exp_neg, div_pow, ← Real.exp_nat_mul]
        simp [div_eq_mul_inv,mul_comm]
  have htail := (mul_le_mul_of_nonneg_left hloc hroot.le).trans (Stirling.le_factorial_stirling j)
  apply (div_le_div_iff₀ (by positivity) hroot).mpr
  linarith only [htail, mul_comm (Real.sqrt (2*Real.pi*j)) (Real.exp (-u)*u^j)]

/-- Uniform atom bound throughout the upper window. -/
theorem poissonWeight_atom_le {s : ℝ} {r j : ℕ} (hr : 512 ≤ r)
    (hj : 3*r ≤ 4*j) (hs : 0 ≤ s) :
    poissonWeight s j ≤ 1 / (2 * Real.sqrt r) := by
  have hR : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hJ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hw : (3:ℝ)*r ≤ 4*j := by exact_mod_cast hj
  have hroot : 2 * Real.sqrt r ≤ Real.sqrt (2*Real.pi*j) := by
    have h₁ := Real.sq_sqrt (le_of_lt hR)
    have h₂ := Real.sq_sqrt (show 0 ≤ 2*Real.pi*j by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hJ.le,
      Real.sqrt_nonneg (2*Real.pi*j), Real.sqrt_nonneg (r:ℝ)]
  exact (poisson_atom_le_inv_sqrt (by omega) hs).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity) hroot)

private theorem poissonWeight_succ (s : ℝ) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * poissonWeight s (j + 1) = s * poissonWeight s j := by
  simp only [poissonWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hj : (j:ℝ) + 1 ≠ 0 := by positivity
  have hf : (j.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem poissonWeight_mean {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun j : ℕ => (j:ℝ) * poissonWeight s j) s := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  simpa only [mul_one] using ((poissonWeight_hasSum hs).mul_left s).congr_fun
    (poissonWeight_succ s)

private theorem poissonWeight_factorial_second {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun j : ℕ => ((j:ℝ)-1) * ((j:ℝ)*poissonWeight s j)) (s*s) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  apply ((poissonWeight_mean hs).mul_left s).congr_fun
  intro j
  rw [poissonWeight_succ]
  push_cast
  ring

/-- The squared deviation has mean equal to the Poisson parameter. -/
theorem poissonWeight_variance {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun j : ℕ => ((j:ℝ)-s)^2 * poissonWeight s j) s := by
  have hv := ((poissonWeight_factorial_second hs).add
    ((poissonWeight_mean hs).mul_left (1-2*s))).add ((poissonWeight_hasSum hs).mul_left (s^2))
  convert! hv using 1
  · funext j
    ring
  · ring

private theorem poissonWeight_chebyshev_finite {s c : ℝ} (hs : 0 ≤ s) (S : Finset ℕ)
    (hd : ∀ j ∈ S, c^2 ≤ ((j:ℝ)-s)^2) :
    c^2 * (∑ j ∈ S, poissonWeight s j) ≤ s := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ S, ((j:ℝ)-s)^2 * poissonWeight s j := Finset.sum_le_sum
      (fun j hj => mul_le_mul_of_nonneg_right (hd j hj) (poissonWeight_nonneg hs j))
    _ ≤ _ := sum_le_hasSum S (fun j _ => mul_nonneg (sq_nonneg _) (poissonWeight_nonneg hs j))
        (poissonWeight_variance hs)

/-- A finite window contains all but the variance-controlled mass outside it. -/
theorem poissonWeight_chebyshev_complement {s c : ℝ} (hs : 0 ≤ s) (S : Finset ℕ)
    (hd : ∀ j ∉ S, c^2 ≤ ((j:ℝ)-s)^2) :
    c^2 ≤ c^2 * (∑ j ∈ S, poissonWeight s j) + s := by
  classical
  let f (j : ℕ) : ℝ := if j ∈ S then poissonWeight s j else 0
  have hf : HasSum f (∑ j ∈ S, poissonWeight s j) := by
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ)
      (f:=f) (s:=S) (fun j hj => by simp [f,hj])
    have he : (∑ j ∈ S, f j) = ∑ j ∈ S, poissonWeight s j :=
      Finset.sum_congr rfl (fun j hj => by simp [f,hj])
    rwa [he] at h
  have hp (j : ℕ) : c^2 * poissonWeight s j ≤
      c^2 * f j + ((j:ℝ)-s)^2 * poissonWeight s j := by
    by_cases hj : j ∈ S
    · simp only [f,ite_true,hj,le_add_iff_nonneg_right]
      exact mul_nonneg (sq_nonneg _) (poissonWeight_nonneg hs j)
    · simp only [f,ite_false,hj,mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right (hd j hj) (poissonWeight_nonneg hs j)
  simpa using hasSum_le hp ((poissonWeight_hasSum hs).mul_left (c^2))
       ((hf.mul_left (c^2)).add (poissonWeight_variance hs))

/-- For every larger parameter the mass below three quarters of the rank is at most one eighth. -/
theorem poissonWeight_left_tail {r : ℕ} (hr : 512 ≤ r) {s : ℝ} (hs : 7*(r:ℝ)/8 ≤ s) :
    (∑ j ∈ (Finset.range (r+1)).filter (fun j => 4*j < 3*r), poissonWeight s j) ≤ 1/8 := by
  have hR : (512:ℝ) ≤ r := by exact_mod_cast hr
  let c := s-3*(r:ℝ)/4
  have hc : 64 ≤ c := by dsimp [c]; linarith
  have hc' : s ≤ 7*c := by dsimp [c]; linarith
  have hvar : 8*s ≤ c^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ c) (by linarith : 0 ≤ c-56)]
  let S := (Finset.range (r+1)).filter (fun j => 4*j < 3*r)
  have h := poissonWeight_chebyshev_finite (by linarith : 0 ≤ s) S (c:=c) (by
    intro j hj
    have hj' : (4:ℝ)*j < 3*r := by exact_mod_cast (Finset.mem_filter.mp hj).2
    have hh : c ≤ s-j := by dsimp [c]; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ (s-j)+c)])
  have hcc : 0 < c^2 := sq_pos_of_pos (by linarith)
  change (∑ j ∈ S, poissonWeight s j) ≤ 1/8
  apply (le_of_mul_le_mul_left (a:=c^2) _ hcc)
  linarith

/-- At parameter seven eighths of the rank, the upper window contains at least seven eighths of the mass. -/
theorem poissonWeight_window {r : ℕ} (hr : 512 ≤ r) :
    7/8 ≤ ∑ j ∈ (Finset.range (r+1)).filter (fun j => 3*r ≤ 4*j),
      poissonWeight (7*(r:ℝ)/8) j := by
  have hR : (512:ℝ) ≤ r := by exact_mod_cast hr
  let s := 7*(r:ℝ)/8
  let c := (r:ℝ)/8
  have hc : 64 ≤ c := by dsimp [c]; linarith
  have hs : s = 7*c := by dsimp [s,c]; ring
  have hvar : 8*s ≤ c^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ c) (by linarith : 0 ≤ c-56)]
  let S := (Finset.range (r+1)).filter (fun j => 3*r ≤ 4*j)
  have h := poissonWeight_chebyshev_complement (by linarith : 0 ≤ s) S (c:=c) (by
    intro j hj
    by_cases hjr : j ≤ r
    · have hlow : 4*j < 3*r := by
        by_contra! h'
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h'⟩)
      have hw : 4*(j:ℝ) < 3*r := by exact_mod_cast hlow
      have hh : c ≤ s-j := by dsimp [c,s]; linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ (s-j)+c)]
    · have hhi : (r:ℝ) < j := by exact_mod_cast (lt_of_not_ge hjr)
      have hh : c ≤ (j:ℝ)-s := by dsimp [c,s]; linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ (j-s)+c)])
  have hcc : 0 < c^2 := sq_pos_of_pos (by linarith)
  change 7/8 ≤ ∑ j ∈ S, poissonWeight s j
  apply (le_of_mul_le_mul_left (a:=c^2) _ hcc)
  linarith

/-- Poissonization of a finite exponential generating function. -/
theorem poissonWeight_polynomial (a : ℕ → ℝ) {p : ℝ} (hp : p ≠ 0) (t : ℝ) (S : Finset ℕ) :
    Real.exp (-(p*t)) * (∑ j ∈ S, a j * t^j / j.factorial) =
      ∑ j ∈ S, poissonWeight (p*t) j * (a j / p^j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [poissonWeight,mul_pow]
  field_simp

end PoissonRoute
