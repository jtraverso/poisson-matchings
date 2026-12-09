/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.Analytic

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

/-- A finite sequence of nonnegative weights bounded by `b` smooths the
inverse square-root singularity with norm at most twice the square root
of `b` times its total mass. -/
theorem sqrt_weight_smoothing (w : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hw : ∀ j, 0 ≤ w j) (hcap : ∀ j, w j ≤ b) (n : ℕ) :
    ∑ j ∈ Finset.range n, w j / Real.sqrt ((j:ℝ)+1) ≤
      2*Real.sqrt b*Real.sqrt (∑ j ∈ Finset.range n, w j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S : ℝ := ∑ j ∈ Finset.range n, w j
    have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => hw j)
    have hT : 0 ≤ S + w n := add_nonneg hS (hw n)
    have hSle : S ≤ n*b := by
      calc
        S ≤ ∑ _j ∈ Finset.range n, b := Finset.sum_le_sum (fun j _ => hcap j)
        _ = _ := by simp
    have hnb : S + w n ≤ b*((n:ℝ)+1) := by nlinarith [hcap n]
    have hroot : Real.sqrt (S+w n) ≤ Real.sqrt b * Real.sqrt ((n:ℝ)+1) := by
      rw [← Real.sqrt_mul hb]
      exact Real.sqrt_le_sqrt hnb
    have hmono : Real.sqrt S ≤ Real.sqrt (S+w n) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (hw n))
    have hden : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
    have hstep : w n / Real.sqrt ((n:ℝ)+1) ≤ 2*Real.sqrt b*
        (Real.sqrt (S+w n) - Real.sqrt S) := by
      apply (div_le_iff₀ hden).2
      calc
        w n = (Real.sqrt (S+w n)+Real.sqrt S)*(Real.sqrt (S+w n)-Real.sqrt S) := by
          nlinarith [Real.sq_sqrt hS,Real.sq_sqrt hT]
        _ ≤ (2*Real.sqrt b*Real.sqrt ((n:ℝ)+1))*(Real.sqrt (S+w n)-Real.sqrt S) := by
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hmono)
          linarith
        _ = _ := by ring
    simp only [Finset.sum_range_succ]
    change _ ≤ 2*Real.sqrt b*Real.sqrt (S+w n)
    change _ ≤ 2*Real.sqrt b*Real.sqrt S at ih
    linarith

/-- Smoothing at the right endpoint of an arbitrary subset of the degrees.
Both the atom bound and the total mass bound are needed only on that set. -/
theorem sqrt_weight_window {r : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.range (r+1))
    (w : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hcap : ∀ j ∈ s, w j ≤ b)
    (hm : ∑ j ∈ s, w j ≤ 1) :
    ∑ j ∈ s, w j / Real.sqrt ((r:ℝ)-j+1) ≤ 2*Real.sqrt b := by
  classical
  let W := fun j : ℕ => if j ∈ s then w j else 0
  have hW (j : ℕ) : 0 ≤ W j := by
    by_cases h : j ∈ s
    · simpa [W,h] using hw j h
    · simp [W,h]
  have hcW (j : ℕ) : W j ≤ b := by
    by_cases h : j ∈ s
    · simpa [W,h] using hcap j h
    · simpa [W,h] using hb
  have ext (v : ℕ → ℝ) :
      ∑ j ∈ s, w j*v j = ∑ j ∈ Finset.range (r+1), W j*v j := by
    calc
      _ = ∑ j ∈ s, W j*v j := Finset.sum_congr rfl (fun i hi => by simp [W,hi])
      _ = _ := Finset.sum_subset hs (fun i _ hi => by simp [W,hi])
  have refl (v : ℕ → ℝ) :
      ∑ j ∈ Finset.range (r+1), v (r-j) = ∑ j ∈ Finset.range (r+1), v j := by
    simpa using Finset.sum_range_reflect v (r+1)
  have htot : ∑ j ∈ Finset.range (r+1), W (r-j) ≤ 1 := by
    rw [refl W]
    have e : ∑ j ∈ s, w j = ∑ j ∈ Finset.range (r+1), W j := by simpa using ext (fun _ => 1)
    exact e ▸ hm
  calc
    _ = ∑ j ∈ Finset.range (r+1), W j / Real.sqrt ((r:ℝ)-j+1) := by
      simpa [div_eq_mul_inv] using ext (fun j => (Real.sqrt ((r:ℝ)-j+1))⁻¹)
    _ = ∑ k ∈ Finset.range (r+1), W (r-k)/Real.sqrt ((k:ℝ)+1) := by
      rw [← refl (fun j => W j / Real.sqrt ((r:ℝ)-j+1))]
      apply Finset.sum_congr rfl
      intro k hk
      have hkr : k ≤ r := by simpa using hk
      simp [Nat.cast_sub hkr]
    _ ≤ 2*Real.sqrt b*Real.sqrt (∑ j ∈ Finset.range (r+1), W (r-j)) :=
      sqrt_weight_smoothing _ hb (fun j => hW (r-j)) (fun j => hcW (r-j)) _
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by simpa using Real.sqrt_le_sqrt htot)

/-- If coefficients are initially nonpositive and then nonnegative, a
nonpositive weighted sum at activity `u` remains nonpositive below `u`.
The cutoff `k = n` includes the case of entirely nonpositive coefficients. -/
theorem single_crossing_power_sum (a : ℕ → ℝ) (n k : ℕ) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 < u) (htu : t ≤ u)
    (hlo : ∀ j < n, j < k → a j ≤ 0)
    (hhi : ∀ j < n, k ≤ j → 0 ≤ a j)
    (hsum : ∑ j ∈ Finset.range n, a j*u^j ≤ 0) :
    ∑ j ∈ Finset.range n, a j*t^j ≤ 0 := by
  let q := t/u
  have hq : 0 ≤ q := div_nonneg ht hu.le
  have hq1 : q ≤ 1 := (div_le_one hu).mpr htu
  have hqu : t = q*u := (div_mul_cancel₀ t hu.ne').symm
  calc
    ∑ j ∈ Finset.range n, a j*t^j ≤
        ∑ j ∈ Finset.range n, q^k*(a j*u^j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [hqu, mul_pow]
      by_cases h : j < k
      · have hc := mul_le_mul_of_nonpos_right (pow_le_pow_of_le_one hq hq1 h.le)
            (mul_nonpos_of_nonpos_of_nonneg (hlo j hj' h) (pow_nonneg hu.le j))
        linarith only [show a j*(q^j*u^j) = q^j*(a j*u^j) by ring, hc]
      · have hc := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1 (not_lt.mp h))
            (mul_nonneg (hhi j hj' (not_lt.mp h)) (pow_nonneg hu.le j))
        linarith only [show a j*(q^j*u^j) = q^j*(a j*u^j) by ring, hc]
    _ = q^k * ∑ j ∈ Finset.range n, a j*u^j := (Finset.mul_sum ..).symm
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq k) hsum

end PoissonRoute
