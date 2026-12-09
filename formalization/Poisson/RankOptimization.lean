/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Poisson.Rank

@[expose] public section

namespace PoissonRoute

/-- Over 3m vertices the triple-block model has threshold exactly floor(m/2). -/
theorem triple_blocks_half_iff {m : ℕ} (hm : 2 ≤ m) (H : Finset (Block m 3)) :
    PoissonOn rowWeight rowSample H (1 / blockProfile 3 m 0) ↔
      disjointRank blockDisjoint H ≤ m/2 := by
  rw [equipartition_poisson_rank_iff (by decide) hm]
  let s := disjointRank blockDisjoint H
  have h0 : blockProfile 3 m 0 = (3*(m:ℝ)-1)*(3*(m:ℝ)-2)/2 := by
    simp only [blockProfile, Nat.mul_zero, Nat.sub_zero, show 3-1=2 by decide, Nat.cast_choose_two]
    rw [Nat.cast_sub (by omega : 1 ≤ 3*m)]
    push_cast
    ring
  have h1 : blockProfile 3 m 1 = (3*(m:ℝ)-4)*(3*(m:ℝ)-5)/2 := by
    simp only [blockProfile, Nat.mul_one, show 3-1=2 by decide, Nat.cast_choose_two]
    rw [Nat.cast_sub (by omega : 3 ≤ 3*m-1), Nat.cast_sub (by omega : 1 ≤ 3*m)]
    push_cast
    ring
  rw [h0,h1]
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · intro h
    by_contra! bad
    have hi : m+1 ≤ 2*s := by omega
    have hi' : (m:ℝ)+1 ≤ 2*s := by exact_mod_cast hi
    have hh := mul_le_mul_of_nonneg_right hi' (show 0 ≤ (m:ℝ)-1 by linarith)
    change ((s:ℝ)-1)*_ ≤ (s:ℝ)*_ at h
    nlinarith only [hh,h,hm']
  · intro h
    have hi : 2*s ≤ m := by omega
    have hi' : 2*(s:ℝ) ≤ m := by exact_mod_cast hi
    have hh := mul_le_mul_of_nonneg_right hi' (show 0 ≤ (m:ℝ)-1 by linarith)
    change ((s:ℝ)-1)*_ ≤ (s:ℝ)*_
    nlinarith only [hh]

/-- For four transversal classes the exact threshold is floor((n+1)/3). -/
theorem four_classes_thirds_iff {n : ℕ} (hn : 2 ≤ n) (H : Finset (TranEdge n 3)) :
    PoissonOn (transLaw n 3) transMatching H (1 / (n:ℝ)^3) ↔
      disjointRank transDisjoint H ≤ (n+1)/3 := by
  rw [transversal_poisson_rank_iff (by omega : 0 < n),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  let s := disjointRank transDisjoint H
  change ((s:ℝ)-1)*(n:ℝ)^3 ≤ (s:ℝ)*((n:ℝ)-1)^3 ↔ s ≤ (n+1)/3
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 0 ≤ 3*(n:ℝ)^2-3*n+1 := by
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (show 0 ≤ (n:ℝ)-1 by linarith)]
  constructor
  · intro h
    by_contra! bad
    have hi : n+2 ≤ 3*s := by omega
    have hi' : (n:ℝ)+2 ≤ 3*s := by exact_mod_cast hi
    have hmul := mul_le_mul_of_nonneg_right hi' hh
    have hs : 0 < (3*(n:ℝ)-2)*((n:ℝ)-1) := mul_pos (by linarith) (by linarith)
    nlinarith only [hmul,hs,h]
  · intro h
    have hi : 3*s ≤ n+1 := by omega
    have hi' : 3*(s:ℝ) ≤ n+1 := by exact_mod_cast hi
    have hmul := mul_le_mul_of_nonneg_right hi' hh
    nlinarith only [hmul,hn']

private theorem normalized_transversal_iff {n d : ℕ} (hn : 0 < n) (H : Finset (TranEdge n d)) :
    PoissonOn (transLaw n d) transMatching H (1 / (n:ℝ)^d) ↔
      (disjointRank transDisjoint H : ℝ)-1 ≤
        (disjointRank transDisjoint H : ℝ) * (((n:ℝ)-1)/n)^d := by
  rw [transversal_poisson_rank_iff hn,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,
    div_pow,mul_div_assoc',le_div_iff₀ (pow_pos (by exact_mod_cast hn) d)]

/-- A two-sided linear estimate for every power of the one-step survival probability. -/
private theorem survival_power_bounds {x : ℝ} (hx : 1 ≤ x) (d : ℕ) :
    x - d ≤ x * ((x-1)/x)^d ∧
    (x + d - 1) * ((x-1)/x)^d ≤ x-1 := by
  have hx0 : 0 < x := by linarith
  let p := (x-1)/x
  have hp : 0 ≤ p := div_nonneg (by linarith) hx0.le
  have h1 : p ≤ 1 := (div_le_one hx0).mpr (by linarith)
  have hxp : x*p = x-1 := by dsimp [p]; field_simp
  change x-d ≤ x*p^d ∧ (x+d-1)*p^d ≤ x-1
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : (x+d)*p ≤ x+d-1 := by
      nlinarith only [hxp, mul_le_mul_of_nonneg_left h1 (show 0 ≤ (d:ℝ) by positivity)]
    simp only [Nat.cast_succ,pow_succ]
    constructor
    · have hlow := mul_le_mul_of_nonneg_right ih.1 hp
      have hdp := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (d:ℝ) by positivity)
      nlinarith only [hlow, hxp, hdp]
    · nlinarith only [mul_le_mul_of_nonneg_right hstep (pow_nonneg hp d), ih.2]

/-- Rank at most floor(n/d) is always sufficient. Domination forces rank at most
ceil(n/d). These two adjacent integers are the only possible thresholds for d>0. -/
theorem transversal_rank_sandwich {n d : ℕ} (hn : 0 < n) (H : Finset (TranEdge n d)) :
    (d * disjointRank transDisjoint H ≤ n →
      PoissonOn (transLaw n d) transMatching H (1 / (n:ℝ)^d)) ∧
    (PoissonOn (transLaw n d) transMatching H (1 / (n:ℝ)^d) →
      d * disjointRank transDisjoint H ≤ n+d-1) := by
  rw [normalized_transversal_iff hn]
  let s := disjointRank transDisjoint H
  let p := ((n:ℝ)-1)/n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (0:ℝ) ≤ s := by positivity
  have hd : (0:ℝ) ≤ d := by positivity
  obtain ⟨hl,hu⟩ := survival_power_bounds hn' d
  change (n:ℝ)-d ≤ n*p^d at hl
  change ((n:ℝ)+d-1)*p^d ≤ n-1 at hu
  change (d*s ≤ n → (s:ℝ)-1 ≤ s*p^d) ∧ ((s:ℝ)-1 ≤ s*p^d → d*s ≤ n+d-1)
  constructor
  · intro h
    have h' : (d:ℝ)*s ≤ n := by exact_mod_cast h
    apply le_of_mul_le_mul_left (a := (n:ℝ)) _ (by linarith : (0:ℝ) < n)
    nlinarith only [mul_le_mul_of_nonneg_left hl hs, h']
  · intro h
    have ha := mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)+d-1 by linarith)
    have hb := mul_le_mul_of_nonneg_left hu hs
    have hc : (d:ℝ)*s+1 ≤ n+d := by nlinarith only [ha,hb]
    have hc' : d*s+1 ≤ n+d := by exact_mod_cast hc
    omega

/-- In the divisible regime no rounding test remains. -/
theorem transversal_divisible_iff {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : d ∣ n)
    (H : Finset (TranEdge n d)) :
    PoissonOn (transLaw n d) transMatching H (1 / (n:ℝ)^d) ↔
      disjointRank transDisjoint H ≤ n/d := by
  rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm (disjointRank transDisjoint H)]
  obtain ⟨hsuff,hnec⟩ := transversal_rank_sandwich hn H
  refine ⟨fun h => ?_, hsuff⟩
  have hbound := hnec h
  obtain ⟨k,rfl⟩ := hm
  by_contra! hbad
  have hh : k < disjointRank transDisjoint H := by
    by_contra! hn
    exact (not_lt_of_ge (Nat.mul_le_mul_left d hn)) hbad
  have hmul := Nat.mul_le_mul_left d (show k+1 ≤ disjointRank transDisjoint H by omega)
  rw [Nat.mul_succ] at hmul
  omega

end PoissonRoute
