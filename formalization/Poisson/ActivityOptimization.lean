/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.FinalNegative

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

private noncomputable abbrev intercept (u : ℝ) : ℝ := 1+4*u/7+6*u^2/35+4*u^3/105+u^4/105
private noncomputable abbrev decrement (u : ℝ) : ℝ := u/7+3*u^2/35+3*u^3/105+u^4/105

private theorem activity_row (u : ℝ) (hu : 0 ≤ u) (S : Finset EightBlock)
    (hS : pairCompatible blockDisjoint S) :
    intercept u-decrement u*(4-(S.card:ℝ)) ≤
      ∑ σ : EightTestPerm, rowWeight σ * (1+u)^((S ∩ rowSample σ).card) := by
  rw [eight_uniform_hitting_polynomial S hS u]
  have hs := block_rank_le (by decide : 0 < 2) S hS
  generalize hk : S.card = k at *
  interval_cases k <;>
    norm_num [intercept,decrement,blockProfile,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;>
    nlinarith only [hu,sq_nonneg u,pow_nonneg hu 3,pow_nonneg hu 4]

private theorem chord_from_endpoint (u b : ℝ) (he : Real.exp (-u/7) ≤ 1-b/7)
    (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/7) : Real.exp (-u*d) ≤ 1-b*d := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-u/7))
    (show 0 ≤ 1-7*d by linarith) (show 0 ≤ 7*d by positivity) (show 1-7*d+7*d=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
  rw [show 7*d*(-u/7) = -u*d by ring] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left he (show 0 ≤ 7*d by positivity)]

/-- Necessary mass inequality at any nonnegative activity, with the exact
per-edge exponential secant and the sharp signed fourth-degree envelope. -/
theorem eight_activity_mass_profile {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (u : ℝ) (hu : 0 ≤ u)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (1+u)^(((M i) ∩ F).card)) ≤
        Real.exp (u * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    let D := 4-∑ i, w i*((M i).card:ℝ)
    let z := 7*(1-Real.exp (-u/7))*D
    (1+4*u/7+6*u^2/35+4*u^3/105+u^4/105) -
      (u/7+3*u^2/35+3*u^3/105+u^4/105)*D ≤
      Real.exp (u*(4/7))*(1-z/7+3*z^2/280-z^3/1680+z^4/26880) := by
  let b := 7*(1-Real.exp (-u/7))
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by linarith only [hu])))
  have he : Real.exp (-u/7) ≤ 1-b/7 := by dsimp [b]; linarith
  obtain ⟨x,hx,_,hD,h⟩ := eight_activity_chord_comparison w M hw hn hM hcap
    u b (Real.exp (u*(4/7))) (intercept u) (decrement u) hb
    (chord_from_endpoint _ _ he) le_rfl (activity_row u hu) htest
  have hp := eight_negative_activity_upper x hx
  dsimp only at hp
  rw [hD] at hp
  exact h.trans (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)

private noncomputable abbrev tunedSlope : ℝ := 1814272/1000000
private noncomputable abbrev tunedCap : ℝ := 3320117/1000000

private theorem tuned_endpoints :
    Real.exp (-(21/10:ℝ)/7) ≤ 1-tunedSlope/7 ∧ Real.exp ((21/10:ℝ)*(4/7)) ≤ tunedCap := by
  constructor
  · rw [show (-(21/10):ℝ)/7 = -(3/10) by norm_num, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    have he := Real.sum_le_exp_of_nonneg (show 0 ≤ (3/10:ℝ) by norm_num) 10
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    dsimp [tunedSlope]
    linarith only [he]
  · rw [show (21/10:ℝ)*(4/7) = 3/5+3/5 by norm_num, Real.exp_add]
    have h := Real.exp_bound' (x := (3/5:ℝ)) (n := 11) (by norm_num) (by norm_num) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    have hh := mul_self_le_mul_self (Real.exp_pos _).le h
    dsimp [tunedCap]
    linarith only [hh]

/-- A single activity 21/10 on every perfect test forces the stated mass bound. -/
theorem eight_capped_poisson_mass_activity_twenty_one_tenths {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (31/10:ℝ)^(((M i) ∩ F).card)) ≤
        Real.exp ((21/10) * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    (∑ i, w i * ((M i).card : ℝ)) < 346741/100000 := by
  classical
  let μ := ∑ i, w i*((M i).card:ℝ)
  let D := 4-μ
  let z := tunedSlope*D
  let z₀ := tunedSlope*(53259/100000)
  have hh := eight_activity_chord_comparison w M hw hn hM hcap (21/10) tunedSlope tunedCap
    (intercept (21/10)) (decrement (21/10)) (by norm_num [tunedSlope])
    (chord_from_endpoint _ _ tuned_endpoints.1) tuned_endpoints.2 (activity_row _ (by norm_num))
    (by norm_num only [show (1+21/10:ℝ)=31/10 by norm_num]; exact htest)
  obtain ⟨x,hx,hD,hsum,h⟩ := hh
  change 0 ≤ D at hD
  change (∑ e,x e) = z at hsum
  have hP := eight_negative_activity_upper x hx
  dsimp only at hP
  rw [hsum] at hP
  have hpoly := h.trans (mul_le_mul_of_nonneg_left hP (by norm_num [tunedCap]))
  change intercept (21/10)-decrement (21/10)*D ≤ _ at hpoly
  change μ < _
  by_contra! hcontra
  have hD' : D ≤ 53259/100000 := by dsimp [D]; linarith only [hcontra]
  have hb : 0 ≤ tunedSlope := by norm_num [tunedSlope]
  have hz : 0 ≤ z := mul_nonneg hb hD
  have hcapZ : z ≤ z₀ := mul_le_mul_of_nonneg_left hD' hb
  obtain ⟨h₂,h₃,h₄⟩ := quartic_interval_bounds hz hcapZ
  dsimp [z,z₀,tunedSlope,tunedCap,intercept,decrement] at hpoly h₂ h₃ h₄
  linarith only [hpoly,h₂,h₃,h₄,hD']

end PoissonRoute
