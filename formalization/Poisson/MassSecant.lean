/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.MassOptimization

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

/-- The 24 edges outside a perfect test matching contribute at most 24/7.
Thus a near-maximal expected matching size forces a positive lower bound on
the expected hits of every test. -/
theorem eight_mean_hit_lower {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2))
    (hc : ∀ e, (∑ ω, if e ∈ M ω then w ω else 0) ≤ 1/7)
    (F : Finset (Block 4 2)) (hF : IsUnorderedPartition F) :
    (∑ ω, w ω * ((M ω).card : ℝ)) - 24/7 ≤
      ∑ ω, w ω * (((M ω) ∩ F).card : ℝ) := by
  classical
  let p := fun e : EightBlock => ∑ ω, if e ∈ M ω then w ω else 0
  have cardF : F.card = 4 := unorderedPartition_card (by decide) hF
  have hcomp : (∑ e ∈ Fᶜ, p e) ≤ 24/7 := by
    calc
      _ ≤ ∑ _e ∈ Fᶜ, (1/7:ℝ) := Finset.sum_le_sum (fun e _ => hc e)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_compl, eight_card_edges, cardF]
        norm_num
  have htotal : (∑ ω, w ω * ((M ω).card : ℝ)) = ∑ e, p e := by
    simpa only [Finset.inter_univ] using eight_hit_sum_by_edges w M Finset.univ
  rw [htotal, eight_hit_sum_by_edges, ← Finset.sum_add_sum_compl F p]
  change _ ≤ ∑ e ∈ F, p e
  linarith

private theorem exp_small_endpoint : Real.exp (103/224) ≤ (317/200 : ℝ) := by
  have h := Real.exp_bound' (x := (103/224 : ℝ)) (n := 6) (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private theorem secant_hit_upper {x : ℝ} (hl : 103/560 ≤ x) (hu : x ≤ 4/7)
    (hep : Real.exp (10/7) ≤ 10751/2576) :
    Real.exp (5/2*x) ≤ 713/2000 + (167/25)*x := by
  let t : ℝ := (80/31)*(x-103/560)
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : 0 ≤ 1-t := by dsimp [t]; linarith
  have h := convexOn_exp.2 (Set.mem_univ (103/224:ℝ)) (Set.mem_univ (10/7:ℝ))
    hs ht (show 1-t+t=1 by ring)
  simp only [smul_eq_mul] at h
  have harg : (1-t)*(103/224) + t*(10/7) = 5/2*x := by dsimp [t]; ring
  rw [harg] at h
  calc
    _ ≤ (1-t)*Real.exp (103/224) + t*Real.exp (10/7) := h
    _ ≤ (1-t)*(713/2000+(167/25)*(103/560)) +
        t*(713/2000+(167/25)*(4/7)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (exp_small_endpoint.trans (by norm_num)) hs
      · exact mul_le_mul_of_nonneg_left (hep.trans (by norm_num)) ht
    _ = _ := by dsimp [t]; ring

/-- Under the per-edge box in K8, the single positive test at activity 5/2
forces an absolute mass loss exceeding 31/80. -/
theorem eight_capped_poisson_mass_secant {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (7/2:ℝ)^(((M i) ∩ F).card)) ≤
        Real.exp ((5/2) * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    (∑ i, w i * ((M i).card : ℝ)) < 289/80 := by
  by_contra! hmass
  have hlaw (σ : EightTestPerm) :
      (∑ i, w i * (7/2 : ℝ)^(((M i) ∩ rowSample σ).card)) ≤
      713/2000 + (167/25) * ∑ i, w i * (((M i ∩ rowSample σ).card) : ℝ) := by
    have hpart := rowSample_partition σ
    apply (htest _ hpart).trans
    apply secant_hit_upper _ (eight_mean_hit_cap w M hcap _ hpart) eight_exp_upper.le
    have hlower := eight_mean_hit_lower w M hcap _ hpart
    linarith only [hmass,hlower]
  have hbound := eight_capped_test_affine w M hw hn hM (713/2000) (167/25) hlaw
  linarith only [hbound,hmass]

end PoissonRoute
