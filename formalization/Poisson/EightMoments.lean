/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.Eight

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

set_option maxRecDepth 20000

/-- Averaged over the 105 perfect test matchings of K8, the second factorial
    moment exceeds the common uniform-marginal Poisson benchmark by exactly
    4/245. The identity itself only needs the weights to sum to one. -/
theorem k8_average_factorial_excess (w : Finset EdgeCode → ℝ)
    (hn : ∑ m ∈ eightOutcomes, w m = 1) :
    (∑ f ∈ eightOutcomes,
      ((∑ m ∈ eightOutcomes, w m * (2 * (((f ∩ m).card).choose 2 : ℝ))) -
        (4 / 7 : ℝ)^2)) / 105 = 4 / 245 := by
  classical
  have htotal : (∑ f ∈ eightOutcomes, ∑ m ∈ eightOutcomes,
      w m * (2 * (((f ∩ m).card).choose 2 : ℝ))) = 36 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ m ∈ eightOutcomes, w m * 36 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hrow : (∑ f ∈ eightOutcomes, (((f ∩ m).card).choose 2 : ℝ)) = 18 := by
          exact_mod_cast eight_second_rows m hm
        rw [hrow]
        norm_num
      _ = 36 := by rw [← Finset.sum_mul, hn, one_mul]
  rw [Finset.sum_sub_distrib, htotal]
  norm_num [eight_card]

/-- Some fixed test matching realizes at least the averaged second-order gap. -/
theorem k8_exists_factorial_excess (w : Finset EdgeCode → ℝ)
    (hn : ∑ m ∈ eightOutcomes, w m = 1) :
    ∃ f ∈ eightOutcomes,
      (4 / 245 : ℝ) ≤
        (∑ m ∈ eightOutcomes, w m * (2 * (((f ∩ m).card).choose 2 : ℝ))) -
          (4 / 7 : ℝ)^2 := by
  classical
  by_contra! h
  have hne : eightOutcomes.Nonempty := Finset.card_pos.mp (by rw [eight_card]; decide)
  obtain ⟨f, hf⟩ := hne
  have hs := Finset.sum_lt_sum (fun m hm => (h m hm).le) ⟨f, hf, h f hf⟩
  have hav := k8_average_factorial_excess w hn
  have hcap : (∑ _m ∈ eightOutcomes, (4 / 245 : ℝ)) = 12 / 7 := by
    norm_num [eight_card]
  rw [hcap] at hs
  linarith

end PoissonRoute
