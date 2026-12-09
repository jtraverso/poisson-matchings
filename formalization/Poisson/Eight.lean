/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.Analytic
public import Poisson.Pairings

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

/-- Each member is one perfect matching, encoded by its four unordered pairs in
    increasing order. The recursive enumeration never chooses a vertex twice. -/
def eightOutcomes : Finset (Finset EdgeCode) := (allEight.map List.toFinset).toFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eight_card : eightOutcomes.card = 105 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eight_sizes : ∀ f ∈ eightOutcomes, f.card = 4 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eight_second_rows : ∀ m ∈ eightOutcomes,
    (∑ f ∈ eightOutcomes, ((f ∩ m).card).choose 2) = 18 := by decide

private theorem binomial_lower (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    1 + (k : ℝ)*t + (k.choose 2 : ℝ)*t^2 ≤ (1+t)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+t by linarith)
    have hj : (k+1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ _ _
    simp only [Nat.choose_one_right] at hj
    rw [hj]
    push_cast
    rw [pow_succ (1+t) k]
    nlinarith [mul_nonneg (show 0 ≤ (k.choose 2 : ℝ) * t^2 by positivity) ht]

noncomputable def eightWeight (w : Finset EdgeCode → ℝ) (e : EdgeCode) : ℝ :=
  ∑ m ∈ eightOutcomes, if e ∈ m then w m else 0

private theorem hits_linear (w : Finset EdgeCode → ℝ)
    (f : Finset EdgeCode) :
    (∑ m ∈ eightOutcomes, w m * ((f ∩ m).card : ℝ)) =
      ∑ e ∈ f, eightWeight w e := by
  classical
  unfold eightWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter, nsmul_eq_mul, mul_comm]

set_option maxRecDepth 20000 in
/-- Every law on the canonically enumerated perfect matchings with exact uniform
    marginals violates an exponential test on at least one fixed perfect matching. -/
theorem k8_perfect_law_obstruction (w : Finset EdgeCode → ℝ)
    (hw : ∀ m ∈ eightOutcomes, 0 ≤ w m)
    (hn : ∑ m ∈ eightOutcomes, w m = 1)
    (hm : ∀ f ∈ eightOutcomes, ∀ e ∈ f, eightWeight w e = 1/7) :
    ∃ f ∈ eightOutcomes, ∃ t : ℝ, 0 < t ∧
      Real.exp ((4/7)*t) <
        ∑ m ∈ eightOutcomes, w m * (1+t)^((f ∩ m).card) := by
  classical
  let c := fun f : Finset EdgeCode =>
    ∑ m ∈ eightOutcomes, w m * (((f ∩ m).card).choose 2 : ℝ)
  have hc : ∑ f ∈ eightOutcomes, c f = 18 := by
    dsimp [c]
    rw [Finset.sum_comm]
    calc
      _ = ∑ m ∈ eightOutcomes, w m * 18 := by
        refine Finset.sum_congr rfl fun m hm' => ?_
        rw [← Finset.mul_sum]
        apply congrArg (fun v : ℝ => w m * v)
        exact_mod_cast eight_second_rows m hm'
      _ = 18 := by rw [← Finset.sum_mul, hn, one_mul]
  have hex : ∃ f ∈ eightOutcomes, (4/7 : ℝ)^2/2 < c f := by
    by_contra! bad
    have hsum := Finset.sum_le_sum bad
    rw [hc] at hsum
    norm_num [eight_card] at hsum
  obtain ⟨f, hf, hlarge⟩ := hex
  have hmean : (∑ m ∈ eightOutcomes, w m * ((f ∩ m).card : ℝ)) = 4/7 := by
    rw [hits_linear]
    calc
      _ = ∑ _e ∈ f, (1/7 : ℝ) := Finset.sum_congr rfl fun e he => hm f hf e he
      _ = _ := by norm_num [eight_sizes f hf]
  obtain ⟨t, ht, htest⟩ := positive_test_of_second_excess (4/7) (c f) (by norm_num) hlarge
  refine ⟨f, hf, t, ht, htest.trans_le ?_⟩
  have hsum := Finset.sum_le_sum (s := eightOutcomes) (fun m hm' =>
    mul_le_mul_of_nonneg_left (binomial_lower ((f ∩ m).card) t ht.le) (hw m hm'))
  dsimp [c]
  calc
    _ = (∑ m ∈ eightOutcomes, w m) +
          (∑ m ∈ eightOutcomes, w m * ((f ∩ m).card : ℝ)) * t +
          (∑ m ∈ eightOutcomes, w m * (((f ∩ m).card).choose 2 : ℝ)) * t^2 := by
            rw [hn, hmean]
    _ ≤ _ := by
      simpa only [mul_add, mul_one, ← mul_assoc, Finset.sum_add_distrib,
        ← Finset.sum_mul] using hsum

end PoissonRoute
