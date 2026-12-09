/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.OptimalEight

@[expose] public section
open scoped BigOperators
namespace PoissonRoute
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eight_edge_rows : ∀ e ∈ eightEdges,
    (eightOutcomes.filter (fun f => e ∈ f)).card = 15 := by decide

noncomputable def uniformEight (m : Finset EdgeCode) : ℝ :=
  if m ∈ eightOutcomes then 1/105 else 0

private theorem partial_sum_uniform (v : Finset EdgeCode → ℝ) :
    (∑ m ∈ eightPartials, uniformEight m * v m) =
      ∑ m ∈ eightOutcomes, (1/105 : ℝ) * v m := by
  classical
  have hsub : eightOutcomes ⊆ eightPartials := by
    intro f hf
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_powerset.mpr (Finset.Subset.rfl)⟩
  calc
    _ = ∑ m ∈ eightOutcomes, uniformEight m * v m :=
      (Finset.sum_subset hsub (fun m _ hf => by simp [uniformEight, hf])).symm
    _ = _ := Finset.sum_congr rfl fun m hm => by simp [uniformEight,hm]

/-- The assumptions in the universal obstruction are attained on the stated box. -/
theorem uniformEight_attains :
    (∀ m ∈ eightPartials, 0 ≤ uniformEight m) ∧
    (∑ m ∈ eightPartials, uniformEight m = 1) ∧
    (∀ e ∈ eightEdges, partialMarginal uniformEight e = 1/7) ∧
    (∑ m ∈ eightPartials, uniformEight m * (m.card : ℝ) = 4) := by
  classical
  refine ⟨fun m _ => by unfold uniformEight; split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · have h := partial_sum_uniform (fun _ => 1)
    norm_num [eight_card] at h
    exact h
  · intro e he
    have h := partial_sum_uniform (fun m => if e ∈ m then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    unfold partialMarginal
    rw [h, ← Finset.sum_filter]
    norm_num [eight_edge_rows e he]
  · rw [partial_sum_uniform]
    calc
      _ = ∑ _m ∈ eightOutcomes, (1/105 : ℝ)*4 :=
        Finset.sum_congr rfl fun m hm => by rw [eight_sizes m hm]; norm_num
      _ = _ := by norm_num [eight_card]

end PoissonRoute
