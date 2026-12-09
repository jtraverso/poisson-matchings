/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.DeficitMoment
public import Poisson.MassOptimization

@[expose] public section
open scoped BigOperators

namespace PoissonRoute

/-- Convert the per-edge caps of an arbitrary nonnegative finite law to the
mean and second moment of its shortfall on a uniform perfect test. -/
theorem eight_law_deficit_moments {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2)) (hw : ∀ ω, 0 ≤ w ω)
    (hcap : ∀ e, (∑ ω, if e ∈ M ω then w ω else 0) ≤ 1/7) :
    let μ : ℝ := ∑ ω, w ω * ((M ω).card : ℝ)
    let D := fun σ : EightTestPerm =>
      (4/7 : ℝ) - ∑ ω, w ω * (((M ω ∩ rowSample σ).card) : ℝ)
    (∀ σ, 0 ≤ D σ) ∧ (∑ σ, rowWeight σ * D σ) = (4-μ)/7 ∧
      (∑ σ, rowWeight σ * (D σ)^2) ≤ ((4-μ)^2+4*(4-μ)/7)/35 := by
  classical
  dsimp only
  let p := fun e : Block 4 2 => ∑ ω, if e ∈ M ω then w ω else 0
  let d := fun e : Block 4 2 => 1/7 - p e
  have hd₀ (e : Block 4 2) : 0 ≤ d e := sub_nonneg.mpr (hcap e)
  have hd₁ (e : Block 4 2) : d e ≤ 1/7 := by
    apply sub_le_self
    exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp [hw])
  have hp : (∑ e, p e) = ∑ ω, w ω * ((M ω).card : ℝ) := by
    simpa only [Finset.inter_univ] using (eight_hit_sum_by_edges w M Finset.univ).symm
  have hsum : (∑ e, d e) = 4 - ∑ ω, w ω * ((M ω).card : ℝ) := by
    simp only [d, Finset.sum_sub_distrib, hp]
    rw [Finset.sum_const, Finset.card_univ, eight_card_edges]
    norm_num
  have hrow (σ : EightTestPerm) :
      (∑ e ∈ rowSample σ, d e) = 4/7 - ∑ ω, w ω * (((M ω ∩ rowSample σ).card) : ℝ) := by
    have hc := unorderedPartition_card (by decide : 0 < 2) (rowSample_partition σ)
    simp only [d, Finset.sum_sub_distrib]
    change (∑ _e ∈ rowSample σ, (1/7 : ℝ)) - _ = _
    rw [eight_hit_sum_by_edges w M (rowSample σ)]
    norm_num [hc, p]
  have h := k8_deficit_moments d hd₀ hd₁
  simp_rw [hrow, hsum] at h
  exact ⟨fun σ => sub_nonneg.mpr (eight_mean_hit_cap w M hcap _ (rowSample_partition σ)), h⟩

end PoissonRoute
