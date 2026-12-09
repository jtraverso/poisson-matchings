/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.Rank
public import Poisson.Odd
public import Poisson.UniformPartition

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

private theorem thinning_on_support {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E) (r a : E → ℝ) (hr : ∀ e, 0 ≤ r e) :
    (∑ i, w i * ∑ T ∈ (M i).powerset, retentionWeight r (M i) T * ∏ e ∈ T, (1+a e)) =
      transform w M (Finset.univ.filter (fun e => 0 < r e)) (fun e => r e * a e) := by
  classical
  simp_rw [retention_transform]
  unfold transform
  refine Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  have he : (∏ e ∈ M i, (1+r e*a e)) =
      ∏ e : E, (if e ∈ M i then 1+r e*a e else 1) := by
    rw [← Finset.prod_filter]
    simp
  rw [he, Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h : 0 < r e
  · by_cases hi : e ∈ M i <;> simp [h,hi]
  · have hz : r e = 0 := le_antisymm (le_of_not_gt h) (hr e)
    simp [hz]

/-- Independent edge retention preserves and reflects positive Poisson comparison
on the coordinates with positive retention. No lower bound away from zero is needed. -/
theorem thinning_support_test_iff {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E) (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) (p : ℝ) :
    (∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
      (∑ i, w i * ∑ T ∈ (M i).powerset, retentionWeight r (M i) T * ∏ e ∈ T, (1+a e)) ≤
        Real.exp (p * ∑ e, r e*a e)) ↔
      PoissonOn w M (Finset.univ.filter (fun e => 0 < r e)) p := by
  classical
  let H := Finset.univ.filter (fun e => 0 < r e)
  have hsum (a : E → ℝ) : (∑ e ∈ H, r e * a e) = ∑ e, r e * a e := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    have hr0 : r e = 0 := by
      apply le_antisymm _ (hr e)
      by_contra! hp
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    simp [hr0]
  constructor
  · intro h a ha
    let b := fun e => a e / r e
    have hb (e : E) : 0 ≤ b e := div_nonneg (ha e) (hr e)
    have hmul (e : E) (he : e ∈ H) : r e * b e = a e := by
      dsimp [b]
      field_simp [ne_of_gt (Finset.mem_filter.mp he).2]
    have h' := h b hb
    rw [thinning_on_support w M r b hr, ← hsum b, Finset.sum_congr rfl hmul] at h'
    apply le_trans (le_of_eq ?_) h'
    unfold transform
    refine Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (Finset.prod_congr rfl ?_)
    intro e he
    simp only [hmul e he]
  · intro h a ha
    rw [thinning_on_support w M r a hr, ← hsum]
    exact h _ fun e => mul_nonneg (hr e) (ha e)

/-- In a uniform perfect matching of even order, independent thinning passes all
positive tests exactly on the supports that omit every perfect matching. -/
theorem perfect_thinning_iff {m : ℕ} (hm : 2 ≤ m) (r : Block m 2 → ℝ) (hr : ∀ e, 0 ≤ r e) :
    (∀ a : Block m 2 → ℝ, (∀ e, 0 ≤ a e) →
      (∑ σ, rowWeight σ * ∑ T ∈ (rowSample σ).powerset,
        retentionWeight r (rowSample σ) T * ∏ e ∈ T, (1+a e)) ≤
        Real.exp ((1/blockProfile 2 m 0) * ∑ e, r e*a e)) ↔
      ¬ ∃ K : Finset (Block m 2), (∀ e ∈ K, 0 < r e) ∧
        pairCompatible blockDisjoint K ∧ K.card = m := by
  rw [thinning_support_test_iff _ _ _ hr, perfect_pairing_poisson_iff_no_marked_perfect hm]
  simp [Finset.subset_iff]

/-- A fixed matching with independent retention passes every test at its own
marginals. Mixing these laws over a uniform perfect matching fails for every
strictly positive common retention, including arbitrarily small probabilities. -/
theorem perfect_thinning_mixture_failure {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r) :
    (∀ (F : Finset (Block m 2)) (a : Block m 2 → ℝ), (∀ e, 0 ≤ a e) →
      (∑ T ∈ F.powerset, retentionWeight (fun _ => r) F T * ∏ e ∈ T, (1+a e)) ≤
        Real.exp (∑ e ∈ F, r*a e)) ∧
    ¬ (∀ a : Block m 2 → ℝ, (∀ e, 0 ≤ a e) →
      (∑ σ, rowWeight σ * ∑ T ∈ (rowSample σ).powerset,
        retentionWeight (fun _ => r) (rowSample σ) T * ∏ e ∈ T, (1+a e)) ≤
        Real.exp ((1/blockProfile 2 m 0) * ∑ e, r*a e)) := by
  constructor
  · intro F a ha
    rw [retention_transform, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun e _ => by have h := ha e; positivity)
      (fun e _ => by simpa only [add_comm] using Real.add_one_le_exp (r * a e))
  · intro h
    let F := rowSample (Equiv.refl (Fin m × Fin 2))
    have hp := rowSample_partition (Equiv.refl (Fin m × Fin 2))
    exact ((perfect_thinning_iff hm (fun _ => r) (fun _ => hr.le)).mp h)
      ⟨F,fun _ _ => hr,hp.1,unorderedPartition_card (by decide : 0<2) hp⟩

private theorem mean_retained_card {E : Type*} [DecidableEq E] (r : E → ℝ) (S : Finset E) :
    (∑ T ∈ S.powerset, retentionWeight r S T * (T.card : ℝ)) = ∑ e ∈ S, r e := by
  classical
  have hc (T : Finset E) (hT : T ∈ S.powerset) : (T.card:ℝ) =
      ∑ e ∈ S, (if e ∈ T then (1:ℝ) else 0) := by
    rw [← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hT)]
  calc
    _ = ∑ T ∈ S.powerset, ∑ e ∈ S, retentionWeight r S T * (if e ∈ T then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [hc T hT, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e he => by rw [retention_marginal, ite_eq_left he]

/-- Sharp mass ceiling for independently thinning a uniform perfect matching.
Deleting the unique edge at a fixed vertex attains the bound in every outcome. -/
theorem independent_thinning_sharp_mass {m : ℕ} (hm : 2 ≤ m) (dummy : Fin m × Fin 2) :
    let admissible := fun r : Block m 2 → ℝ =>
      (∀ e, 0 ≤ r e ∧ r e ≤ 1) ∧
      ∀ a : Block m 2 → ℝ, (∀ e, 0 ≤ a e) →
        (∑ σ, rowWeight σ * ∑ T ∈ (rowSample σ).powerset,
          retentionWeight r (rowSample σ) T * ∏ e ∈ T, (1+a e)) ≤
        Real.exp ((1/blockProfile 2 m 0) * ∑ e, r e*a e)
    let mass := fun r : Block m 2 → ℝ => ∑ σ, rowWeight σ * ∑ T ∈ (rowSample σ).powerset,
      retentionWeight r (rowSample σ) T * (T.card:ℝ)
    (∀ r, admissible r → mass r ≤ (m:ℝ) - 1) ∧
      ∃ r, admissible r ∧ mass r = (m:ℝ) - 1 ∧
        ∀ e, r e = if dummy ∈ e.val then 0 else 1 := by
  classical
  dsimp only
  have hn : (∑ σ : Equiv.Perm (Fin m × Fin 2), rowWeight σ) = 1 := by
    simp [rowWeight, Nat.card_eq_fintype_card, nsmul_eq_mul, Fintype.card_ne_zero]
  constructor
  · rintro r ⟨hr,ht⟩
    have hforbid := (perfect_thinning_iff hm r (fun e => (hr e).1)).mp ht
    have hrow (σ : Equiv.Perm (Fin m × Fin 2)) : (∑ e ∈ rowSample σ, r e) ≤ (m:ℝ)-1 := by
      let S := (rowSample σ).filter (fun e => 0 < r e)
      have sub : S ⊆ rowSample σ := Finset.filter_subset _ _
      have hc : S.card < m := by
        refine lt_of_le_of_ne (block_rank_le (by decide : 0 < 2) S (rowSample_compatible σ S sub)) ?_
        intro h
        exact hforbid ⟨S, fun e he => (Finset.mem_filter.mp he).2, rowSample_compatible σ S sub, h⟩
      calc
        _ = ∑ e ∈ S, r e := (Finset.sum_subset sub (by
          intro e he hz
          exact le_antisymm (le_of_not_gt fun h => hz (Finset.mem_filter.mpr ⟨he,h⟩)) (hr e).1)).symm
        _ ≤ ∑ _e ∈ S, (1:ℝ) := Finset.sum_le_sum fun e _ => (hr e).2
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcast : (S.card : ℝ) + 1 ≤ m := by exact_mod_cast hc
          linarith only [hcast]
    simp_rw [mean_retained_card]
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin m × Fin 2), rowWeight σ * ((m:ℝ)-1) :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hrow σ) (by unfold rowWeight; positivity)
      _ = _ := by rw [← Finset.sum_mul, hn, one_mul]
  · let r := fun e : Block m 2 => if dummy ∈ e.val then (0:ℝ) else 1
    have hr (e) : 0 ≤ r e ∧ r e ≤ 1 := by dsimp [r]; split <;> norm_num
    refine ⟨r, ⟨hr, (perfect_thinning_iff hm r fun e => (hr e).1).mpr ?_⟩, ?_, fun _ => rfl⟩
    · rintro ⟨K,hK,hc,he⟩
      have hlt := avoiding_dummy_rank dummy K hc fun e h d => by simpa [r,d] using hK e h
      omega
    · simp_rw [mean_retained_card]
      have hrow (σ : Equiv.Perm (Fin m × Fin 2)) : (∑ e ∈ rowSample σ, r e) = (m:ℝ)-1 := by
        have hp := rowSample_partition σ
        have hex : dummy ∈ (rowSample σ).biUnion Subtype.val := hp.2 ▸ Finset.mem_univ _
        obtain ⟨b,hb,hd⟩ := Finset.mem_biUnion.mp hex
        have only (e) (he : e ∈ rowSample σ) : dummy ∈ e.val ↔ e=b := by
          constructor
          · intro h; by_contra hn'
            exact Finset.disjoint_left.mp (hp.1 e he b hb hn') h hd
          · rintro rfl; exact hd
        calc
          _ = ∑ e ∈ rowSample σ, (if e=b then (0:ℝ) else 1) :=
            Finset.sum_congr rfl fun e he => by simp only [r, only e he]
          _ = ((rowSample σ).erase b).card := by
            rw [← Finset.sum_erase_add _ _ hb]
            simp only [ite_true, add_zero]
            calc
              _ = ∑ _e ∈ (rowSample σ).erase b, (1:ℝ) := Finset.sum_congr rfl fun e he =>
                ite_eq_right (Finset.ne_of_mem_erase he)
              _ = _ := by simp
          _ = _ := by rw [Finset.card_erase_of_mem hb, unorderedPartition_card (by decide : 0<2) hp,
                           Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
      simp_rw [hrow]
      rw [← Finset.sum_mul, hn, one_mul]

end PoissonRoute
