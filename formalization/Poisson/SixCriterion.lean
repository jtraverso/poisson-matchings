/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.FinalMinimax
public import Poisson.LawCriterion
public import Poisson.SixRay
public import Poisson.HypothesisOptimization

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

abbrev SixVertex := Fin 3 × Fin 2
abbrev SixTestPerm := Equiv.Perm SixVertex
abbrev SixBlock := Block 3 2
abbrev SixRetainedSample := SixTestPerm × Option SixVertex

private theorem six_sum_row_weights : (∑ σ : SixTestPerm, rowWeight σ) = 1 := by
  have h : (Fintype.card SixTestPerm : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [rowWeight, Nat.card_eq_fintype_card, nsmul_eq_mul, h]

private theorem six_exchange_sums {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (g : SixTestPerm → Ω → ℝ) :
    (∑ σ, rowWeight σ * ∑ i, w i * g σ i) =
      ∑ i, w i * ∑ σ, rowWeight σ * g σ i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

private theorem six_mean_hit_row (S : Finset SixBlock) (hS : pairCompatible blockDisjoint S) :
    (∑ σ : SixTestPerm, rowWeight σ * ((S ∩ rowSample σ).card : ℝ)) = S.card / 5 := by
  simpa [blockProfile] using
    uniform_test_binomial_moment_partial (m := 3) (q := 2) (by decide) S hS 1

private theorem six_card_edges : Fintype.card (Block 3 2) = 15 := by
  norm_num [Block]
  decide

/-- Double counting the hits of a fixed test as a sum of edge weights. -/
private theorem six_hit_sum_by_edges {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 3 2)) (F : Finset (Block 3 2)) :
    (∑ ω, w ω * (((M ω) ∩ F).card : ℝ)) =
      ∑ e ∈ F, ∑ ω, if e ∈ M ω then w ω else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter, Finset.inter_comm, nsmul_eq_mul, mul_comm]

private theorem layer_ray_row (S : Finset SixBlock) (hS : pairCompatible blockDisjoint S)
    (u : ℝ) (hu : 0 ≤ u) :
    sixLayerRay S.card u ≤
      ∑ σ : SixTestPerm, rowWeight σ * (1+u)^((S ∩ rowSample σ).card) := by
  rw [uniform_partial_hit_polynomial (by decide : 0 < 2) S hS (1+u)]
  simp only [add_sub_cancel_left]
  have hs := block_rank_le (by decide : 0 < 2) S hS
  generalize hk : S.card = k at *
  interval_cases k <;> norm_num [sixLayerRay,blockProfile,Finset.sum_range_succ,
    Finset.prod_range_succ,Nat.choose] <;> nlinarith only [sq_nonneg u, pow_nonneg hu 3]

/-- Every law on partial matchings has at least this average transform over
uniform perfect tests. For sizes two and three the interpolation is exact. -/
theorem six_layer_ray_lower {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 3 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i)) (u : ℝ) (hu : 0 ≤ u) :
    sixLayerRay (∑ i, w i * ((M i).card : ℝ)) u ≤
      ∑ σ : SixTestPerm, rowWeight σ * ∑ i, w i * (1+u)^((M i ∩ rowSample σ).card) := by
  rw [six_exchange_sums]
  let A := sixLayerRay 0 u
  let B := sixLayerRay 1 u - A
  have ha (z : ℝ) : sixLayerRay z u = A + z*B := by dsimp [A,B,sixLayerRay]; ring
  calc
    _ = ∑ i, w i*sixLayerRay ((M i).card:ℝ) u := by
      simp_rw [ha, mul_add]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hn, one_mul, ← mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (layer_ray_row _ (hM i) u hu) (hw i)

private theorem six_layer_ray_forced {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 3 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i=1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i)) (u : ℝ) (hu : 0 ≤ u)
    (h : ∀ F, IsUnorderedPartition F → (∑ i, w i * (1+u)^((M i ∩ F).card)) ≤
      Real.exp ((∑ i, w i*((M i).card:ℝ))*u/5)) :
    sixLayerRay (∑ i, w i*((M i).card:ℝ)) u ≤
      Real.exp ((∑ i, w i*((M i).card:ℝ))*u/5) := by
  have hl := six_layer_ray_lower w M hw hn hM u hu
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun (σ : SixTestPerm) _ =>
    mul_le_mul_of_nonneg_left (h _ (rowSample_partition σ))
      (show 0 ≤ rowWeight σ by unfold rowWeight; positivity)
  rw [← Finset.sum_mul,six_sum_row_weights,one_mul] at hh
  exact hl.trans hh

private theorem indicator_perfect_test {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 3 2)) (F : Finset (Block 3 2)) (t : ℝ) :
    transform w M Finset.univ (fun e => if e ∈ F then t else 0) =
      ∑ ω, w ω*(1+t)^((M ω ∩ F).card) := by
  classical
  unfold transform
  refine Finset.sum_congr rfl fun ω _ => congrArg (w ω * ·) ?_
  calc
    _ = ∏ e : Block 3 2, if e ∈ M ω ∩ F then (1+t) else 1 := by
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases hm : e ∈ M ω <;> by_cases hf : e ∈ F <;> simp [hm,hf]
    _ = _ := by
      rw [←Finset.prod_filter]
      have hf : (Finset.univ.filter (fun e => e ∈ M ω ∩ F)) = M ω ∩ F := by ext; simp
      rw [hf,Finset.prod_const]

/-- The common mean of all perfect tests is determined by the total expected size. -/
theorem six_common_test_mean {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 3 2)) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    {c : ℝ} (hc : ∀ F, IsUnorderedPartition F →
      (∑ e ∈ F, inclusionMass w M {e}) = c) :
    c = (∑ i, w i * ((M i).card : ℝ))/5 := by
  classical
  have h (F : Finset (Block 3 2)) (hF : IsUnorderedPartition F) :
      (∑ i, w i * (((M i) ∩ F).card : ℝ)) = c := by
    rw [six_hit_sum_by_edges]
    simpa [inclusionMass] using hc F hF
  calc
    c = ∑ σ : Equiv.Perm (Fin 3 × Fin 2), rowWeight σ *
          ∑ i, w i * ((M i ∩ rowSample σ).card : ℝ) := by
      simp_rw [h _ (rowSample_partition _), ← Finset.sum_mul, six_sum_row_weights, one_mul]
    _ = _ := by
      rw [six_exchange_sums]
      simp_rw [six_mean_hit_row _ (hM _), mul_div_assoc', ← Finset.sum_div]

/-- Every admissible finite matching law with common perfect-test means obeys
the scalar ray bound at its own expected mass. -/
theorem six_common_mean_ray {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 3 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hc : ∃ c : ℝ, ∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = c)
    (hP : ∀ a : Block 3 2 → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
      Real.exp (∑ e, inclusionMass w M {e} * a e)) :
    ∀ u : ℝ, 0 ≤ u → sixLayerRay (∑ i, w i * ((M i).card : ℝ)) u ≤
      Real.exp ((∑ i, w i * ((M i).card : ℝ))*u/5) := by
  classical
  obtain ⟨c,hc⟩ := hc
  have hmean := six_common_test_mean w M hM hc
  intro u hu
  apply six_layer_ray_forced w M hw hn hM u hu
  intro F hF
  let p := fun e : Block 3 2 => inclusionMass w M {e}
  have hc' : (∑ e ∈ F, p e) = c := hc F hF
  have h := hP (fun e => if e ∈ F then u else 0)
    (fun e => by split <;> first | exact hu | exact le_rfl)
  rw [indicator_perfect_test] at h
  refine h.trans_eq (congrArg Real.exp ?_)
  change (∑ e, p e * (if e ∈ F then u else 0)) = _
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.sum_mul, hc', hmean]
  ring


/-- On a uniform perfect matching retain all three edges with probability μ−2,
and otherwise erase the edge incident to a uniformly chosen vertex. -/
noncomputable def sixLayerWeight (μ : ℝ) (ω : SixRetainedSample) : ℝ :=
  rowWeight ω.1 * ω.2.elim (μ-2) (fun _ => (3-μ)/6)

private theorem layer_nonnegative {μ : ℝ} (h2 : 2 ≤ μ) (h3 : μ ≤ 3)
    (ω : SixRetainedSample) : 0 ≤ sixLayerWeight μ ω := by
  rcases ω with ⟨σ,_|v⟩
  · exact mul_nonneg (by unfold rowWeight; positivity) (sub_nonneg.mpr h2)
  · exact mul_nonneg (by unfold rowWeight; positivity) (div_nonneg (sub_nonneg.mpr h3) (by norm_num))

noncomputable def sixRetainedEdges (ω : SixRetainedSample) : Finset (Block 3 2) := by
  classical
  exact ω.2.elim (rowSample ω.1) (fun v => (rowSample ω.1).filter (fun e => v ∉ e.val))

theorem sixRetained_matching (ω : SixRetainedSample) :
    pairCompatible blockDisjoint (sixRetainedEdges ω) := by
  classical
  apply rowSample_compatible ω.1
  rcases ω with ⟨σ, _ | v⟩
  · exact le_rfl
  · exact Finset.filter_subset _ _

private theorem survive_deletion (T : Finset (Block 3 2)) (σ : Equiv.Perm SixVertex)
    (v : SixVertex) : T ⊆ sixRetainedEdges (σ,some v) ↔
      T ⊆ rowSample σ ∧ v ∉ T.biUnion Subtype.val := by
  classical
  change T ⊆ (rowSample σ).filter _ ↔ _
  constructor
  · intro h
    refine ⟨fun e he => (Finset.mem_filter.mp (h he)).1, ?_⟩
    intro hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp (h he)).2 hve
  · rintro ⟨h,hv⟩ e he
    exact Finset.mem_filter.mpr ⟨h he, fun hve => hv (Finset.mem_biUnion.mpr ⟨e,he,hve⟩)⟩

private noncomputable def layerInclusion (μ : ℝ) (r : ℕ) : ℝ :=
  (1-(r:ℝ)*(3-μ)/3) / ∏ i ∈ Finset.range r, blockProfile 2 3 i

private theorem layer_inclusion (μ : ℝ) (T : Finset (Block 3 2)) [Decidable (pairCompatible blockDisjoint T)] :
    inclusionMass (sixLayerWeight μ) sixRetainedEdges T =
      if pairCompatible blockDisjoint T then layerInclusion μ T.card else 0 := by
  classical
  let D := T.biUnion Subtype.val
  have hD : (∑ v : SixVertex, if v ∉ D then (1:ℝ) else 0) = 6 - (D.card:ℝ) := by
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun v => v ∉ D) = Finset.univ \ D := by ext v; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Nat.cast_sub (Finset.card_le_card (Finset.subset_univ D))]
    norm_num [Fintype.card_prod]
  have hmass : inclusionMass (sixLayerWeight μ) sixRetainedEdges T =
      inclusionMass rowWeight rowSample T * (μ-2 + (6-(D.card:ℝ))*((3-μ)/6)) := by
    unfold inclusionMass
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_option]
    change (if T ⊆ rowSample σ then rowWeight σ * (μ-2) else 0) +
      (∑ v : SixVertex, if T ⊆ sixRetainedEdges (σ,some v) then rowWeight σ*((3-μ)/6) else 0) = _
    simp_rw [survive_deletion]
    by_cases hs : T ⊆ rowSample σ
    · simp only [hs,ite_true,true_and]
      change rowWeight σ*(μ-2) +
        (∑ v : SixVertex, if v ∉ D then rowWeight σ*((3-μ)/6) else 0) = _
      simp_rw [show ∀ v : SixVertex, (if v ∉ D then rowWeight σ*((3-μ)/6) else 0) =
          (rowWeight σ*((3-μ)/6))*(if v ∉ D then 1 else 0) by intro v; split <;> simp]
      rw [← Finset.mul_sum,hD]
      ring
    · simp [hs]
  rw [hmass, blocks_inclusionMass (by decide : 0 < 2) T]
  split_ifs with ht
  · have hc : D.card = T.card * 2 := by
      change (T.biUnion Subtype.val).card = _
      have hd : (T : Set (Block 3 2)).PairwiseDisjoint (fun e => e.val) :=
        fun _ he _ hf h => ht _ he _ hf h
      rw [Finset.card_biUnion hd]
      calc
        _ = ∑ _e ∈ T, 2 := Finset.sum_congr rfl fun e _ => e.property
        _ = _ := by simp
    simp [hc, layerInclusion, blockProfile]
    ring
  · simp

/-- Exact scalar characterization for the explicit adjacent-layer law. -/
theorem six_layer_poisson_iff {μ : ℝ} (h2 : 2 ≤ μ) (h3 : μ ≤ 3) :
    (∀ a : Block 3 2 → ℝ, (∀ e, 0 ≤ a e) →
      transform (sixLayerWeight μ) sixRetainedEdges Finset.univ a ≤
        Real.exp ((μ/15)*∑ e, a e)) ↔
    ∀ t : ℝ, 0 ≤ t → sixLayerRay μ t ≤ Real.exp (μ*t/5) := by
  classical
  let K := rowSample (1 : SixTestPerm)
  have hk : K.card = 3 := unorderedPartition_card (by decide : 0 < 2) (rowSample_partition _)
  have hK : pairCompatible blockDisjoint K := rowSample_compatible _ _ le_rfl
  have hrow (t : ℝ) : transform (sixLayerWeight μ) sixRetainedEdges K (fun _ => t) =
      sixLayerRay μ t := by
    rw [transform_constant_on_disjoint _ _ K (layerInclusion μ) t (fun T hT => by
      rw [layer_inclusion,ite_eq_left (show pairCompatible blockDisjoint T from
        fun e he f hf h => hK e (hT he) f (hT hf) h)])]
    rw [hk]
    norm_num [Finset.sum_range_succ,Finset.prod_range_succ,layerInclusion,blockProfile,Nat.choose,sixLayerRay]
    ring
  have hh := benchmark_iff_maximum_ray (sixLayerWeight μ) sixRetainedEdges Finset.univ K blockDisjoint
    (fun T _ => Finset.sum_nonneg fun ω _ => by
      split <;> first | exact layer_nonnegative h2 h3 _ | exact le_rfl)
    (Finset.subset_univ _) hK (fun T _ hT => by rw [hk]; exact block_rank_le (by decide : 0 < 2) T hT)
    (layerInclusion μ) (fun T _ => layer_inclusion μ T) (fun x => Real.exp ((μ/15)*x))
  simp only [Finset.mem_univ,forall_const,hrow,hk,Nat.cast_ofNat] at hh
  simpa only [show ∀ t:ℝ, (μ/15)*(3*t)=μ*t/5 by intro t; ring] using hh

theorem six_layer_parameters {μ : ℝ} (h2 : 2 ≤ μ) (h3 : μ ≤ 3) :
    (∀ ω, 0 ≤ sixLayerWeight μ ω) ∧ (∑ ω, sixLayerWeight μ ω) = 1 ∧
    (∀ ω, pairCompatible blockDisjoint (sixRetainedEdges ω)) ∧
    (∀ e : Block 3 2, inclusionMass (sixLayerWeight μ) sixRetainedEdges {e} = μ/15) ∧
    (∑ ω, sixLayerWeight μ ω * ((sixRetainedEdges ω).card:ℝ)) = μ := by
  classical
  have hnorm : (∑ ω, sixLayerWeight μ ω) = 1 := by
    simpa [inclusionMass, pairCompatible, layerInclusion] using layer_inclusion μ ∅
  have hp (e : Block 3 2) : inclusionMass (sixLayerWeight μ) sixRetainedEdges {e} = μ/15 := by
    rw [layer_inclusion]
    norm_num [pairCompatible,layerInclusion,blockProfile]
    ring
  refine ⟨layer_nonnegative h2 h3,hnorm,sixRetained_matching,hp,?_⟩
  have h := six_hit_sum_by_edges (sixLayerWeight μ) sixRetainedEdges Finset.univ
  simp only [Finset.inter_univ] at h
  rw [h]
  have hpe (e : Block 3 2) : (∑ ω, if e ∈ sixRetainedEdges ω then sixLayerWeight μ ω else 0) = μ/15 := by
    simpa [inclusionMass] using hp e
  simp only [hpe,Finset.sum_const,Finset.card_univ,six_card_edges,nsmul_eq_mul]
  norm_num
  ring



/-- Existence of a finite matching law with its own marginal benchmark and a common
mean on perfect tests. The witnessing sample space is unrestricted. -/
def SixAdmitsMass (μ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (M : Ω → Finset SixBlock),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, pairCompatible blockDisjoint (M i)) ∧
    (∑ i, w i * ((M i).card : ℝ)) = μ ∧
    (∃ c : ℝ, ∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = c) ∧
    ∀ a : SixBlock → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
      Real.exp (∑ e, inclusionMass w M {e} * a e)

/-- No matching of K₆ has more than three edges. -/
theorem six_mass_le_three {μ : ℝ} (h : SixAdmitsMass μ) : μ ≤ 3 := by
  obtain ⟨Ω, _, w, M, hw, hn, hM, hm, _, _⟩ := h
  rw [← hm]
  calc
    _ ≤ ∑ i, w i * 3 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast block_rank_le (by decide : 0 < 2) _ (hM i)) (hw _)
    _ = 3 := by rw [← Finset.sum_mul, hn, one_mul]

/-- Feasibility at mass μ in [2,3] is equivalent to the single cubic ray
inequality. The construction realizes it for every nonnegative edge activity. -/
theorem six_common_mean_mass_iff {μ : ℝ} (h2 : 2 ≤ μ) (h3 : μ ≤ 3) :
    SixAdmitsMass μ ↔ ∀ t : ℝ, 0 ≤ t → sixLayerRay μ t ≤ Real.exp (μ*t/5) := by
  classical
  constructor
  · rintro ⟨Ω, _, w, M, hw, hn, hM, hm, hc, hP⟩
    simpa only [hm] using six_common_mean_ray w M hw hn hM hc hP
  · intro h
    obtain ⟨hw,hn,hM,hp,hm⟩ := six_layer_parameters h2 h3
    refine ⟨SixRetainedSample, inferInstance, sixLayerWeight μ, sixRetainedEdges,
      hw, hn, hM, hm, ⟨μ/5, ?_⟩, ?_⟩
    · intro F hF
      have hc : F.card = 3 := unorderedPartition_card (by decide : 0 < 2) hF
      simp only [hp, Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    · intro a ha
      simpa only [hp, ← Finset.mul_sum] using (six_layer_poisson_iff h2 h3).2 h a ha

end PoissonRoute
