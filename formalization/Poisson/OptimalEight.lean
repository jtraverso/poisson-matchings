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
set_option maxHeartbeats 1600000

def eightEdges : Finset EdgeCode := eightOutcomes.biUnion id
def eightPartials : Finset (Finset EdgeCode) := eightOutcomes.biUnion Finset.powerset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eight_edges_card : eightEdges.card = 28 := by decide

private theorem full_mem_partials {f : Finset EdgeCode} (hf : f ∈ eightOutcomes) : f ∈ eightPartials :=
  Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_powerset.mpr (Finset.Subset.rfl)⟩

private theorem partial_data {m : Finset EdgeCode} (hm : m ∈ eightPartials) :
    m ⊆ eightEdges ∧ m.card ≤ 4 ∧ (m.card = 4 → m ∈ eightOutcomes) := by
  obtain ⟨f,hf,hs⟩ := Finset.mem_biUnion.mp hm
  have hsub := Finset.mem_powerset.mp hs
  have hcard := eight_sizes f hf
  refine ⟨fun e he => Finset.mem_biUnion.mpr ⟨f,hf,hsub he⟩, ?_, ?_⟩
  · exact (Finset.card_le_card hsub).trans hcard.le
  · intro heq
    have hm' := Finset.eq_of_subset_of_card_le hsub (by omega)
    simpa [hm'] using hf

noncomputable def partialMarginal (w : Finset EdgeCode → ℝ) (e : EdgeCode) : ℝ :=
  ∑ m ∈ eightPartials, if e ∈ m then w m else 0

private theorem sum_marginals (w : Finset EdgeCode → ℝ) :
    ∑ e ∈ eightEdges, partialMarginal w e = ∑ m ∈ eightPartials, w m * m.card := by
  classical
  unfold partialMarginal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.sum_filter]
  have heq : eightEdges.filter (fun e => e ∈ m) = m := by
    ext e
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun he => (partial_data hm).1 he
  simp [heq, nsmul_eq_mul, mul_comm]

/-- A normalized law of maximum mass on the partial matchings is supported on
the perfect matchings. This reduction requires no marginal caps. -/
theorem mass_four_reduce (w : Finset EdgeCode → ℝ)
    (hpos : ∀ m ∈ eightPartials, 0 ≤ w m)
    (hn : ∑ m ∈ eightPartials, w m = 1)
    (hmass : ∑ m ∈ eightPartials, w m * (m.card : ℝ) = 4)
    (g : Finset EdgeCode → ℝ) :
    (∑ m ∈ eightPartials, w m * g m) = ∑ m ∈ eightOutcomes, w m * g m := by
  classical
  have hslack : ∑ m ∈ eightPartials, (w m * (4-(m.card : ℝ))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hn, hmass]
    norm_num
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun m hm =>
    mul_nonneg (hpos m hm) (sub_nonneg.mpr (by exact_mod_cast (partial_data hm).2.1)))).mp hslack
  have hz (m : Finset EdgeCode) (hm : m ∈ eightPartials) (hf : m ∉ eightOutcomes) : w m = 0 := by
    have hlt : m.card < 4 := by
      obtain ⟨_,h1,h2⟩ := partial_data hm
      by_contra! hh
      exact hf (h2 (by omega))
    exact (mul_eq_zero.mp (hterm m hm)).resolve_right
      (ne_of_gt (sub_pos.mpr (by exact_mod_cast hlt)))
  symm
  exact Finset.sum_subset (fun _ hf => full_mem_partials hf)
    (fun m hm hf => by rw [hz m hm hf, zero_mul])

/-- No probability law attaining the capped maximum on K8 obeys all positive
    Poisson tests. Mass four is attained, for example, by the uniform perfect law. -/
theorem k8_optimal_obstruction (w : Finset EdgeCode → ℝ)
    (hpos : ∀ m ∈ eightPartials, 0 ≤ w m)
    (hn : ∑ m ∈ eightPartials, w m = 1)
    (hcap : ∀ e ∈ eightEdges, partialMarginal w e ≤ 1/7)
    (hmass : ∑ m ∈ eightPartials, w m * (m.card : ℝ) = 4) :
    ∃ f ∈ eightOutcomes, ∃ u : ℝ, 0 < u ∧
      Real.exp ((4/7)*u) <
        ∑ m ∈ eightPartials, w m * (1+u)^((f ∩ m).card) := by
  classical
  have reduce := mass_four_reduce w hpos hn hmass
  have hn' := reduce (fun _ => 1)
  simp only [mul_one, hn] at hn'
  have hed : ∑ e ∈ eightEdges, (1/7 - partialMarginal w e) = 0 := by
    rw [Finset.sum_sub_distrib, sum_marginals, hmass]
    norm_num [eight_edges_card]
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun e h =>
    sub_nonneg.mpr (hcap e h))).mp hed
  have hm' (f : Finset EdgeCode) (hf : f ∈ eightOutcomes) (e : EdgeCode) (hef : e ∈ f) :
      eightWeight w e = 1/7 := by
    have he' := he e (Finset.mem_biUnion.mpr ⟨f,hf,hef⟩)
    have hr := reduce (fun m => if e ∈ m then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at hr
    change (∑ m ∈ eightOutcomes, if e ∈ m then w m else 0) = 1/7
    rw [← hr]
    exact (sub_eq_zero.mp he').symm
  obtain ⟨f,hf,u,hu,hw⟩ := k8_perfect_law_obstruction w
    (fun m hm => hpos m (full_mem_partials hm)) hn'.symm hm'
  exact ⟨f,hf,u,hu,(reduce (fun m => (1+u)^((f∩m).card))).symm ▸ hw⟩

end PoissonRoute
