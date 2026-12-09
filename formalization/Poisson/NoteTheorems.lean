/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.Contact
import all Poisson.FinalConstruction

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

/-- The common mean of all perfect tests is determined by the total expected size. -/
theorem eight_common_test_mean {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2)) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    {c : ℝ} (hc : ∀ F, IsUnorderedPartition F →
      (∑ e ∈ F, inclusionMass w M {e}) = c) :
    c = (∑ i, w i * ((M i).card : ℝ))/7 := by
  classical
  have h (F : Finset (Block 4 2)) (hF : IsUnorderedPartition F) :
      (∑ i, w i * (((M i) ∩ F).card : ℝ)) = c := by
    rw [eight_hit_sum_by_edges]
    simpa [inclusionMass] using hc F hF
  calc
    c = ∑ σ : Equiv.Perm (Fin 4 × Fin 2), rowWeight σ *
          ∑ i, w i * ((M i ∩ rowSample σ).card : ℝ) := by
      simp_rw [h _ (rowSample_partition _), ← Finset.sum_mul, eight_sum_row_weights, one_mul]
    _ = _ := by
      rw [eight_exchange_sums]
      simp_rw [eight_mean_hit_row _ (hM _), mul_div_assoc', ← Finset.sum_div]

/-- Every admissible finite matching law with common perfect-test means obeys
the scalar ray bound at its own expected mass. -/
theorem eight_common_mean_ray {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hc : ∃ c : ℝ, ∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = c)
    (hP : ∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
      Real.exp (∑ e, inclusionMass w M {e} * a e)) :
    ∀ u : ℝ, 0 ≤ u → eightLayerRay (∑ i, w i * ((M i).card : ℝ)) u ≤
      Real.exp ((∑ i, w i * ((M i).card : ℝ))*u/7) := by
  classical
  obtain ⟨c,hc⟩ := hc
  have hmean := eight_common_test_mean w M hM hc
  intro u hu
  apply eight_layer_ray_forced w M hw hn hM u hu
  intro F hF
  let p := fun e : Block 4 2 => inclusionMass w M {e}
  have hc' : (∑ e ∈ F, p e) = c := hc F hF
  have h := hP (fun e => if e ∈ F then u else 0)
    (fun e => by split <;> first | exact hu | exact le_rfl)
  rw [indicator_perfect_test] at h
  refine h.trans_eq (congrArg Real.exp ?_)
  change (∑ e, p e * (if e ∈ F then u else 0)) = _
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.sum_mul, hc', hmean]
  ring

/-- The attained maximum over finite laws with common perfect-test means and
their own marginal Poisson comparison. The optimizer has uniform marginals;
the upper bound applies even without individual edge caps. The same witness has
the unique positive contact and slope displayed here. -/
theorem eight_common_mean_optimum_contact :
    ∃ θ t : ℝ,
      ((3256263243110/10^12 : ℝ) ≤ θ ∧ θ < 3256263243111/10^12) ∧
      ((1581109654113/10^12 : ℝ) ≤ t ∧ t ≤ 1581109654177/10^12) ∧
      (∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)),
        (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, pairCompatible blockDisjoint (M i)) →
        (∃ c : ℝ, ∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = c) →
        (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
          Real.exp (∑ e, inclusionMass w M {e} * a e)) →
        (∑ i, w i * ((M i).card : ℝ)) ≤ θ) ∧
      (∃ (w : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → ℝ)
        (M : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → Finset (Block 4 2)),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, pairCompatible blockDisjoint (M i)) ∧
        (∀ e : Block 4 2, inclusionMass w M {e} = θ/28) ∧
        (∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = θ/7) ∧
        (∑ i, w i * ((M i).card : ℝ)) = θ ∧
        (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
          Real.exp (∑ e, inclusionMass w M {e} * a e))) ∧
      (∀ u : ℝ, 0 < u →
        (1+θ*u/7+(3*θ-6)*u^2/35+(3*θ-8)*u^3/105+(θ-3)*u^4/105 = Real.exp (θ*u/7) ↔ u=t)) ∧
      θ/7 + 2*((3*θ-6)/35)*t + 3*((3*θ-8)/105)*t^2 + 4*((θ-3)/105)*t^3 =
        (θ/7)*Real.exp (θ*t/7) := by
  obtain ⟨θ,⟨lo,hi,hLaw⟩,_⟩ := eight_uniform_law_threshold
  have h3 : 3 ≤ θ := (by norm_num : (3:ℝ) ≤ 3256263243110/10^12).trans lo
  have h4 : θ ≤ 4 := hi.le.trans (by norm_num)
  have scalar (m : ℝ) (hm : 3 ≤ m) (hm' : m ≤ 4) :=
    (eight_uniform_mass_criterion m hm hm').symm.trans (hLaw m hm hm')
  obtain ⟨t,tl,tr,unique,slope⟩ := eight_threshold_unique_contact scalar
  refine ⟨θ,t,⟨lo,hi⟩,⟨tl,tr⟩,?_,?_,unique,slope⟩
  · intro Ω _ w M hw hn hM hc hP
    let μ := ∑ i, w i * ((M i).card : ℝ)
    change μ ≤ θ
    rcases le_total μ 3 with small | large
    · exact small.trans h3
    have hμ : μ ≤ 4 := calc
      _ ≤ ∑ i, w i * (4:ℝ) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (by exact_mod_cast block_rank_le (by decide : 0 < 2) _ (hM i)) (hw i)
      _ = _ := by rw [← Finset.sum_mul, hn, one_mul]
    exact (scalar μ large hμ).mp (eight_common_mean_ray w M hw hn hM hc hP)
  · obtain ⟨w,M,hw,hn,hM,hp,hm,hP⟩ := (hLaw θ h3 h4).mpr le_rfl
    refine ⟨w,M,hw,hn,hM,hp,?_,hm,fun a ha => ?_⟩
    · intro F hF
      have hcard : F.card = 4 := unorderedPartition_card (by decide : 0 < 2) hF
      simp only [hp, Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast
      ring
    · simpa only [hp, ← Finset.mul_sum] using hP a ha

end PoissonRoute
