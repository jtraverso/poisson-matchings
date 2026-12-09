/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.AsymmetricMass

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

/-- With strictly more than three caps of mass on four coordinates, every
coordinate is positive. A single unsaturated coordinate therefore carries
exactly the excess over three caps. -/
theorem eight_three_caps_shape (F : Finset (Block 4 2)) (hF : IsUnorderedPartition F)
    (z : Block 4 2 → ℝ) (c D : ℝ) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ c)
    (hZ : ∀ e, e ∉ F → z e = 0) (hm : (∑ e, z e) = D)
    (h₃ : 3*c < D) (h₄ : D < 4*c)
    (huniq : ∀ i j, 0 < z i → z i<c → 0 < z j → z j<c → i=j) :
    ∃ e ∈ F, ∀ j ∈ F, z j = if j=e then D-3*c else c := by
  classical
  have hc : F.card=4 := unorderedPartition_card (by decide) hF
  have hs : (∑ j ∈ F,z j) = D := (Finset.sum_subset (Finset.subset_univ _)
    (fun j _ h => hZ j h)).trans hm
  have hec (e) (he : e ∈ F) : (F.erase e).card=3 := by rw [Finset.card_erase_of_mem he,hc]
  have pos (e) (he : e ∈ F) : 0 < z e := by
    have hle := Finset.sum_le_sum (s:=F.erase e) (fun j _ => (hz j).2)
    rw [Finset.sum_const, hec e he, nsmul_eq_mul] at hle
    have heq := (Finset.sum_erase_add F z he).trans hs
    norm_num at hle
    linarith only [heq,hle,h₃]
  obtain ⟨e,he,hec'⟩ : ∃ e ∈ F, z e < c := by
    by_contra! h
    have eq := Finset.sum_congr (s₁:=F) rfl fun j hj => le_antisymm (hz j).2 (h j hj)
    rw [Finset.sum_const,hc,nsmul_eq_mul,hs] at eq
    norm_num at eq
    exact (lt_irrefl D) (h₄.trans_eq eq.symm)
  have filled (j) (hj : j ∈ F.erase e) : z j=c := by
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    apply le_antisymm (hz j).2
    by_contra! h
    exact hne (huniq j e (pos j hj') h (pos e he) hec')
  have full := Finset.sum_congr rfl filled
  rw [Finset.sum_const,hec e he,nsmul_eq_mul] at full
  norm_num at full
  have rem := (Finset.sum_erase_add F z he).trans hs
  refine ⟨e,he,fun j hj => ?_⟩
  by_cases h : j=e
  · subst j
    rw [ite_eq_left rfl]
    linarith only [full,rem]
  · rw [ite_eq_right h]
    exact filled j (Finset.mem_erase.mpr ⟨h,hj⟩)

end PoissonRoute
