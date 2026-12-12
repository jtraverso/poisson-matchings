module
public import Poisson.GeneralMassLaw
public import Poisson.UniformPartition

@[expose] public section
open scoped BigOperators

namespace PoissonRoute
variable {r : ℕ}

theorem general_layer_full_card_iff_none (ω : LayerSample r) :
    (generalLayerEdges ω).card = r ↔ ω.2 = none := by
  classical
  rcases ω with ⟨σ,o⟩
  have hcard := unorderedPartition_card (by decide : 0 < 2) (rowSample_partition σ)
  cases o with
  | none => simpa [generalLayerEdges] using hcard
  | some v =>
      simp only [Option.some_ne_none,iff_false]
      change ((rowSample σ).filter (fun e => v ∉ e.val)).card ≠ r
      intro h
      have hall := Finset.card_filter_eq_iff.mp (h.trans hcard.symm)
      have hv : v ∈ (rowSample σ).biUnion Subtype.val := by
        rw [(rowSample_partition σ).2]
        exact Finset.mem_univ v
      obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
      exact hall e he hve

/-- The probability of retaining all r edges is the mass excess over r-1. -/
theorem general_layer_retained_all_probability (μ : ℝ) :
    (∑ ω : LayerSample r,
      if (generalLayerEdges ω).card = r then generalLayerWeight μ ω else 0) =
        μ-((r:ℝ)-1) := by
  classical
  simp_rw [general_layer_full_card_iff_none]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option,Option.some_ne_none,
    ite_false,ite_true,Finset.sum_const_zero,add_zero]
  change (∑ σ : Equiv.Perm (Fin r × Fin 2),
    rowWeight σ*(μ-((r:ℝ)-1))) = _
  rw [← Finset.sum_mul]
  have hn : (∑ σ : Equiv.Perm (Fin r × Fin 2), rowWeight σ : ℝ) = 1 := by
    have hp : (Fintype.card (Equiv.Perm (Fin r × Fin 2)) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [rowWeight,Nat.card_eq_fintype_card,nsmul_eq_mul,hp]
  rw [hn,one_mul]

end PoissonRoute
