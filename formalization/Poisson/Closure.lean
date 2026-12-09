/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.Precision
public import Poisson.MassThreshold

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

/-- Exact feasible interval for normalized finite matching laws with uniform
marginals on eight vertices, with a rational bracket on its attained endpoint. -/
theorem eight_uniform_law_threshold :
    ∃! θ : ℝ, (3256263243110/10^12:ℝ) ≤ θ ∧ θ < 3256263243111/10^12 ∧
      ∀ μ : ℝ, 3 ≤ μ → μ ≤ 4 →
        ((∃ (w : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → ℝ)
      (M : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → Finset (Block 4 2)),
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω)=1 ∧ (∀ ω, pairCompatible blockDisjoint (M ω)) ∧
      (∀ e : Block 4 2, inclusionMass w M {e}=μ/28) ∧ (∑ ω, w ω*((M ω).card:ℝ))=μ ∧
      (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
        transform w M Finset.univ a ≤ Real.exp ((μ/28)*∑ e, a e))) ↔ μ ≤ θ) := by
  obtain ⟨θ,⟨h3,h4,h⟩,uniq⟩ := eight_uniform_feasible_mass_threshold
  have hl := (h (3256263243110/10^12) (by norm_num) (by norm_num)).mp eight_precision_feasible
  have hu : θ < 3256263243111/10^12 := by
    by_contra! hb
    have row := (h θ h3 h4).mpr le_rfl (1581109654/10^9) (by norm_num)
    exact (not_lt_of_ge row) (eight_precision_obstruction h4 hb)
  refine ⟨θ, ⟨hl,hu,fun μ hm hM => (eight_uniform_mass_criterion μ hm hM).trans (h μ hm hM)⟩, ?_⟩
  rintro y ⟨yl,yu,hy⟩
  apply uniq
  exact ⟨le_trans (by norm_num) yl, le_trans yu.le (by norm_num),
    fun μ hm hM => (eight_uniform_mass_criterion μ hm hM).symm.trans (hy μ hm hM)⟩

end PoissonRoute
