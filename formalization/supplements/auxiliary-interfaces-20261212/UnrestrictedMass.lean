module
public import Poisson.UniformPartition

@[expose] public section

open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

/-- Matching laws compared against their own marginals, with no common-test
mean condition and no marginal cap. -/
def UnrestrictedAdmitsMass (r : ℕ) (μ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (M : Ω → Finset (Block r 2)),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, pairCompatible blockDisjoint (M i)) ∧
    (∑ i, w i * ((M i).card : ℝ)) = μ ∧
    ∀ a : Block r 2 → ℝ, (∀ e, 0 ≤ a e) →
      transform w M Finset.univ a ≤
        Real.exp (∑ e, inclusionMass w M {e} * a e)

theorem unrestricted_mass_le_rank {r : ℕ} {μ : ℝ}
    (h : UnrestrictedAdmitsMass r μ) : μ ≤ r := by
  obtain ⟨Ω, _, w, M, hw, hn, hM, hm, _⟩ := h
  rw [← hm]
  calc
    _ ≤ ∑ i, w i * (r : ℝ) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left
        (by exact_mod_cast block_rank_le (by decide : 0 < 2) _ (hM i)) (hw i)
    _ = r := by rw [← Finset.sum_mul, hn, one_mul]

theorem deterministic_matching_poisson {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E) (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) :
    transform (fun _ : Unit => (1 : ℝ)) (fun _ => F) Finset.univ a ≤
      Real.exp (∑ e, inclusionMass (fun _ : Unit => (1 : ℝ)) (fun _ => F) {e} * a e) := by
  classical
  simp only [transform, inclusionMass, Fintype.sum_unique, one_mul,
    Finset.singleton_subset_iff, ite_mul, one_mul, zero_mul]
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro e _
    split_ifs <;> linarith [ha e]
  · intro e _
    simpa only [add_comm] using Real.add_one_le_exp (if e ∈ F then a e else 0)

/-- A fixed perfect matching attains rank as its expected size and satisfies
the Poisson comparison with its actual deterministic marginals. -/
theorem unrestricted_mass_attains_rank (r : ℕ) : UnrestrictedAdmitsMass r r := by
  classical
  let F : Finset (Block r 2) := rowSample (Equiv.refl (Fin r × Fin 2))
  have hF : IsUnorderedPartition F := rowSample_partition _
  have hc : F.card = r := unorderedPartition_card (by decide : 0 < 2) hF
  refine ⟨Unit, inferInstance, (fun _ => 1), (fun _ => F), ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    norm_num
  · simp
  · intro _
    exact hF.1
  · simp [hc]
  · intro a ha
    exact deterministic_matching_poisson F a ha

/-- With neither common perfect-test means nor a cap, the maximum is exactly r. -/
theorem unrestricted_mass_isGreatest (r : ℕ) :
    IsGreatest {μ : ℝ | UnrestrictedAdmitsMass r μ} (r : ℝ) :=
  ⟨unrestricted_mass_attains_rank r, fun _ h => unrestricted_mass_le_rank h⟩

end PoissonRoute

#print axioms PoissonRoute.unrestricted_mass_isGreatest
