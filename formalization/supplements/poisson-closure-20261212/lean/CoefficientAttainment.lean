module
public import Poisson.Envelope

@[expose] public section
open scoped BigOperators

namespace PoissonMatching
variable {E : Type*} [DecidableEq E]

theorem compatibleWeight_masked_uniform
    (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    {H K : Finset E} (hKH : K ⊆ H) (hK : pairCompatible R K)
    (u : ℝ) (j : ℕ) :
    compatibleWeight H (pairCompatible R) (fun e => if e ∈ K then u else 0) j =
      (K.card.choose j : ℝ) * u^j := by
  classical
  unfold compatibleWeight
  have hrestrict :
      (∑ T ∈ H.powersetCard j,
        if pairCompatible R T then ∏ e ∈ T, (if e ∈ K then u else 0) else 0) =
      ∑ T ∈ K.powersetCard j,
        if pairCompatible R T then ∏ e ∈ T, (if e ∈ K then u else 0) else 0 := by
    symm
    apply Finset.sum_subset (Finset.powersetCard_mono hKH)
    intro T hT hn
    by_cases hc : pairCompatible R T
    · have hnot : ¬ T ⊆ K := by
        intro h
        exact hn (Finset.mem_powersetCard.mpr ⟨h,(Finset.mem_powersetCard.mp hT).2⟩)
      obtain ⟨e,he,hek⟩ := Finset.not_subset.mp hnot
      simp only [hc,ite_true]
      exact Finset.prod_eq_zero he (by simp [hek])
    · simp [hc]
  rw [hrestrict]
  have hterm :
      (∑ T ∈ K.powersetCard j,
        if pairCompatible R T then ∏ e ∈ T, (if e ∈ K then u else 0) else 0) =
      ∑ _T ∈ K.powersetCard j, u^j := by
    apply Finset.sum_congr rfl
    intro T hT
    obtain ⟨hTK,hcard⟩ := Finset.mem_powersetCard.mp hT
    have hc : pairCompatible R T := fun e he f hf hne => hK e (hTK he) f (hTK hf) hne
    simp only [hc,ite_true]
    have heq : (∏ e ∈ T, (if e ∈ K then u else 0)) = ∏ _e ∈ T, u :=
      Finset.prod_congr rfl (fun e he => by simp [hTK he])
    rw [heq]
    simp [hcard]
  rw [hterm]
  simp [Finset.card_powersetCard,nsmul_eq_mul]

/-- One activity assignment attains every weighted coefficient simultaneously. -/
theorem weighted_coefficient_simultaneous_attainment
    (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    {H K : Finset E} (hKH : K ⊆ H) (hK : pairCompatible R K)
    (hcard : 0 < K.card) (A : ℝ) (hA : 0 ≤ A) :
    ∃ a : E → ℝ, (∀ e, 0 ≤ a e) ∧ (∑ e ∈ H, a e) = A ∧
      ∀ j : ℕ, compatibleWeight H (pairCompatible R) a j =
        (K.card.choose j : ℝ) * (A/(K.card : ℝ))^j := by
  classical
  let u : ℝ := A/(K.card : ℝ)
  refine ⟨fun e => if e ∈ K then u else 0,?_,?_,?_⟩
  · intro e
    change 0 ≤ (if e ∈ K then u else 0)
    split_ifs <;> first | exact div_nonneg hA (Nat.cast_nonneg _) | exact le_rfl
  · have hs :
        (∑ e ∈ H, (if e ∈ K then u else 0)) =
        ∑ e ∈ K, (if e ∈ K then u else 0) :=
      (Finset.sum_subset hKH (fun e _ he => by simp [he])).symm
    rw [hs]
    simp only [Finset.sum_ite_mem,Finset.inter_self,Finset.sum_const,nsmul_eq_mul]
    have hk : (K.card : ℝ) ≠ 0 := by exact_mod_cast hcard.ne'
    dsimp [u]
    field_simp
  · intro j
    exact compatibleWeight_masked_uniform R hKH hK u j

end PoissonMatching
