/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.VarianceMass

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

private abbrev H₈ : Finset EightBlock := Finset.univ

private theorem mass_negative_activity (x : EightBlock → ℝ) (hx : ∀ e, 0 ≤ x e) :
    transform rowWeight rowSample H₈ (fun e => -x e) ≤
      1 - (∑ e, x e)/7 + 3*(∑ e, x e)^2/280 + (∑ e, x e)^4/26880 := by
  classical
  let D := pairCompatible (blockDisjoint (m := 4) (q := 2))
  let A := compatibleWeight H₈ D x
  let B := fun r => 1 / ∏ i ∈ Finset.range r, blockProfile 2 4 i
  have hinc (T : Finset EightBlock) (_h : T ⊆ H₈) :
      inclusionMass rowWeight rowSample T = if D T then B T.card else 0 :=
    blocks_inclusionMass (by decide) T
  have hnonneg (r : ℕ) : 0 ≤ A r :=
    Finset.sum_nonneg fun T _ => by
      split_ifs
      · exact Finset.prod_nonneg fun e _ => hx e
      · exact le_rfl
  have hbound (r : ℕ) : A r ≤ ((4:ℕ).choose r : ℝ)*((∑ e, x e)/4)^r := by
    simpa only [H₈, Nat.cast_ofNat] using
      weighted_clique_bound blockDisjoint H₈ 4 r (fun T _ h => block_rank_le (by decide) T h) x hx
  have hsign (r : ℕ) :
      compatibleWeight H₈ D (fun e => -x e) r = (-1:ℝ)^r * A r := by
    simp only [A,compatibleWeight]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    split_ifs <;> simp [Finset.prod_neg, (Finset.mem_powersetCard.mp hT).2]
  have a0 : A 0 = 1 := by simp [A, compatibleWeight, D, pairCompatible]
  have a1 : A 1 = ∑ e, x e := by
    have hs (e : EightBlock) : D {e} := by
      intro i hi j hj h
      exact (h ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
    simp [A, compatibleWeight, Finset.powersetCard_one, hs, H₈]
  rw [transform_by_rank rowWeight rowSample H₈ _ D B hinc]
  simp_rw [hsign]
  have trunc : (∑ r ∈ Finset.range (H₈.card+1), B r * ((-1:ℝ)^r*A r)) =
      ∑ r ∈ Finset.range 5, B r * ((-1:ℝ)^r*A r) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by rw [Finset.card_univ, eight_card_edges]; decide))
    intro r _ hr
    have hgt : 4 < r := by simp only [Finset.mem_range, not_lt] at hr; omega
    have hz : A r = 0 := le_antisymm (by simpa [Nat.choose_eq_zero_of_lt hgt] using hbound r) (hnonneg r)
    simp [hz]
  rw [trunc]
  norm_num [Finset.sum_range_succ, B, Finset.prod_range_succ, blockProfile, a0, a1, Nat.choose]
  have h2 := hbound 2
  have h4 := hbound 4
  norm_num [Nat.choose] at h2 h4
  linarith only [h2,h4,hnonneg 3]

private noncomputable abbrev slope : ℝ := 34793/20000
private noncomputable abbrev expCap : ℝ := 78393/25000

private theorem exp_individual {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1/7) :
    Real.exp (-2*d) ≤ 1-slope*d := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-2/7:ℝ))
    (show 0 ≤ 1-7*d by linarith) (show 0 ≤ 7*d by positivity) (show 1-7*d+7*d=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
  rw [show 7*d*(-2/7) = -2*d by ring] at h
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ (2/7 : ℝ) by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hh : Real.exp (-2/7) ≤ (1-slope/7) := by
    rw [show (-2/7:ℝ) = -(2/7) by ring, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    norm_num [slope] at *
    linarith only [he]
  have hprod := mul_le_mul_of_nonneg_left hh (show 0 ≤ 7*d by positivity)
  dsimp [slope] at hprod ⊢
  linarith only [h,hprod]

private theorem exp_eight_sevenths : Real.exp (8/7) ≤ expCap := by
  have he := Real.exp_bound' (x := (4/7:ℝ)) (n := 9) (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hs := mul_self_le_mul_self (Real.exp_pos (4/7)).le he
  rw [show (8/7:ℝ)=(4/7)+(4/7) by ring, Real.exp_add]
  norm_num [expCap] at *
  linarith only [hs]

private theorem three_base_row (S : Finset EightBlock) (hS : pairCompatible blockDisjoint S) :
    23/7 - (106/105)*(4-(S.card : ℝ)) ≤
      ∑ σ : EightTestPerm, rowWeight σ * (3:ℝ)^((S ∩ rowSample σ).card) := by
  have ht := eight_uniform_hitting_polynomial S hS 2
  norm_num only [show (1+2:ℝ)=3 by norm_num] at ht
  rw [ht]
  have hs := block_rank_le (by decide : 0 < 2) S hS
  generalize hk : S.card = k at *
  interval_cases k <;> norm_num [blockProfile, Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose]

/-- An activity constraint factors through a negative-activity transform
of the marginal deficits, with specified total weight. -/
theorem eight_activity_chord_comparison {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (u b E a k : ℝ) (hb : 0 ≤ b)
    (hchord : ∀ d : ℝ, 0 ≤ d → d ≤ 1/7 → Real.exp (-u*d) ≤ 1-b*d)
    (hexp : Real.exp (u*(4/7)) ≤ E)
    (hlayer : ∀ S : Finset EightBlock, pairCompatible blockDisjoint S →
      a-k*(4-(S.card:ℝ)) ≤ ∑ σ : EightTestPerm, rowWeight σ*(1+u)^((S ∩ rowSample σ).card))
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (1+u)^(((M i) ∩ F).card)) ≤
        Real.exp (u * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    let D := 4-∑ i, w i*((M i).card:ℝ)
    ∃ x : EightBlock → ℝ, (∀ e, 0 ≤ x e) ∧ 0 ≤ D ∧ (∑ e, x e) = b*D ∧
      a-k*D ≤ E*transform rowWeight rowSample Finset.univ (fun e => -x e) := by
  classical
  let μ := ∑ i, w i * ((M i).card : ℝ)
  let p := fun e : EightBlock => ∑ i, if e ∈ M i then w i else 0
  let d := fun e : EightBlock => 1/7 - p e
  let x := fun e : EightBlock => b*d e
  let D := ∑ e, d e
  have hd₀ (e : EightBlock) : 0 ≤ d e := sub_nonneg.mpr (hcap e)
  have hd₁ (e : EightBlock) : d e ≤ 1/7 := by
    apply sub_le_self
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hw]
  have hx (e : EightBlock) : 0 ≤ x e := mul_nonneg hb (hd₀ e)
  have hwσ (σ : EightTestPerm) : 0 ≤ rowWeight σ := by unfold rowWeight; positivity
  have hd : D = 4-μ := by
    have hp : (∑ e, p e) = μ := by
      simpa only [μ,Finset.inter_univ] using (eight_hit_sum_by_edges w M Finset.univ).symm
    simp only [D,d,Finset.sum_sub_distrib,hp]
    rw [Finset.sum_const,Finset.card_univ,eight_card_edges]
    norm_num
  have hsumx : (∑ e, x e) = b*D := by simp only [x,D,Finset.mul_sum]
  have hrow (σ : EightTestPerm) :
      Real.exp (u*∑ i, w i * ((M i ∩ rowSample σ).card : ℝ)) ≤
      E * ∏ e ∈ rowSample σ, (1-x e) := by
    let F := rowSample σ
    have hcard : F.card = 4 := unorderedPartition_card (by decide) (rowSample_partition σ)
    have hmean : (∑ i, w i * ((M i ∩ F).card : ℝ)) = 4/7 - ∑ e ∈ F, d e := by
      rw [eight_hit_sum_by_edges]
      simp only [d,Finset.sum_sub_distrib,Finset.sum_const,hcard]
      norm_num
      ring
    change Real.exp (u*∑ i, w i * ((M i ∩ F).card : ℝ)) ≤ _
    rw [hmean, show u*(4/7-∑ e ∈ F, d e) = u*(4/7)+∑ e ∈ F, -u*d e by rw [← Finset.mul_sum]; ring,
      Real.exp_add,Real.exp_sum]
    exact mul_le_mul hexp
      (Finset.prod_le_prod₀ (fun e _ => (Real.exp_pos _).le) (fun e _ => hchord _ (hd₀ e) (hd₁ e)))
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) ((Real.exp_pos _).le.trans hexp)
  have upper (σ : EightTestPerm) := (htest _ (rowSample_partition σ)).trans (hrow σ)
  have hu := Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
    mul_le_mul_of_nonneg_left (upper σ) (hwσ σ)
  have heq : (∑ σ : EightTestPerm, rowWeight σ*(E*∏ e ∈ rowSample σ, (1-x e))) =
      E * transform rowWeight rowSample (Finset.univ : Finset EightBlock) (fun e => -x e) := by
    unfold transform
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have he : (∏ e ∈ (Finset.univ : Finset EightBlock), (1+if e ∈ rowSample σ then -x e else 0)) =
        ∏ e ∈ rowSample σ, (1-x e) := by
      calc
        _ = ∏ e ∈ (Finset.univ : Finset EightBlock), if e ∈ rowSample σ then (1-x e) else 1 := by
          refine Finset.prod_congr rfl fun e _ => ?_
          by_cases h : e ∈ rowSample σ <;> simp [h,sub_eq_add_neg]
        _ = _ := by rw [← Finset.prod_filter]; simp
    rw [he]
    ring
  rw [heq] at hu
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hlayer (M i) (hM i)) (hw i)
  rw [← eight_exchange_sums] at hl
  have hlo : (∑ i, w i * (a-k*(4-((M i).card:ℝ)))) =
      a-k*D := by
    rw [hd]
    simp_rw [show ∀ i, w i * (a-k*(4-((M i).card:ℝ))) =
      (a-4*k)*w i+k*(w i*((M i).card:ℝ)) by intro i; ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn]
    dsimp [μ]
    ring
  rw [hlo] at hl
  exact ⟨x,hx, by rw [← hd]; exact Finset.sum_nonneg fun e _ => hd₀ e,
    by rw [← hd]; exact hsumx, by rw [← hd]; exact hl.trans hu⟩


/-- The activity-two constraint factors through a negative-activity transform
of the marginal deficits, with specified total weight. -/
theorem eight_capped_activity_two_comparison {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (3:ℝ)^(((M i) ∩ F).card)) ≤
        Real.exp (2 * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    let D := 4-∑ i, w i*((M i).card:ℝ)
    ∃ x : EightBlock → ℝ, (∀ e, 0 ≤ x e) ∧ 0 ≤ D ∧ (∑ e, x e) = (34793/20000)*D ∧
      23/7-(106/105)*D ≤ (78393/25000)*transform rowWeight rowSample Finset.univ (fun e => -x e) := by
  apply eight_activity_chord_comparison w M hw hn hM hcap 2 slope expCap (23/7) (106/105)
    (by norm_num [slope]) (fun _ => exp_individual)
  · simpa only [show (2*(4/7):ℝ)=8/7 by norm_num] using exp_eight_sevenths
  · norm_num only [show (1+2:ℝ)=3 by norm_num]
    exact three_base_row
  · norm_num only [show (1+2:ℝ)=3 by norm_num]
    exact htest

/-- A single comparison at activity two on every perfect test, with that test's
actual mean, forces a strict loss of 66/125 below the full matching size. -/
theorem eight_capped_poisson_mass_edge_chord {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (3:ℝ)^(((M i) ∩ F).card)) ≤
        Real.exp (2 * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    (∑ i, w i * ((M i).card : ℝ)) < 434/125 := by
  classical
  let μ := ∑ i, w i*((M i).card:ℝ)
  let D := 4-μ
  obtain ⟨x,hx,hD₀,hsumx,h⟩ := eight_capped_activity_two_comparison w M hw hn hM hcap htest
  change 0 ≤ D at hD₀
  change (∑ e, x e) = slope*D at hsumx
  change 23/7-(106/105)*D ≤ expCap*transform rowWeight rowSample H₈ (fun e => -x e) at h
  have hh := h.trans (mul_le_mul_of_nonneg_left (mass_negative_activity x hx)
    (show 0 ≤ expCap by norm_num [expCap]))
  rw [hsumx] at hh
  change μ < 434/125
  by_contra! hbad
  have hD₁ : D ≤ 66/125 := by dsimp [D]; linarith only [hbad]
  let z := slope * D
  let zmax := slope * (66/125)
  have hz₀ : 0 ≤ z := mul_nonneg (by norm_num [slope]) hD₀
  have hz₁ : z ≤ zmax := mul_le_mul_of_nonneg_left hD₁ (by norm_num [slope])
  have hq : z^2 ≤ zmax*z := by simpa [pow_two] using mul_le_mul_of_nonneg_right hz₁ hz₀
  have hf : z^4 ≤ zmax^3*z := by
    rw [show z^4 = z^3*z by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz₀ hz₁ 3) hz₀
  have margin := CertoArithmetic.eightEdgeChordMargin D (z^2) (z^4) hD₁ hq hf
  change _ ≤ expCap*(1-z/7+3*z^2/280+z^4/26880) at hh
  change _ ≤ (23/7-(106/105)*D)-expCap*(1-z/7+3*z^2/280+z^4/26880) at margin
  linarith only [margin, hh]

end PoissonRoute
