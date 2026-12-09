/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Poisson.FinalUpper
import all Poisson.Envelope

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

private noncomputable def fourTerm (a b c d : ℝ) : ℝ :=
  3*(a*b+a*c+a*d+b*c+b*d+c*d) - (a*b*c+a*b*d+a*c*d+b*c*d) + a*b*c*d

private noncomputable def sharpTerm (z : ℝ) : ℝ := fourTerm (z/4) (z/4) (z/4) (z/4)

private theorem smooth_pair {a b c d : ℝ} (hcd : 0 ≤ (c-1)*(d-1)) :
    fourTerm a b c d ≤ fourTerm ((a+b)/2) ((a+b)/2) c d := by
  have hp := mul_nonneg (sq_nonneg (a-b)) (add_nonneg (by norm_num : (0:ℝ) ≤ 2) hcd)
  unfold fourTerm
  linarith only [hp]

private theorem smooth_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 ≤ (c-1)*(d-1)) :
    fourTerm a b c d ≤ sharpTerm (a+b+c+d) := by
  let x := (a+b)/2
  let y := (c+d)/2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have h₁ := smooth_pair (a := a) (b := b) hcd
  have h₂ := smooth_pair (a := c) (b := d) (mul_self_nonneg (x-1))
  change fourTerm a b c d ≤ fourTerm x x c d at h₁
  change fourTerm c d x x ≤ fourTerm y y x x at h₂
  have hgain := mul_nonneg (sq_nonneg (x-y))
    (show 0 ≤ (x+y-4)^2+4*x*y+8 by positivity)
  have heq : (a+b+c+d)/4 = (x+y)/2 := by dsimp [x,y]; ring
  rw [sharpTerm,heq]
  unfold fourTerm at *
  linarith only [h₁,h₂,hgain]

private theorem four_term_max {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    fourTerm a b c d ≤ sharpTerm (a+b+c+d) := by
  by_cases hcd : 0 ≤ (c-1)*(d-1)
  · exact smooth_four ha hb hc hd hcd
  by_cases hbd : 0 ≤ (b-1)*(d-1)
  · have h := smooth_four ha hc hb hd hbd
    rw [show a+c+b+d=a+b+c+d by ring] at h
    unfold fourTerm at h ⊢
    linarith only [h]
  have hbc : 0 ≤ (b-1)*(c-1) := by
    rcases le_total 0 (d-1) with hd'|hd'
    · apply mul_nonneg_of_nonpos_of_nonpos
      · by_contra! h; exact hbd (mul_nonneg h.le hd')
      · by_contra! h; exact hcd (mul_nonneg h.le hd')
    · apply mul_nonneg
      · by_contra! h; exact hbd (mul_nonneg_of_nonpos_of_nonpos h.le hd')
      · by_contra! h; exact hcd (mul_nonneg_of_nonpos_of_nonpos h.le hd')
  have h := smooth_four ha hd hb hc hbc
  rw [show a+d+b+c=a+b+c+d by ring] at h
  unfold fourTerm at h ⊢
  linarith only [h]

private noncomputable def signedHigh (H : Finset EightBlock) (x : EightBlock → ℝ) : ℝ := by
  classical
  let W := compatibleWeight H (pairCompatible blockDisjoint) x
  exact 3*W 2-W 3+W 4

private theorem fin_four {a b c d : EightBlock} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (x : EightBlock → ℝ) :
    let H : Finset EightBlock := {a,b,c,d}
    3*elementaryWeight H x 2 - elementaryWeight H x 3 + elementaryWeight H x 4 =
      fourTerm (x a) (x b) (x c) (x d) := by
  classical
  have hA : a ∉ ({b,c,d} : Finset EightBlock) := by simp [hab,hac,had]
  have hB : b ∉ ({c,d} : Finset EightBlock) := by simp [hbc,hbd]
  have hC : c ∉ ({d} : Finset EightBlock) := by simp [hcd]
  have hD : d ∉ (∅ : Finset EightBlock) := by simp
  have hZ (T : Finset EightBlock) : elementaryWeight T x 0 = 1 := by simp [elementaryWeight]
  have hem (i : ℕ) : elementaryWeight ∅ x (i+1) = 0 := by
    unfold elementaryWeight
    rw [Finset.powersetCard_eq_empty.mpr (by simp)]
    exact Finset.sum_empty
  have step (u : EightBlock) (S : Finset EightBlock) (h : u ∉ S) :
      elementaryWeight (insert u S) x 1 = elementaryWeight S x 1+x u*elementaryWeight S x 0 ∧
      elementaryWeight (insert u S) x 2 = elementaryWeight S x 2+x u*elementaryWeight S x 1 ∧
      elementaryWeight (insert u S) x 3 = elementaryWeight S x 3+x u*elementaryWeight S x 2 ∧
      elementaryWeight (insert u S) x 4 = elementaryWeight S x 4+x u*elementaryWeight S x 3 :=
    ⟨elementary_insert S h x 0,elementary_insert S h x 1,
     elementary_insert S h x 2,elementary_insert S h x 3⟩
  obtain ⟨a1,a2,a3,a4⟩ := step a _ hA
  obtain ⟨b1,b2,b3,b4⟩ := step b _ hB
  obtain ⟨c1,c2,c3,c4⟩ := step c _ hC
  obtain ⟨d1,d2,d3,d4⟩ := step d _ hD
  have singleton_eq : insert d (∅ : Finset EightBlock) = {d} := by simp
  rw [singleton_eq] at d1 d2 d3 d4
  have e1 : elementaryWeight ∅ x 1 = 0 := hem 0
  have e2 : elementaryWeight ∅ x 2 = 0 := hem 1
  have e3 : elementaryWeight ∅ x 3 = 0 := hem 2
  have e4 : elementaryWeight ∅ x 4 = 0 := hem 3
  dsimp only
  simp only [a2,a3,a4,b1,b2,b3,b4,c1,c2,c3,c4,d1,d2,d3,d4,hZ,e1,e2,e3,e4,fourTerm]
  ring

private theorem clique_high (H : Finset EightBlock) (x : EightBlock → ℝ)
    (hH : pairCompatible blockDisjoint H) (hx : ∀ e, 0 ≤ x e) :
    signedHigh H x ≤ sharpTerm (∑ e ∈ H, x e) := by
  classical
  obtain ⟨K,hHK,_,hn⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ H)
    (block_rank_le (by decide : 0 < 2) H hH) (by rw [Finset.card_univ,eight_card_edges]; decide)
  let y := fun e => if e ∈ H then x e else 0
  have hy (e) : 0 ≤ y e := by dsimp [y]; split_ifs <;> simp [hx]
  have zeroOutside (e) (h : e ∉ H) : y e = 0 := by simp [y,h]
  have equalOn (e) (h : e ∈ H) : y e = x e := by simp [y,h]
  have hsum : (∑ e ∈ K, y e) = ∑ e ∈ H, x e := by
    calc
      _ = ∑ e ∈ H, y e := (Finset.sum_subset hHK fun e _ he => zeroOutside e he).symm
      _ = _ := Finset.sum_congr rfl equalOn
  have hcoeff (r : ℕ) : compatibleWeight H (pairCompatible blockDisjoint) x r = elementaryWeight K y r := by
    unfold compatibleWeight elementaryWeight
    calc
      _ = ∑ T ∈ H.powersetCard r, ∏ e ∈ T, y e := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTH := (Finset.mem_powersetCard.mp hT).1
        have hc : pairCompatible blockDisjoint T := fun i hi j hj he => hH i (hTH hi) j (hTH hj) he
        rw [ite_eq_left hc]
        exact Finset.prod_congr rfl fun e he => (equalOn e (hTH he)).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.powersetCard_mono hHK)
        intro T hT h
        have hTH : ¬T ⊆ H := fun hh => h (Finset.mem_powersetCard.mpr ⟨hh,(Finset.mem_powersetCard.mp hT).2⟩)
        obtain ⟨e,he,hout⟩ := Finset.not_subset.mp hTH
        exact Finset.prod_eq_zero he (zeroOutside e hout)
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hK⟩ := Finset.card_eq_four.mp hn
  dsimp [signedHigh]
  rw [hcoeff,hcoeff,hcoeff,hK,fin_four hab hac had hbc hbd hcd,←hsum,hK]
  simp only [hK] at hsum
  have hsum' : (∑ e ∈ ({a,b,c,d} : Finset EightBlock), y e) = y a+y b+y c+y d := by
    simp [hab,hac,had,hbc,hbd,hcd]; ring
  rw [hsum']
  exact four_term_max (hy a) (hy b) (hy c) (hy d)

private theorem signed_high_bound (H : Finset EightBlock) (x : EightBlock → ℝ)
    (hx : ∀ e, 0 ≤ x e) :
    signedHigh H x ≤ sharpTerm (∑ e ∈ H, x e) := by
  classical
  induction H using Finset.strongInductionOn generalizing x with
  | _ H ih =>
    by_cases hH : pairCompatible blockDisjoint H
    · exact clique_high H x hH hx
    unfold pairCompatible at hH
    push Not at hH
    obtain ⟨i,hi,j,hj,hne,hR⟩ := hH
    by_cases h0 : x i+x j=0
    · have hzi : x i = 0 := by linarith only [hx i,hx j,h0]
      have hs := Finset.sum_erase_add H x hi
      rw [hzi,add_zero] at hs
      have h := ih (H.erase i) (Finset.erase_ssubset hi) x hx
      dsimp [signedHigh] at *
      simp only [weight_erase_zero _ x H _ hzi, hs] at ⊢ h
      exact h
    have hp : 0 < x i+x j := lt_of_le_of_ne (add_nonneg (hx i) (hx j)) (Ne.symm h0)
    have hs₁ := sum_merge_erase H x hi hj hne
    have hs₂ := sum_merge_erase H x hj hi hne.symm
    have h₁ := ih (H.erase j) (Finset.erase_ssubset hj) _ (merge_nonneg x hx i j)
    have h₂ := ih (H.erase i) (Finset.erase_ssubset hi) _ (merge_nonneg x hx j i)
    rw [hs₁] at h₁
    rw [hs₂] at h₂
    apply le_of_mul_le_mul_left _ hp
    have hsum := add_le_add (mul_le_mul_of_nonneg_left h₁ (hx i)) (mul_le_mul_of_nonneg_left h₂ (hx j))
    dsimp only [signedHigh] at hsum ⊢
    have hi₂ := compress_identity blockDisjoint H x 2 hne hR
    have hi₃ := compress_identity blockDisjoint H x 3 hne hR
    have hi₄ := compress_identity blockDisjoint H x 4 hne hR
    linarith only [hsum,hi₂,hi₃,hi₄]

/-- Exact negative-activity envelope on K₈ for any nonnegative total weight.
The next theorem exhibits equality on every perfect test. -/
theorem eight_negative_activity_upper (x : Block 4 2 → ℝ) (hx : ∀ e, 0 ≤ x e) :
    let z := ∑ e, x e
    transform rowWeight rowSample Finset.univ (fun e => -x e) ≤
      1-z/7+3*z^2/280-z^3/1680+z^4/26880 := by
  classical
  dsimp only
  let D := pairCompatible (blockDisjoint (m := 4) (q := 2))
  let A := compatibleWeight (Finset.univ : Finset EightBlock) D x
  let B := fun r => 1 / ∏ i ∈ Finset.range r, blockProfile 2 4 i
  have hinc (T : Finset EightBlock) (_h : T ⊆ (Finset.univ : Finset EightBlock)) :
      inclusionMass rowWeight rowSample T = if D T then B T.card else 0 :=
    blocks_inclusionMass (by decide) T
  have hnonneg (r : ℕ) : 0 ≤ A r :=
    Finset.sum_nonneg fun T _ => by
      split_ifs
      · exact Finset.prod_nonneg fun e _ => hx e
      · exact le_rfl
  have hbound (r : ℕ) : A r ≤ ((4:ℕ).choose r : ℝ)*((∑ e, x e)/4)^r := by
    simpa only [Nat.cast_ofNat] using
      weighted_clique_bound blockDisjoint (Finset.univ : Finset EightBlock) 4 r (fun T _ h => block_rank_le (by decide) T h) x hx
  have hsign (r : ℕ) :
      compatibleWeight (Finset.univ : Finset EightBlock) D (fun e => -x e) r = (-1:ℝ)^r * A r := by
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
    simp [A, compatibleWeight, Finset.powersetCard_one, hs]
  rw [transform_by_rank rowWeight rowSample (Finset.univ : Finset EightBlock) _ D B hinc]
  simp_rw [hsign]
  have trunc : (∑ r ∈ Finset.range ((Finset.univ : Finset EightBlock).card+1), B r * ((-1:ℝ)^r*A r)) =
      ∑ r ∈ Finset.range 5, B r * ((-1:ℝ)^r*A r) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by rw [Finset.card_univ, eight_card_edges]; decide))
    intro r _ hr
    have hgt : 4 < r := by simp only [Finset.mem_range, not_lt] at hr; omega
    have hz : A r = 0 := le_antisymm (by simpa [Nat.choose_eq_zero_of_lt hgt] using hbound r) (hnonneg r)
    simp [hz]
  rw [trunc]
  norm_num [Finset.sum_range_succ, B, Finset.prod_range_succ, blockProfile, a0, a1, Nat.choose]
  have hs := signed_high_bound Finset.univ x hx
  change 3*A 2-A 3+A 4 ≤ sharpTerm (∑ e,x e) at hs
  unfold sharpTerm fourTerm at hs
  linarith only [hs]

/-- A bound for the Laplace transform that retains each edge's activity. -/
theorem eight_weighted_laplace_upper (v : Block 4 2 → ℝ) (hv : ∀ e, 0 ≤ v e)
    (t : ℝ) (ht : 0 ≤ t) :
    let z := ∑ e : Block 4 2, (1-Real.exp (-t*v e))
    (∑ σ : EightTestPerm, rowWeight σ * Real.exp (-t*∑ e ∈ rowSample σ, v e)) ≤
      1-z/7+3*z^2/280-z^3/1680+z^4/26880 := by
  classical
  let x := fun e : EightBlock => 1-Real.exp (-t*v e)
  have hx (e) : 0 ≤ x e := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hv e)))
  have h := eight_negative_activity_upper x hx
  dsimp only at h ⊢
  apply le_trans _ h
  unfold transform
  apply Finset.sum_le_sum
  intro σ _
  apply le_of_eq
  congr 1
  rw [Finset.mul_sum, Real.exp_sum]
  symm
  calc
    _ = ∏ e : EightBlock, if e ∈ rowSample σ then Real.exp (-t*v e) else 1 := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ rowSample σ <;> simp [he,x]
    _ = _ := by rw [← Finset.prod_filter]; simp

/-- Every perfect test with equal negative activities realizes the upper profile. -/
theorem eight_negative_activity_attained (F : Finset (Block 4 2)) (hF : IsUnorderedPartition F)
    (z : ℝ) :
    transform rowWeight rowSample F (fun _ => -(z/4)) =
      1-z/7+3*z^2/280-z^3/1680+z^4/26880 := by
  classical
  let B := fun r => 1 / ∏ i ∈ Finset.range r, blockProfile 2 4 i
  have inc (T : Finset EightBlock) (hT : T ⊆ F) :
      inclusionMass rowWeight rowSample T = B T.card := by
    have hc : pairCompatible blockDisjoint T := fun i hi j hj h => hF.1 i (hT hi) j (hT hj) h
    simpa only [ite_eq_left hc] using blocks_inclusionMass (by decide : 0 < 2) T
  rw [transform_constant_on_disjoint rowWeight rowSample F B _ inc, unorderedPartition_card (by decide) hF]
  norm_num [B,Finset.sum_range_succ,Finset.prod_range_succ,blockProfile,Nat.choose]
  ring

/-- The two secants and the cubic tangent used to bound the signed quartic
on a nonnegative interval. -/
theorem quartic_interval_bounds {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) :
    x^2 ≤ b*x ∧ 3*b^2*x-2*b^3 ≤ x^3 ∧ x^4 ≤ b^3*x := by
  refine ⟨by simpa [pow_two] using mul_le_mul_of_nonneg_right hxb hx, ?_, ?_⟩
  · have h := mul_nonneg (sq_nonneg (x-b)) (show 0 ≤ x+2*b by linarith only [hx,hxb])
    linarith only [h]
  · simpa only [pow_succ x 3] using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxb 3) hx

/-- The sharp negative-activity envelope strengthens the mass obstruction
from the same activity-two comparison, measured at each test's own mean. -/
theorem eight_capped_poisson_mass_sharp_profile {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (3:ℝ)^(((M i) ∩ F).card)) ≤
        Real.exp (2 * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    (∑ i, w i * ((M i).card : ℝ)) < 482/139 := by
  classical
  let μ := ∑ i, w i*((M i).card:ℝ)
  let D := 4-μ
  let b : ℝ := 34793/20000
  let z := b*D
  let z₀ := b*(74/139)
  obtain ⟨x,hx,hD₀,hsumx,h⟩ := eight_capped_activity_two_comparison w M hw hn hM hcap htest
  change 0 ≤ D at hD₀
  change (∑ e, x e) = z at hsumx
  change 23/7-(106/105)*D ≤ (78393/25000)*transform rowWeight rowSample _ (fun e => -x e) at h
  change μ < 482/139
  by_contra! hbad
  have hD₁ : D ≤ 74/139 := by dsimp [D]; linarith only [hbad]
  have hb : 0 ≤ b := by norm_num [b]
  have hz₀ : 0 ≤ z := mul_nonneg hb hD₀
  have hcapZ : z ≤ z₀ := mul_le_mul_of_nonneg_left hD₁ hb
  have hs := eight_negative_activity_upper x hx
  dsimp only at hs
  rw [hsumx] at hs
  have hh := h.trans (mul_le_mul_of_nonneg_left hs (by norm_num : 0 ≤ (78393/25000:ℝ)))
  obtain ⟨h₂,h₃,h₄⟩ := quartic_interval_bounds hz₀ hcapZ
  dsimp [z₀,z,b] at hh h₂ h₃ h₄
  linarith only [hh,h₂,h₃,h₄,hD₁]

end PoissonRoute
