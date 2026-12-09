/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.FinalNegative

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

private def transfer {E : Type*} [DecidableEq E] (x : E → ℝ) (i j : E) (s : ℝ) (e : E) : ℝ :=
  x e + (if i=e then s else 0) - (if j=e then s else 0)

private theorem transfer_sum {E : Type*} [DecidableEq E] [Fintype E]
    (x : E → ℝ) (i j : E) (s : ℝ) :
    (∑ e, transfer x i j s e) = ∑ e, x e := by
  simp [transfer,Finset.sum_sub_distrib,Finset.sum_add_distrib]

/-- A convex score on a fixed-mass box is maximized on a vector with at most
one strictly interior coordinate. The input need not attain any maximum. -/
theorem convex_box_concentration {E : Type*} [Fintype E] (F : (E → ℝ) → ℝ)
    (hF : ConvexOn ℝ Set.univ F) (c : ℝ) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ c) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ c) ∧ (∑ e, y e) = ∑ e, x e ∧
      F x ≤ F y ∧ ∀ i j, 0 < y i → y i < c → 0 < y j → y j < c → i=j := by
  classical
  let free := fun z : E → ℝ => Finset.univ.filter (fun e => 0 < z e ∧ z e < c)
  let Goal := fun z : E → ℝ =>
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ c) ∧ (∑ e, y e) = ∑ e, z e ∧
      F z ≤ F y ∧ ∀ i j, 0 < y i → y i < c → 0 < y j → y j < c → i=j
  suffices go : ∀ n, ∀ z : E → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ c) → (free z).card = n → Goal z by
    exact go _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz hcard
    by_cases h0 : ∀ i j, 0 < z i → z i < c → 0 < z j → z j < c → i=j
    · exact ⟨z,hz,rfl,le_rfl,h0⟩
    push Not at h0
    obtain ⟨i,j,hi0,hic,hj0,hjc,hij⟩ := h0
    let a := min (c-z i) (z j)
    let b := min (z i) (c-z j)
    have ha : 0 < a := lt_min (sub_pos.mpr hic) hj0
    have hb : 0 < b := lt_min hi0 (sub_pos.mpr hjc)
    have hab : 0 < a+b := add_pos ha hb
    have endpoint (s : ℝ) (h₁ : -z i ≤ s) (h₂ : s ≤ c-z i)
        (h₃ : s ≤ z j) (h₄ : z j-c ≤ s)
        (hbound : z i+s=0 ∨ z i+s=c ∨ z j-s=0 ∨ z j-s=c)
        (hscore : F z ≤ F (transfer z i j s)) : Goal z := by
      let v := transfer z i j s
      have vi : v i = z i+s := by simp [v,transfer,hij.symm]
      have vj : v j = z j-s := by simp [v,transfer,hij]
      have other (e : E) (h₁ : i≠e) (h₂ : j≠e) : v e = z e := by simp [v,transfer,h₁,h₂]
      have hv (e : E) : 0 ≤ v e ∧ v e ≤ c := by
        by_cases he : e=i
        · rw [he,vi]; constructor <;> linarith only [h₁,h₂]
        by_cases hj : e=j
        · rw [hj,vj]; constructor <;> linarith only [h₃,h₄]
        rw [other e (Ne.symm he) (Ne.symm hj)]
        exact hz e
      have sub : free v ⊆ free z := by
        intro e he
        simp only [free,Finset.mem_filter,Finset.mem_univ,true_and] at he ⊢
        by_cases he' : e=i
        · exact he' ▸ ⟨hi0,hic⟩
        by_cases hj' : e=j
        · exact hj' ▸ ⟨hj0,hjc⟩
        rwa [other e (Ne.symm he') (Ne.symm hj')] at he
      have strict : free v ⊂ free z := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
        intro eq
        have ii : i ∈ free v := by rw [eq]; simpa [free] using And.intro hi0 hic
        have jj : j ∈ free v := by rw [eq]; simpa [free] using And.intro hj0 hjc
        simp only [free,Finset.mem_filter,Finset.mem_univ,true_and,vi,vj] at ii jj
        rcases hbound with h|h|h|h <;> linarith only [ii.1,ii.2,jj.1,jj.2,h]
      obtain ⟨y,hy,hs,hF',hy'⟩ := ih (free v).card (hcard ▸ Finset.card_lt_card strict) v hv rfl
      exact ⟨y,hy,hs.trans (transfer_sum z i j s),hscore.trans hF',hy'⟩
    let p := b/(a+b)
    let q := a/(a+b)
    have hp : 0 ≤ p := div_nonneg hb.le hab.le
    have hq : 0 ≤ q := div_nonneg ha.le hab.le
    have hpq : p+q=1 := by dsimp [p,q]; field_simp; ring
    have pab : p*a=q*b := by dsimp [p,q]; ring
    have hz' : p • transfer z i j a + q • transfer z i j (-b) = z := by
      funext e
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,transfer]
      split <;> split <;> nlinarith only [pab,congrArg (fun t => t*z e) hpq]
    have hc := hF.2 (Set.mem_univ (transfer z i j a)) (Set.mem_univ (transfer z i j (-b))) hp hq hpq
    rw [hz'] at hc
    simp only [smul_eq_mul] at hc
    by_cases hpos : F z ≤ F (transfer z i j a)
    · apply endpoint a (by linarith only [hi0,ha]) (min_le_left _ _) (min_le_right _ _)
        (by linarith only [hjc,ha]) _ hpos
      by_cases h : c-z i ≤ z j
      · exact Or.inr (Or.inl (by rw [show a=c-z i from min_eq_left h]; ring))
      · exact Or.inr (Or.inr (Or.inl (by rw [show a=z j from min_eq_right (le_of_not_ge h)]; ring)))
    · have hneg : F z ≤ F (transfer z i j (-b)) := by
        by_contra! bad
        have h := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left (lt_of_not_ge hpos) (div_pos hb hab : 0<p))
          (mul_le_mul_of_nonneg_left bad.le hq)
        nlinarith only [h,hc,congrArg (fun t => t*F z) hpq]
      apply endpoint (-b) (neg_le_neg (min_le_left _ _)) (by linarith only [hic,hb])
        (by linarith only [hj0,hb]) (by dsimp [b]; linarith only [min_le_right (z i) (c-z j)]) _ hneg
      by_cases h : z i ≤ c-z j
      · exact Or.inl (by rw [show b=z i from min_eq_left h]; ring)
      · exact Or.inr (Or.inr (Or.inr (by rw [show b=c-z j from min_eq_right (le_of_not_ge h)]; ring)))

private theorem bad_triples {E : Type*} [DecidableEq E] (H : Finset E) (hH : H.card ≤ 4)
    (R : E → E → Prop) [DecidablePred (pairCompatible R)] (x : E → ℝ) (hx : ∀ e ∈ H, 0 ≤ x e ∧ x e ≤ 1) :
    let W := fun k => ∑ T ∈ H.powersetCard k, if ¬ pairCompatible R T then ∏ e ∈ T,x e else 0
    W 3 ≤ 2 * W 2 := by
  classical
  let m := fun T : Finset E => ∏ e ∈ T, x e
  let bad := fun P : Finset E => ¬ pairCompatible R P
  let charges := fun T P : Finset E => if P ⊆ T ∧ bad P then m P else 0
  have hnon (T : Finset E) (ht : T ⊆ H) : 0 ≤ m T :=
    Finset.prod_nonneg fun e he => (hx e (ht he)).1
  have per (T : Finset E) (ht : T ∈ H.powersetCard 3) :
      (if bad T then m T else 0) ≤ ∑ P ∈ H.powersetCard 2, charges T P := by
    obtain ⟨th,_⟩ := Finset.mem_powersetCard.mp ht
    have nn (P : Finset E) (hP : P ∈ H.powersetCard 2) : 0 ≤ charges T P := by
      dsimp [charges]; split_ifs <;> first | exact hnon P (Finset.mem_powersetCard.mp hP).1 | exact le_rfl
    by_cases hb : bad T
    · rw [ite_eq_left hb]
      have hbb := hb
      dsimp [bad,pairCompatible] at hbb
      push Not at hbb
      obtain ⟨i,hi,j,hj,hij,hR⟩ := hbb
      let P : Finset E := {i,j}
      have pt : P ⊆ T := by simpa [P,Finset.insert_subset_iff] using And.intro hi hj
      have hp : P ∈ H.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨pt.trans th,by simp [P,hij]⟩
      have bp : bad P := fun ok => hR (ok i (by simp [P]) j (by simp [P]) hij)
      calc
        _ ≤ m P := Finset.prod_le_prod_of_subset_of_le_one₀ pt
          (fun e he => (hx e (th he)).1) (fun e he _ => (hx e (th he)).2)
        _ = charges T P := by simp [charges,pt,bp]
        _ ≤ _ := Finset.single_le_sum nn hp
    · rw [ite_eq_right hb]; exact Finset.sum_nonneg nn
  have degree (P : Finset E) (hp : P ∈ H.powersetCard 2) :
      ((H.powersetCard 3).filter (fun T => P ⊆ T)).card ≤ 2 := by
    obtain ⟨ph,pc⟩ := Finset.mem_powersetCard.mp hp
    have hc := Finset.card_le_card_of_injOn (s := (H.powersetCard 3).filter (fun T => P ⊆ T))
      (t := (H \ P).powersetCard 1) (fun T => T \ P) (by
        intro T ht
        obtain ⟨ht,pt⟩ := Finset.mem_filter.mp ht
        obtain ⟨th,tc⟩ := Finset.mem_powersetCard.mp ht
        exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff_left P th,
          by rw [Finset.card_sdiff_of_subset pt,tc,pc]⟩) (by
        intro S hs T ht he
        have hs' := (Finset.mem_filter.mp hs).2
        have ht' := (Finset.mem_filter.mp ht).2
        simpa only [Finset.sdiff_union_of_subset hs',Finset.sdiff_union_of_subset ht'] using
          congrArg (fun z => z ∪ P) he)
    rw [Finset.card_powersetCard,Nat.choose_one_right,Finset.card_sdiff_of_subset ph,pc] at hc
    omega
  have each (P : Finset E) (hp : P ∈ H.powersetCard 2) :
      (∑ T ∈ H.powersetCard 3, charges T P) ≤ 2*(if bad P then m P else 0) := by
    by_cases hb : bad P
    · simp only [charges,hb,and_true,ite_true, ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree P hp)
        (hnon P (Finset.mem_powersetCard.mp hp).1)
    · simp [charges,hb]
  change (∑ T ∈ H.powersetCard 3, if bad T then m T else 0) ≤
    2 * ∑ P ∈ H.powersetCard 2, if bad P then m P else 0
  calc
    _ ≤ ∑ T ∈ H.powersetCard 3, ∑ P ∈ H.powersetCard 2, charges T P := Finset.sum_le_sum per
    _ = ∑ P ∈ H.powersetCard 2, ∑ T ∈ H.powersetCard 3, charges T P := Finset.sum_comm
    _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum each

/-- For at most four marked edges, their disjoint arrangement maximizes the
negative transform with prescribed individual activities in the unit interval.
The right side is the inclusion polynomial of that arrangement. -/
theorem eight_sparse_negative_profile (H : Finset (Block 4 2)) (hH : H.card ≤ 4)
    (x : Block 4 2 → ℝ) (hx : ∀ e ∈ H, 0 ≤ x e ∧ x e ≤ 1) :
    transform rowWeight rowSample H (fun e => -x e) ≤
    ∑ r ∈ Finset.range (H.card+1), (1 / ∏ i ∈ Finset.range r, blockProfile 2 4 i) *
      ((-1:ℝ)^r * ∑ T ∈ H.powersetCard r, ∏ e ∈ T,x e) := by
  classical
  let D := pairCompatible (blockDisjoint (m := 4) (q := 2))
  let B := fun r => 1 / ∏ i ∈ Finset.range r, blockProfile 2 4 i
  let W := fun r => ∑ T ∈ H.powersetCard r, if ¬D T then ∏ e ∈ T,x e else 0
  have nn (r : ℕ) : 0 ≤ W r := by
    apply Finset.sum_nonneg
    intro T hT
    split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun e he => (hx e ((Finset.mem_powersetCard.mp hT).1 he)).1
  have wz (r : ℕ) (hr : r ≤ 1) : W r = 0 := by
    apply Finset.sum_eq_zero
    intro T hT
    have hc : T.card ≤ 1 := (Finset.mem_powersetCard.mp hT).2.le.trans hr
    have hD : D T := fun a ha b hb hab => (hab (Finset.card_le_one.mp hc _ ha _ hb)).elim
    simp [hD]
  have htr := bad_triples H hH (blockDisjoint (m:=4) (q:=2)) x hx
  change W 3 ≤ 2*W 2 at htr
  have pos : 0 ≤ ∑ r ∈ Finset.range (H.card+1), B r*((-1:ℝ)^r*W r) := by
    have eq : (∑ r ∈ Finset.range (H.card+1), B r*((-1:ℝ)^r*W r)) =
        ∑ r ∈ Finset.range 5, B r*((-1:ℝ)^r*W r) := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro r _ hr
      have hn : H.card < r := by simp only [Finset.mem_range,not_lt] at hr; omega
      simp [W,Finset.powersetCard_eq_empty.mpr hn]
    rw [eq]
    norm_num [Finset.sum_range_succ,B,Finset.prod_range_succ,blockProfile,Nat.choose,wz 0 (by decide),wz 1 (by decide)]
    linarith only [htr,nn 2,nn 4]
  have hinc (T : Finset (Block 4 2)) (_ : T ⊆ H) :
      inclusionMass rowWeight rowSample T = if D T then B T.card else 0 :=
    blocks_inclusionMass (by decide) T
  rw [transform_by_rank rowWeight rowSample H _ D B hinc]
  have split (r : ℕ) : ((-1:ℝ)^r * ∑ T ∈ H.powersetCard r, ∏ e ∈ T,x e) =
      compatibleWeight H D (fun e => -x e) r + (-1:ℝ)^r * W r := by
    simp only [compatibleWeight,W,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T ht
    by_cases h : D T <;> simp [h,Finset.prod_neg,(Finset.mem_powersetCard.mp ht).2]
  simp_rw [split, mul_add,Finset.sum_add_distrib]
  exact le_add_of_nonneg_right pos

/-- The elementary polynomial in the previous theorem is attained for every
compatible support, for arbitrary real weights. -/
theorem eight_disjoint_negative_profile (H : Finset (Block 4 2)) (hH : pairCompatible blockDisjoint H)
    (x : Block 4 2 → ℝ) :
    transform rowWeight rowSample H (fun e => -x e) =
    ∑ r ∈ Finset.range (H.card+1), (1 / ∏ i ∈ Finset.range r, blockProfile 2 4 i) *
      ((-1:ℝ)^r * ∑ T ∈ H.powersetCard r, ∏ e ∈ T,x e) := by
  classical
  let B := fun r => 1 / ∏ i ∈ Finset.range r, blockProfile 2 4 i
  rw [transform_by_rank rowWeight rowSample H _ (pairCompatible blockDisjoint) B
    (fun T _ => blocks_inclusionMass (by decide) T)]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  simp only [compatibleWeight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T ht
  obtain ⟨th,tc⟩ := Finset.mem_powersetCard.mp ht
  have hT : pairCompatible blockDisjoint T := fun i hi j hj hij => hH i (th hi) j (th hj) hij
  simp [hT,Finset.prod_neg,tc]

private theorem few_positive_coordinates {E : Type*} [Fintype E] [DecidableEq E]
    (y : E → ℝ) (c : ℝ) (hc : 0 < c) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ c)
    (hm : ∑ e, y e ≤ 4*c)
    (hi : ∀ i j, 0 < y i → y i < c → 0 < y j → y j < c → i=j) :
    (Finset.univ.filter (fun e => 0 < y e)).card ≤ 4 := by
  classical
  let H := Finset.univ.filter (fun e => 0 < y e)
  change H.card ≤ 4
  by_cases hH : H.Nonempty
  · obtain ⟨i,hit,hle⟩ := H.exists_min_image y hH
    have hiy : 0 < y i := (Finset.mem_filter.mp hit).2
    have heq (j : E) (hj : j ∈ H.erase i) : y j=c := by
      obtain ⟨hji,hjH⟩ := Finset.mem_erase.mp hj
      apply le_antisymm (hy j).2
      by_contra! h
      exact hji ((hi i j hiy (lt_of_le_of_lt (hle j hjH) h) (Finset.mem_filter.mp hjH).2 h).symm)
    have hsum : ∑ e ∈ H, y e = ∑ e, y e := by
      apply Finset.sum_subset (Finset.subset_univ _) 
      intro e _ hn
      simpa [H,not_lt] using le_antisymm (show y e ≤ 0 by simpa [H,not_lt] using hn) (hy e).1
    have hpos : (H.erase i).card*c < ∑ e, y e := by
      rw [←hsum, ← Finset.sum_erase_add _ _ hit]
      have hsum' : (∑ e ∈ H.erase i,y e) = (H.erase i).card*c := by
        rw [Finset.sum_congr rfl heq,Finset.sum_const,nsmul_eq_mul]
      linarith only [hsum',hiy]
    have hs : ((H.erase i).card:ℝ) < 4 := (mul_lt_mul_iff_of_pos_right hc).mp (hpos.trans_le hm)
    have hs' : (H.erase i).card < 4 := by exact_mod_cast hs
    have hi' := Finset.card_erase_add_one hit
    omega
  · simpa only [Finset.not_nonempty_iff_eq_empty.mp hH,Finset.card_empty] using Nat.zero_le 4

/-- The exact exponential score on the capped simplex admits a concentrated
witness. Its positive support has size at most four when the mass is at most
four edge caps. A single partial cap suffices for arbitrary total mass. -/
theorem eight_laplace_box_witness (d : Block 4 2 → ℝ) (c u : ℝ) (hc : 0 < c)
    (hd : ∀ e, 0 ≤ d e ∧ d e ≤ c) (hD : ∑ e,d e ≤ 4*c) :
    ∃ y : Block 4 2 → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ c) ∧ (∑ e,y e) = ∑ e,d e ∧
      (Finset.univ.filter (fun e => 0 < y e)).card ≤ 4 ∧
      (∀ i j, 0 < y i → y i<c → 0 < y j → y j<c → i=j) ∧
      (∑ σ : Equiv.Perm (Fin 4 × Fin 2), rowWeight σ*Real.exp (-u*∑ e ∈ rowSample σ,d e)) ≤
      ∑ σ : Equiv.Perm (Fin 4 × Fin 2), rowWeight σ*Real.exp (-u*∑ e ∈ rowSample σ,y e) := by
  classical
  let f := fun z : Block 4 2 → ℝ =>
    ∑ σ : EightTestPerm, rowWeight σ * Real.exp (-u*∑ e ∈ rowSample σ,z e)
  have cv : ConvexOn ℝ Set.univ f := by
    constructor
    · exact convex_univ
    intro x _ y _ a b ha hb hab
    dsimp [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro σ _
    have h := convexOn_exp.2 (Set.mem_univ (-u*∑ e ∈ rowSample σ,x e))
      (Set.mem_univ (-u*∑ e ∈ rowSample σ,y e)) ha hb hab
    simp only [smul_eq_mul] at h
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    rw [show -u*(a*∑ e ∈ rowSample σ,x e + b*∑ e ∈ rowSample σ,y e) =
        a*(-u*∑ e ∈ rowSample σ,x e) + b*(-u*∑ e ∈ rowSample σ,y e) by ring]
    have hn : 0 ≤ rowWeight σ := by unfold rowWeight; positivity
    exact (mul_le_mul_of_nonneg_left h hn).trans_eq (by ring)
  obtain ⟨y,hy,hs,hf,hi⟩ := convex_box_concentration f cv c d hd
  exact ⟨y,hy,hs,few_positive_coordinates y c hc hy (hs.trans_le hD) hi,hi,hf⟩

private theorem map_support_to_perfect {E : Type*} [Fintype E] [DecidableEq E]
    (H K : Finset E) (h : H.card ≤ K.card) : ∃ φ : Equiv.Perm E, H.map φ.toEmbedding ⊆ K := by
  classical
  obtain ⟨L,hL,hk⟩ := Finset.exists_subset_card_eq (s:=K) h
  let e : (H : Set E) ≃ (L : Set E) := Fintype.equivOfCardEq (by simpa using hk.symm)
  let f : ((H : Set E)ᶜ : Set E) ≃ ((L : Set E)ᶜ : Set E) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set,Fintype.card_compl_set]
    simp [hk])
  obtain ⟨φ,hφ⟩ := (Equiv.Set.compl e).symm f
  refine ⟨φ,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  change φ j ∈ K
  rw [show φ j = (e ⟨j,hj⟩).1 from hφ ⟨j,hj⟩]
  exact hL (e ⟨j,hj⟩).2

private theorem laplace_eq_negative (d : Block 4 2 → ℝ) (u : ℝ) (H : Finset (Block 4 2))
    (hd : ∀ e, e ∉ H → d e=0) :
    (∑ σ : EightTestPerm, rowWeight σ * Real.exp (-u*∑ e ∈ rowSample σ,d e)) =
    transform rowWeight rowSample H (fun e => -(1-Real.exp (-u*d e))) := by
  classical
  rw [← transform_restrict_zero rowWeight rowSample (H:=Finset.univ) (Finset.subset_univ H)
    (fun e => -(1-Real.exp (-u*d e))) (fun e _ h => by simp [hd _ h])]
  unfold transform
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [Finset.mul_sum,Real.exp_sum]
  symm
  calc
    _ = ∏ e : Block 4 2, if e ∈ rowSample σ then Real.exp (-u*d e) else 1 := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases h : e ∈ rowSample σ <;> simp [h]
    _ = _ := by rw [←Finset.prod_filter]; simp

/-- For total deficit at most four edge caps, a maximizer may be chosen on
any prescribed perfect matching, with all its positive coordinates at the
cap except possibly one. This gives the full, sharp capped Laplace profile. -/
theorem eight_capped_laplace_perfect_extremizer (d : Block 4 2 → ℝ) (c u : ℝ)
    (hc : 0 < c) (hu : 0 ≤ u) (hd : ∀ e, 0 ≤ d e ∧ d e ≤ c)
    (hD : ∑ e,d e ≤ 4*c) (F : Finset (Block 4 2)) (hF : IsUnorderedPartition F) :
    ∃ z : Block 4 2 → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ c) ∧ (∑ e,z e) = ∑ e,d e ∧
      (∀ e, e ∉ F → z e=0) ∧ (∀ i j, 0 < z i → z i<c → 0 < z j → z j<c → i=j) ∧
      (∑ σ : Equiv.Perm (Fin 4 × Fin 2), rowWeight σ*Real.exp (-u*∑ e ∈ rowSample σ,d e)) ≤
      ∑ σ : Equiv.Perm (Fin 4 × Fin 2), rowWeight σ*Real.exp (-u*∑ e ∈ rowSample σ,z e) := by
  classical
  obtain ⟨y,hy,hD',hcard,hint,hscore⟩ := eight_laplace_box_witness d c u hc hd hD
  let H := Finset.univ.filter (fun e => 0 < y e)
  have hH : H.card ≤ F.card := by rw [unorderedPartition_card (by decide) hF]; exact hcard
  obtain ⟨φ,hφ⟩ := map_support_to_perfect H F hH
  let z := fun e => y (φ.symm e)
  let K := H.map φ.toEmbedding
  have hzero (e) (he : e ∉ H) : y e=0 :=
    le_antisymm (by simpa [H,not_lt] using he) (hy e).1
  have hzero' (e) (he : e ∉ K) : z e=0 := by
    apply hzero
    intro h
    exact he (Finset.mem_map.mpr ⟨φ.symm e,h,φ.apply_symm_apply e⟩)
  have cK : pairCompatible blockDisjoint K := fun a ha b hb hab => hF.1 a (hφ ha) b (hφ hb) hab
  refine ⟨z,fun e => hy _,(Equiv.sum_comp φ.symm y).trans hD',
    fun e he => hzero' e (fun h => he (hφ h)),fun i j hi hi' hj hj' =>
      φ.symm.injective (hint _ _ hi hi' hj hj'),hscore.trans ?_⟩
  rw [laplace_eq_negative y u H hzero, laplace_eq_negative z u K hzero',
    eight_disjoint_negative_profile K cK]
  let x := fun e => 1-Real.exp (-u*y e)
  have hx (e : Block 4 2) : 0 ≤ x e ∧ x e ≤ 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (hy e).1)),
      sub_le_self _ (Real.exp_pos _).le⟩
  apply (eight_sparse_negative_profile H hcard x (fun e _ => hx e)).trans_eq
  dsimp only [K]
  rw [Finset.card_map]
  apply Finset.sum_congr rfl
  intro r _
  congr 2
  simp [Finset.powersetCard_map,Finset.sum_map,Finset.prod_map,z,x]


end PoissonRoute
