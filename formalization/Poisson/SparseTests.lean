/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.Envelope
import all Poisson.Envelope

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

private noncomputable def activityPolynomial {E : Type*} [DecidableEq E]
    (c : Finset E → ℝ) (H : Finset E) (a : E → ℝ) : ℝ :=
  ∑ T ∈ H.powerset, c T * ∏ e ∈ T, a e

private theorem erase_zero_activity {E : Type*} [DecidableEq E] (c : Finset E → ℝ)
    (H : Finset E) (a : E → ℝ) {i : E} (hi : a i=0) :
    activityPolynomial c H a=activityPolynomial c (H.erase i) a := by
  classical
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr (Finset.erase_subset i H))
  intro T hT hn
  have h : i ∈ T := by
    by_contra hx
    exact hn (Finset.mem_powerset.mpr fun x hxT => Finset.mem_erase.mpr
      ⟨fun he => hx (he ▸ hxT), Finset.mem_powerset.mp hT hxT⟩)
  rw [Finset.prod_eq_zero h hi,mul_zero]

private theorem bound_by_compatible {E : Type*} [DecidableEq E] (c : Finset E → ℝ)
    (R : E → E → Prop) (H : Finset E) (F : ℝ → ℝ)
    (hc : ∀ T ⊆ H, ¬pairCompatible R T → c T=0)
    (hs : ∀ K ⊆ H, pairCompatible R K → ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
      activityPolynomial c K a ≤ F (∑ e ∈ K, a e))
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) :
    activityPolynomial c H a ≤ F (∑ e ∈ H, a e) := by
  classical
  induction H using Finset.strongInductionOn generalizing a with
  | _ H ih =>
    by_cases hK : pairCompatible R H
    · exact hs H le_rfl hK a ha
    unfold pairCompatible at hK
    push Not at hK
    obtain ⟨i,hi,j,hj,hn,hR⟩ := hK
    have recurse (x : E) (hx : x ∈ H) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
        activityPolynomial c (H.erase x) b ≤ F (∑ e ∈ H.erase x, b e) :=
      ih (H.erase x) (Finset.erase_ssubset hx)
        (fun T ht => hc T (ht.trans (Finset.erase_subset _ _)))
        (fun K hk => hs K (hk.trans (Finset.erase_subset _ _))) b hb
    by_cases hz : a i + a j = 0
    · have hi0 : a i=0 := by linarith [ha i,ha j]
      rw [erase_zero_activity c H a hi0,←Finset.sum_erase_add H a hi,hi0,add_zero]
      exact recurse i hi a ha
    have hp : 0 < a i+a j := lt_of_le_of_ne (add_nonneg (ha _) (ha _)) (Ne.symm hz)
    have bi := recurse j hj (merge a i j) (merge_nonneg a ha i j)
    have bj := recurse i hi (merge a j i) (merge_nonneg a ha j i)
    rw [sum_merge_erase H a hi hj hn] at bi
    rw [sum_merge_erase H a hj hi hn.symm] at bj
    have he : (a i+a j)*activityPolynomial c H a =
        a i * activityPolynomial c (H.erase j) (merge a i j) +
        a j * activityPolynomial c (H.erase i) (merge a j i) := by
      rw [←erase_zero_activity c H _ (show merge a i j j=0 by simp [merge,hn.symm]),
          ←erase_zero_activity c H _ (show merge a j i i=0 by simp [merge,hn])]
      unfold activityPolynomial
      simp only [Finset.mul_sum,←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      by_cases hT' : pairCompatible R T
      · have z := merged_monomials a T hn fun ⟨h1,h2⟩ => hR (hT' i h1 j h2 hn)
        linear_combination c T*z
      · simp [hc T (Finset.mem_powerset.mp hT) hT']
    apply le_of_mul_le_mul_left _ hp
    rw [he,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left bi (ha _)) (mul_le_mul_of_nonneg_left bj (ha _))

/-- For arbitrary object-specific inclusion masses, it suffices to test
activities supported on compatible subfamilies. The prices p are strictly
positive on the marked set and the comparison F need not be monotone. -/
theorem positive_tests_iff_compatible {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E) (H : Finset E) (R : E → E → Prop)
    (p : E → ℝ) (hp : ∀ e ∈ H, 0 < p e) (F : ℝ → ℝ)
    (hw : ∀ T ⊆ H, ¬pairCompatible R T → inclusionMass w M T=0) :
    (∀ a : E → ℝ, (∀ e, 0 ≤ a e) → transform w M H a ≤ F (∑ e ∈ H, p e*a e)) ↔
    (∀ K ⊆ H, pairCompatible R K → ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
      transform w M K a ≤ F (∑ e ∈ K, p e*a e)) := by
  classical
  constructor
  · intro h K hk _ a ha
    let b := fun e => if e ∈ K then a e else 0
    have hb : ∀ e, 0 ≤ b e := fun e => by dsimp [b]; split <;> first | exact ha e | exact le_rfl
    have ht := h b hb
    have hbt : transform w M H b=transform w M K a := by
      unfold transform
      refine Finset.sum_congr rfl fun ω _ => congrArg (w ω * ·) ?_
      calc
        _ = ∏ e ∈ K, (1+if e ∈ M ω then b e else 0) :=
          (Finset.prod_subset hk (by intro e _ he; simp [b,he])).symm
        _ = _ := Finset.prod_congr rfl fun e he => by simp [b,he]
    have hbs : (∑ e ∈ H, p e*b e)=∑ e ∈ K, p e*a e := by
      calc
        _ = ∑ e ∈ K, p e*b e := (Finset.sum_subset hk (by intro e _ he; simp [b,he])).symm
        _ = _ := Finset.sum_congr rfl fun e he => by simp [b,he]
    rwa [hbt,hbs] at ht
  · intro h a ha
    let c := fun T : Finset E => inclusionMass w M T / ∏ e ∈ T, p e
    have hrepr (K : Finset E) (hk : K ⊆ H) (b : E → ℝ) :
        transform w M K b = activityPolynomial c K (fun e => p e*b e) := by
      rw [transform_expansion]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hn : (∏ e ∈ T, p e) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e he =>
        (hp e (hk (Finset.mem_powerset.mp hT he))).ne'
      unfold c
      rw [Finset.prod_mul_distrib]
      field_simp
    rw [hrepr H le_rfl]
    let b := fun e => if e ∈ H then p e*a e else 0
    have haH : ∀ e, 0 ≤ b e := by intro e; dsimp [b]; split <;> first | exact mul_nonneg (hp _ ‹_›).le (ha _) | exact le_rfl
    have hc0 (T : Finset E) (ht : T ⊆ H) (hin : ¬pairCompatible R T) : c T=0 := by simp [c,hw T ht hin]
    have hs (K : Finset E) (hk : K ⊆ H) (hK : pairCompatible R K) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) :
        activityPolynomial c K x ≤ F (∑ e ∈ K, x e) := by
      let y := fun e => if e ∈ K then x e/p e else 0
      have hy : ∀ e, 0 ≤ y e := by intro e; dsimp [y]; split <;> first | exact div_nonneg (hx _) (hp _ (hk ‹_›)).le | exact le_rfl
      have hxy (e : E) (he : e ∈ K) : p e*y e=x e := by simp only [y,ite_eq_left he]; field_simp [(hp e (hk he)).ne']
      have hh := h K hk hK y hy
      rw [hrepr K hk] at hh
      have hsum := Finset.sum_congr rfl hxy
      rw [hsum] at hh
      convert hh using 1
      unfold activityPolynomial
      exact Finset.sum_congr rfl fun T hT => congrArg (c T * ·)
        (Finset.prod_congr rfl (fun e he => (hxy e (Finset.mem_powerset.mp hT he)).symm))
    have hh := bound_by_compatible c R H F hc0 hs b haH
    have hba (e : E) (he : e ∈ H) : b e=p e*a e := by simp [b,he]
    rw [Finset.sum_congr rfl hba] at hh
    convert hh using 1
    unfold activityPolynomial
    exact Finset.sum_congr rfl fun T hT => congrArg (c T * ·)
      (Finset.prod_congr rfl (fun e he => (hba e (Finset.mem_powerset.mp hT he)).symm))

end PoissonRoute
