/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Poisson.Envelope

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

/-- Every two edges have a common endpoint, including the case of equal edges. -/
def PairwiseIncident {V : Type*} (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, ∃ x, x ∈ e ∧ x ∈ f

/-- An empty family, a star, or the full three-edge triangle. -/
def StarOrTriangle {V : Type*} [DecidableEq V] (H : Finset (Finset V)) : Prop :=
  H = ∅ ∨ (∃ x, ∀ e ∈ H, x ∈ e) ∨
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ H = {{a,b},{b,c},{a,c}}

private theorem pair_with_member {V : Type*} [DecidableEq V] {e : Finset V}
    (hcard : e.card = 2) {v : V} (hv : v ∈ e) : ∃ x, v ≠ x ∧ e = {v,x} := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨y,hxy,rfl⟩
  · exact ⟨x,hxy.symm,Finset.pair_comm _ _⟩

/-- A pairwise intersecting family of two-element sets in an arbitrary vertex type
is exactly an empty family, a star, or a full triangle. -/
theorem pairwiseIncident_iff_starOrTriangle {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (hsize : ∀ e ∈ H, e.card = 2) :
    PairwiseIncident H ↔ StarOrTriangle H := by
  classical
  constructor
  · intro hpair
    rcases H.eq_empty_or_nonempty with hH | ⟨e,he⟩
    · exact Or.inl hH
    by_cases hs : ∃ x, ∀ f ∈ H, x ∈ f
    · exact Or.inr (Or.inl hs)
    have hav (x : V) : ∃ f ∈ H, x ∉ f := by
      by_contra! h
      exact hs ⟨x,h⟩
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (hsize e he)
    obtain ⟨f,hf,haf⟩ := hav a
    obtain ⟨g,hg,hbg⟩ := hav b
    obtain ⟨u,hu₁,hu₂⟩ := hpair _ he f hf
    obtain ⟨v,hv₁,hv₂⟩ := hpair _ he g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
    have hbf : b ∈ f := by grind
    have hag : a ∈ g := by grind
    obtain ⟨c,hbc,rfl⟩ := pair_with_member (hsize f hf) hbf
    obtain ⟨d,had,rfl⟩ := pair_with_member (hsize g hg) hag
    obtain ⟨z,hz₁,hz₂⟩ := hpair _ hf _ hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂ haf hbg
    have hcd : c = d := by grind
    subst d
    refine Or.inr (Or.inr ⟨a,b,c,hab,hbc,had,?_⟩)
    apply Finset.ext
    intro t
    constructor
    · intro ht
      obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (hsize t ht)
      obtain ⟨z₁,h₁,h₁'⟩ := hpair _ ht _ he
      obtain ⟨z₂,h₂,h₂'⟩ := hpair _ ht _ hf
      obtain ⟨z₃,h₃,h₃'⟩ := hpair _ ht _ hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₁' h₂ h₂' h₃ h₃' ⊢
      grind [Finset.pair_comm]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl) <;> assumption
  · rintro (rfl | ⟨x,hx⟩ | ⟨a,b,c,hab,hbc,hac,rfl⟩)
    · simp [PairwiseIncident]
    · exact fun e he f hf => ⟨x, hx e he, hx f hf⟩
    · intro e he f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
      rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
      · exact ⟨a, by simp, by simp⟩
      · exact ⟨b, by simp, by simp⟩
      · exact ⟨a, by simp, by simp⟩
      · exact ⟨b, by simp, by simp⟩
      · exact ⟨b, by simp, by simp⟩
      · exact ⟨c, by simp, by simp⟩
      · exact ⟨a, by simp, by simp⟩
      · exact ⟨c, by simp, by simp⟩
      · exact ⟨a, by simp, by simp⟩

section PositiveExtremizers

variable {E : Type*} [DecidableEq E]

/-- Equality of the transform with the envelope forces equality in its quadratic
coefficient as soon as the second inclusion probability is positive. -/
theorem envelope_equality_implies_quadratic {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset E) (H : Finset E) (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    (s : ℕ) (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ s)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (α : ℕ → ℝ) (hpos : ∀ r, 0 ≤ α r)
    (hα₂ : 0 < α 2) (hH : 2 ≤ H.card)
    (hinc : ∀ T ⊆ H, inclusionMass w M T =
      if pairCompatible R T then α T.card else 0)
    (hatt : transform w M H a = ∑ r ∈ Finset.range (H.card+1),
      α r * ((s.choose r:ℝ)*((∑ e ∈ H,a e)/(s:ℝ))^r)) :
    compatibleWeight H (pairCompatible R) a 2 =
      (s.choose 2 : ℝ)*((∑ e ∈ H, a e)/(s:ℝ))^2 := by
  classical
  let W := fun r => compatibleWeight H (pairCompatible R) a r
  let U := fun r : ℕ => (s.choose r : ℝ)*((∑ e ∈ H, a e)/(s:ℝ))^r
  have hW (r : ℕ) : W r ≤ U r := weighted_clique_bound R H s r hrank a ha
  have hz : (∑ r ∈ Finset.range (H.card+1), (α r * U r - α r * W r)) = 0 := by
    rw [Finset.sum_sub_distrib]
    rw [transform_by_rank w M H a _ α hinc] at hatt
    exact sub_eq_zero.mpr hatt.symm
  have hmem : 2 ∈ Finset.range (H.card+1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun r => α r * U r - α r * W r)
    (fun r _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hW r) (hpos r))) hmem
  rw [hz] at hle
  exact le_antisymm (hW 2) (le_of_mul_le_mul_left (sub_nonpos.mp hle) hα₂)

/-- Exact quadratic polarization of the weighted two-clique count. -/
private theorem polarization (H : Finset E) (R : E → E → Prop)
    [DecidablePred (pairCompatible R)] (a d : E → ℝ) :
    compatibleWeight H (pairCompatible R) (fun e => a e + d e) 2 +
      compatibleWeight H (pairCompatible R) (fun e => a e - d e) 2 =
      2 * compatibleWeight H (pairCompatible R) a 2 +
      2 * compatibleWeight H (pairCompatible R) d 2 := by
  classical
  unfold compatibleWeight
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hT).2
  by_cases h : pairCompatible R {x,y}
  · simp [h,hxy]
    ring
  · simp [h]

/-- An extremizer of the two-clique bound cannot contain a positive induced triple
with exactly one edge in the compatibility graph. Thus nonadjacency is transitive on
the positive support when compatibility is symmetric and irreflexive. -/
theorem extremizer_forbids_single_edge_triple (H : Finset E) (R : E → E → Prop)
    [DecidablePred (pairCompatible R)] (s : ℕ)
    (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ s)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e)
    (hext : compatibleWeight H (pairCompatible R) a 2 =
      (s.choose 2 : ℝ)*((∑ e ∈ H, a e)/(s:ℝ))^2)
    {x y z : E} (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (ax : 0 < a x) (ay : 0 < a y) (az : 0 < a z)
    (hRxy : ¬ R x y) (hRyz : ¬ R y z) (hRxz : R x z) (hRzx : R z x) :
    False := by
  classical
  let t := min (min (a x) (a z)) (a y / 2)
  have ht : 0 < t := lt_min (lt_min ax az) (by positivity)
  have htx : t ≤ a x := (min_le_left _ _).trans (min_le_left _ _)
  have htz : t ≤ a z := (min_le_left _ _).trans (min_le_right _ _)
  have hty : t ≤ a y / 2 := min_le_right _ _
  let d := fun e : E => (if e = x then t else 0) + (if e = z then t else 0) -
    (if e = y then 2*t else 0)
  have hdx : d x = t := by simp [d,hxy,hxz]
  have hdz : d z = t := by simp [d,hxz.symm,hyz.symm]
  have hdy : d y = -(2*t) := by simp [d,hxy.symm,hyz]
  have hbounds (e : E) : 0 ≤ a e + d e ∧ 0 ≤ a e - d e := by
    by_cases ex : e = x
    · subst e; rw [hdx]; constructor <;> linarith
    by_cases ez : e = z
    · subst e; rw [hdz]; constructor <;> linarith
    by_cases ey : e = y
    · subst e; rw [hdy]; constructor <;> linarith
    simp [d,ex,ey,ez,ha e]
  have hsum : ∑ e ∈ H, d e = 0 := by
    simp [d,Finset.sum_add_distrib,Finset.sum_sub_distrib,hx,hy,hz]
    ring
  have hplus := weighted_clique_bound R H s 2 hrank (fun e => a e + d e)
    (fun e => (hbounds e).1)
  have hminus := weighted_clique_bound R H s 2 hrank (fun e => a e - d e)
    (fun e => (hbounds e).2)
  rw [Finset.sum_add_distrib,hsum,add_zero,← hext] at hplus
  rw [Finset.sum_sub_distrib,hsum,sub_zero,← hext] at hminus
  have hle : compatibleWeight H (pairCompatible R) d 2 ≤ 0 := by
    linarith [polarization H R a d]
  have hp : 0 < compatibleWeight H (pairCompatible R) d 2 := by
    unfold compatibleWeight
    apply Finset.sum_pos'
    · intro T hT
      by_cases hC : pairCompatible R T
      · rw [ite_eq_left hC]
        by_cases hyT : y ∈ T
        · obtain ⟨j,hyj,rfl⟩ := pair_with_member (Finset.mem_powersetCard.mp hT).2 hyT
          have hjx : j ≠ x := by
            intro hj
            subst j
            exact hRxy (hC x (by simp) y (by simp) hxy)
          have hjz : j ≠ z := by
            intro hj
            subst j
            exact hRyz (hC y (by simp) z (by simp) hyz)
          have hdj : d j = 0 := by simp [d,hjx,hjz,hyj.symm]
          simp [hyj,hdj]
        · apply Finset.prod_nonneg
          intro j hj
          have hjy : j ≠ y := fun hh => hyT (hh ▸ hj)
          simp [d,hjy]
          split_ifs <;> linarith
      · simp [hC]
    · have hpair : pairCompatible R {x,z} := by
        intro i hi j hj hij
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | contradiction | assumption
      refine ⟨{x,z}, Finset.mem_powersetCard.mpr ⟨?_,by simp [hxz]⟩,?_⟩
      · simp [Finset.insert_subset_iff,hx,hz]
      · simp [hpair,hxz,hdx,hdz,ht]
  exact (not_lt_of_ge hle) hp

/-- The positive support of any quadratic extremizer is complete multipartite:
the classes are precisely its equivalence classes of nonadjacency. -/
theorem positive_nonadj_equivalence (H : Finset E) (R : E → E → Prop)
    [DecidablePred (pairCompatible R)] (hR : ∀ ⦃x y⦄, R x y → R y x) (hloop : ∀ e, ¬ R e e)
    (s : ℕ) (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ s)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e)
    (hext : compatibleWeight H (pairCompatible R) a 2 =
      (s.choose 2 : ℝ)*((∑ e ∈ H, a e)/(s:ℝ))^2) :
    Equivalence (fun (x y : {e : E // e ∈ H ∧ 0 < a e}) => ¬ R x.val y.val) := by
  refine ⟨fun x => hloop x.val, fun h hyx => h (hR hyx), ?_⟩
  intro x y z hxy hyz hxz
  have h₁ : x.val ≠ y.val := by
    intro h
    apply hyz
    rwa [← h]
  have h₂ : y.val ≠ z.val := by
    intro h
    apply hxy
    rwa [h]
  have h₃ : x.val ≠ z.val := by
    intro h
    exact hloop z.val (h ▸ hxz)
  exact extremizer_forbids_single_edge_triple H R s hrank a ha hext
    x.property.1 y.property.1 z.property.1 h₁ h₂ h₃
    x.property.2 y.property.2 z.property.2 hxy hyz hxz (hR hxz)

end PositiveExtremizers

section PartMasses

variable {E C : Type*} [DecidableEq E] [DecidableEq C] [Fintype C]

/-- Mass of a fixed color class. -/
noncomputable def classMass (H : Finset E) (a : E → ℝ) (label : E → C) (c : C) :=
  ∑ e ∈ H, if label e = c then a e else 0

omit [DecidableEq E] in
private theorem sum_classMass (H : Finset E) (a : E → ℝ) (label : E → C) :
    ∑ c, classMass H a label c = ∑ e ∈ H, a e := by
  classical
  unfold classMass
  rw [Finset.sum_comm]
  simp

/-- Exact quadratic identity for the complete multipartite relation. -/
theorem double_weight_parts (H : Finset E) (a : E → ℝ) (label : E → C)
    [DecidablePred (pairCompatible (fun x y : E => label x ≠ label y))] :
    2 * compatibleWeight H (pairCompatible (fun x y : E => label x ≠ label y)) a 2 =
      (∑ e ∈ H, a e)^2 - ∑ c, (classMass H a label c)^2 := by
  classical
  let R := fun x y : E => label x ≠ label y
  change 2 * compatibleWeight H (pairCompatible R) a 2 = _
  induction H using Finset.induction_on with
  | empty =>
    have hz : (∅ : Finset E).powersetCard 2 = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp)
    simp [compatibleWeight,classMass,hz]
  | @insert x H hx ih =>
    have hn : ∀ y ∈ H, x ≠ y := fun y hy h => hx (h.symm ▸ hy)
    have hsplit : compatibleWeight (insert x H) (pairCompatible R) a 2 =
        compatibleWeight H (pairCompatible R) a 2 +
          a x * ((∑ e ∈ H, a e) - classMass H a label (label x)) := by
      unfold compatibleWeight
      rw [Finset.powersetCard_succ_insert hx, Finset.powersetCard_one]
      have hd : Disjoint (H.powersetCard 2)
          ((H.map ⟨_, Finset.singleton_injective⟩).image (insert x)) := by
        refine Finset.disjoint_left.mpr ?_
        intro T hT hT'
        obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hT'
        exact hx ((Finset.mem_powersetCard.mp hT).1 (by simp))
      rw [Finset.sum_union hd]
      congr 1
      have hinj : Set.InjOn (fun T : Finset E => insert x T) (↑(H.map ⟨fun e : E => ({e}:Finset E), Finset.singleton_injective⟩)
          : Set (Finset E)) := by
        intro T hT U hU hh
        obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hT
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hU
        simpa [hn t ht, hn u hu] using congrArg (fun S : Finset E => S.erase x) hh
      rw [Finset.sum_image hinj, Finset.sum_map]
      unfold classMass
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hxe := hn e he
      have hcompat : pairCompatible R {x,e} ↔ label x ≠ label e := by
        constructor
        · intro h; exact h x (by simp) e (by simp) hxe
        · intro h v hv w hw hvw
          simp only [Finset.mem_insert,Finset.mem_singleton] at hv hw
          rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
            first | contradiction | exact h | exact Ne.symm h
      change (if pairCompatible R {x,e} then ∏ i ∈ ({x,e}:Finset E), a i else 0) =
        a x*(a e - if label e = label x then a e else 0)
      by_cases h : label x = label e <;> simp [hcompat,h,eq_comm,hxe]
    have hclass (c : C) : classMass (insert x H) a label c =
        (if label x = c then a x else 0) + classMass H a label c := by
      simp [classMass,hx]
    have hsq : (∑ c, (classMass (insert x H) a label c)^2) =
        (∑ c, (classMass H a label c)^2) + a x ^ 2 +
          2 * a x * classMass H a label (label x) := by
      simp_rw [hclass]
      have hterm (c : C) :
          ((if label x = c then a x else 0) + classMass H a label c)^2 =
          (classMass H a label c)^2 +
          (if label x = c then (a x)^2 + 2*a x*classMass H a label (label x) else 0) := by
        by_cases hc : label x = c
        · subst c; simp; ring
        · simp [hc]
      simp_rw [hterm,Finset.sum_add_distrib]
      simp
      ring
    rw [hsplit,Finset.sum_insert hx,hsq]
    linarith only [ih, show
      (a x + ∑ e ∈ H, a e)^2 =
      (∑ e ∈ H,a e)^2 + 2 * a x * (∑ e ∈ H,a e) + a x^2 by ring]

/-- A balanced multipartite representation is forced at quadratic equality
when the number of labels equals the supplied rank. -/
theorem equal_part_masses (H : Finset E) (a : E → ℝ) (label : E → C)
    [Nonempty C] [DecidablePred (pairCompatible (fun x y : E => label x ≠ label y))]
    (heq : 2 * compatibleWeight H (pairCompatible (fun x y : E => label x ≠ label y)) a 2 =
        (∑ e ∈ H, a e)^2 - (∑ e ∈ H, a e)^2/(Fintype.card C : ℝ)) :
    ∀ c, classMass H a label c = (∑ e ∈ H, a e)/(Fintype.card C : ℝ) := by
  classical
  let A := ∑ e ∈ H, a e
  let n : ℝ := Fintype.card C
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast Fintype.card_ne_zero
  have htot : (∑ c, classMass H a label c) = A := sum_classMass H a label
  have hsquares : (∑ c, (classMass H a label c)^2) = A^2/n := by
    have h := double_weight_parts H a label
    dsimp [A,n]
    linarith
  have hz : ∑ c, (classMass H a label c - A/n)^2 = 0 := by
    have expand (c : C) :
        (classMass H a label c-A/n)^2 =
        (classMass H a label c)^2 - (2*(A/n))*classMass H a label c + (A/n)^2 := by ring
    simp_rw [expand]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,htot,hsquares]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change _ + n * _ = 0
    field_simp
    ring
  intro c
  have hm := Finset.single_le_sum
    (f := fun c => (classMass H a label c-A/n)^2)
    (fun c _ => sq_nonneg _) (Finset.mem_univ c)
  rw [hz] at hm
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hm (sq_nonneg _)))

/-- An injective label on a subset is exactly its pairwise multipartite compatibility. -/
private theorem label_compatible_iff {K : Type*} (label : E → K) (T : Finset E) :
    pairCompatible (fun x y : E => label x ≠ label y) T ↔ Set.InjOn label (↑T) := by
  constructor
  · intro h x hx y hy he
    by_contra hn
    exact h x hx y hy hn he
  · intro h x hx y hy hne he
    exact hne (h hx hy he)

omit [Fintype C] in
open scoped Classical in
private theorem product_classMass_eq_sum (H : Finset E) (a : E → ℝ)
    (label : E → C) (U : Finset C) :
    ∏ c ∈ U, classMass H a label c =
    ∑ T ∈ (H.powerset.filter (fun T : Finset E => Set.InjOn label (↑T : Set E) ∧ T.image label = U)),
      ∏ e ∈ T, a e := by
  classical
  let fib := fun c => H.filter (fun e => label e = c)
  have hf (c : C) : classMass H a label c = ∑ e ∈ fib c, a e := by
    simp [fib,classMass,Finset.sum_filter]
  simp_rw [hf]
  rw [Finset.prod_sum]
  let F := fun (b : ∀ c ∈ U, E) => U.attach.image (fun c => b c.val c.property)
  have hbval (b : ∀ c ∈ U, E) (hb : b ∈ U.pi fib) (c : U) :
      b c.val c.property ∈ H ∧ label (b c.val c.property) = c.val :=
    Finset.mem_filter.mp (Finset.mem_pi.mp hb c.val c.property)
  have hbi (b : ∀ c ∈ U, E) (hb : b ∈ U.pi fib) :
      Function.Injective (fun c : U => b c.val c.property) := by
    intro c d h
    exact Subtype.ext (((hbval b hb c).2.symm).trans
      ((congrArg label h).trans (hbval b hb d).2))
  have hlab (b : ∀ c ∈ U, E) (hb : b ∈ U.pi fib) :
      Set.InjOn label (↑(F b) : Set E) := by
    intro x hx y hy h
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hy
    have hcd : c = d := Subtype.ext (((hbval b hb c).2.symm).trans
      (h.trans (hbval b hb d).2))
    subst d
    rfl
  refine Finset.sum_bij (fun b _ => F b) ?_ ?_ ?_ ?_
  · intro b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hlab b hb, ?_⟩
    · intro e he
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp he
      exact (hbval b hb c).1
    · ext c
      constructor
      · intro hc
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp he
        rw [(hbval b hb v).2]
        exact v.property
      · intro hc
        let v : U := ⟨c,hc⟩
        exact Finset.mem_image.mpr
          ⟨b c hc, Finset.mem_image.mpr ⟨v,by simp,rfl⟩,(hbval b hb v).2⟩
  · intro b hb d hd hbd
    funext c hc
    let v : U := ⟨c,hc⟩
    have hbmem : b c hc ∈ F b := Finset.mem_image.mpr ⟨v,by simp,rfl⟩
    have hdmem : d c hc ∈ F d := Finset.mem_image.mpr ⟨v,by simp,rfl⟩
    exact hlab d hd (hbd ▸ hbmem) hdmem ((hbval b hb v).2.trans (hbval d hd v).2.symm)
  · intro T hT
    obtain ⟨hTH, hTL, hTU⟩ := Finset.mem_filter.mp hT
    have hx (c : C) (hc : c ∈ U) : ∃ e ∈ T, label e = c := by
      rw [← hTU] at hc
      exact Finset.mem_image.mp hc
    choose b hb hbl using hx
    refine ⟨b, Finset.mem_pi.mpr (fun c hc => Finset.mem_filter.mpr
      ⟨(Finset.mem_powerset.mp hTH) (hb c hc), hbl c hc⟩), ?_⟩
    ext e
    constructor
    · intro he
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp he
      exact hb v.val v.property
    · intro he
      have hc : label e ∈ U := hTU ▸ Finset.mem_image_of_mem label he
      let v : U := ⟨label e, hc⟩
      exact Finset.mem_image.mpr ⟨v,by simp,hTL (hb _ _) he (hbl _ _)⟩
  · intro b hb
    exact (Finset.prod_image (hbi b hb).injOn).symm

/-- Aggregation over the color classes is exact in every degree. -/
theorem weight_eq_elementary_of_parts (H : Finset E) (a : E → ℝ)
    (label : E → C) (r : ℕ)
    [DecidablePred (pairCompatible (fun x y : E => label x ≠ label y))] :
    compatibleWeight H (pairCompatible (fun x y : E => label x ≠ label y)) a r =
      elementaryWeight Finset.univ (classMass H a label) r := by
  classical
  let D := fun T : Finset E => pairCompatible (fun x y : E => label x ≠ label y) T
  let K := (H.powersetCard r).filter D
  let P := fun (T : Finset E) => ∏ e ∈ T, a e
  have hf (T : Finset E) (h : T ∈ K) :
      T.image label ∈ (Finset.univ : Finset C).powersetCard r := by
    obtain ⟨hT, hD⟩ := Finset.mem_filter.mp h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.card_image_of_injOn
      ((label_compatible_iff label T).mp hD)).trans (Finset.mem_powersetCard.mp hT).2⟩
  calc
    _ = ∑ T ∈ K, P T := by unfold compatibleWeight; simp [K,D,P,Finset.sum_filter]
    _ = ∑ U ∈ (Finset.univ : Finset C).powersetCard r, ∑ T ∈ K.filter (fun T => T.image label = U), P T :=
      (Finset.sum_fiberwise_of_maps_to (g := fun T : Finset E => T.image label) hf P).symm
    _ = _ := by
      unfold elementaryWeight
      apply Finset.sum_congr rfl
      intro U hU
      rw [product_classMass_eq_sum]
      have hsets : K.filter (fun T => T.image label = U) =
          H.powerset.filter (fun T : Finset E => Set.InjOn label (↑T : Set E) ∧ T.image label = U) := by
        ext T
        simp only [K,D,Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_powerset,label_compatible_iff]
        constructor
        · rintro ⟨⟨⟨hT,_⟩,hinj⟩,he⟩
          exact ⟨hT,hinj,he⟩
        · rintro ⟨hT,hinj,he⟩
          have hc := Finset.card_image_of_injOn hinj
          rw [he, (Finset.mem_powersetCard.mp hU).2] at hc
          exact ⟨⟨⟨hT,hc.symm⟩,hinj⟩,he⟩
      rw [hsets]

/-- Equal class masses attain every coefficient upper bound simultaneously. -/
theorem uniform_parts_attain_weight (H : Finset E) (a : E → ℝ) (label : E → C) (u : ℝ)
    (heq : ∀ c, classMass H a label c = u) (r : ℕ)
    [DecidablePred (pairCompatible (fun x y : E => label x ≠ label y))] :
    compatibleWeight H (pairCompatible (fun x y : E => label x ≠ label y)) a r =
      ((Fintype.card C).choose r : ℝ)*u^r := by
  rw [weight_eq_elementary_of_parts]
  unfold elementaryWeight
  have hc (T : Finset C) (hT : T ∈ (Finset.univ : Finset C).powersetCard r) :
      (∏ c ∈ T, classMass H a label c) = u^r := by
    simp_rw [heq]
    simp [(Finset.mem_powersetCard.mp hT).2]
  calc
    _ = ∑ _T ∈ (Finset.univ : Finset C).powersetCard r, u^r := Finset.sum_congr rfl hc
    _ = _ := by simp [Finset.card_powersetCard,nsmul_eq_mul]

omit [DecidableEq C] in
/-- A surjective class labeling of a multipartite graph gives a clique with one
object of each class, so the number of classes is at most the ambient rank. -/
theorem card_labels_le_rank (H : Finset E) (label : E → C)
    (hsurj : ∀ c, ∃ e ∈ H, label e = c) (s : ℕ)
    (hrank : ∀ T ⊆ H, pairCompatible (fun x y : E => label x ≠ label y) T → T.card ≤ s) :
    Fintype.card C ≤ s := by
  classical
  choose rep hmem hr using hsurj
  have hi : Function.Injective rep := fun x y h =>
    ((hr x).symm.trans (congrArg label h)).trans (hr y)
  let T := Finset.univ.image rep
  have hT : T ⊆ H := by
    intro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    exact hmem c
  have hD : pairCompatible (fun x y : E => label x ≠ label y) T := by
    apply (label_compatible_iff label T).mpr
    intro x hx y hy hxy
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hy
    simp only [hr] at hxy
    exact congrArg rep hxy
  simpa [T, Finset.card_image_of_injective _ hi] using hrank T hT hD

/-- Among complete multipartite supports of positive total mass, equality with
the quadratic envelope forces exactly s classes and total mass A/s in each. -/
theorem extremal_part_count_and_balance (H : Finset E) (a : E → ℝ) (label : E → C)
    [DecidablePred (pairCompatible (fun x y : E => label x ≠ label y))]
    (s : ℕ) (hs : 0 < s) (hc : Fintype.card C ≤ s)
    (hA : 0 < ∑ e ∈ H, a e)
    (heq : compatibleWeight H (pairCompatible (fun x y : E => label x ≠ label y)) a 2 =
      (s.choose 2 : ℝ)*((∑ e ∈ H, a e)/(s:ℝ))^2) :
    Fintype.card C = s ∧ ∀ c, classMass H a label c = (∑ e ∈ H,a e)/(s:ℝ) := by
  classical
  let A := ∑ e ∈ H, a e
  let u := A/(s:ℝ)
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hu : 0 < u := div_pos hA hsR
  have hA' : (s:ℝ)*u = A := by dsimp [u]; field_simp
  have hdouble : 2*compatibleWeight H (pairCompatible (fun x y : E => label x ≠ label y)) a 2 =
      A^2 - ∑ c, (classMass H a label c)^2 := by
    simpa only [A] using double_weight_parts H a label
  have hsq : (∑ c, (classMass H a label c)^2) = (s:ℝ)*u^2 := by
    change compatibleWeight H _ a 2 = (s.choose 2 : ℝ)*u^2 at heq
    rw [heq, Nat.cast_choose_two, ← hA'] at hdouble
    linear_combination hdouble
  have htot := sum_classMass H a label
  change (∑ c, classMass H a label c) = A at htot
  have hvariance : (∑ c, (classMass H a label c-u)^2) =
      ((Fintype.card C : ℝ) - s)*u^2 := by
    have expand (c : C) : (classMass H a label c-u)^2 =
        (classMass H a label c)^2 - (2*u)*classMass H a label c + u^2 := by ring
    simp_rw [expand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htot, hsq, ← hA']
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  have hnn : 0 ≤ (∑ c, (classMass H a label c-u)^2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcnt : Fintype.card C = s := by
    by_contra hne
    have hlt : Fintype.card C < s := lt_of_le_of_ne hc hne
    have hl : (Fintype.card C : ℝ) < s := by exact_mod_cast hlt
    rw [hvariance] at hnn
    exact (not_lt_of_ge hnn) (mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sq_pos_of_pos hu))
  refine ⟨hcnt,fun c => ?_⟩
  rw [hcnt,sub_self,zero_mul] at hvariance
  have hm := Finset.single_le_sum (f := fun c => (classMass H a label c-u)^2)
    (fun c _ => sq_nonneg _) (Finset.mem_univ c)
  rw [hvariance] at hm
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hm (sq_nonneg _)))

end PartMasses

universe u
section EqualityCriterion

variable {E : Type u} [DecidableEq E]

/-- A concrete description of the equality case, restricted to the positive support. -/
def BalancedClasses (H : Finset E) (R : E → E → Prop) (a : E → ℝ) (s : ℕ) : Prop :=
  ∃ (C : Type u) (_ : Fintype C) (_ : DecidableEq C) (label : E → C),
    Fintype.card C = s ∧
    (∀ x ∈ H, 0 < a x → ∀ y ∈ H, 0 < a y → x ≠ y → (R x y ↔ label x ≠ label y)) ∧
    ∀ c, classMass H a label c = (∑ e ∈ H, a e)/(s:ℝ)

omit [DecidableEq E] in
private theorem weights_congr_positive {C : Type u} [DecidableEq C]
    (H : Finset E) (R : E → E → Prop) (a : E → ℝ) (ha : ∀ e, 0 ≤ a e)
    (label : E → C)
    (hl : ∀ x ∈ H, 0 < a x → ∀ y ∈ H, 0 < a y → x ≠ y → (R x y ↔ label x ≠ label y))
    [DecidablePred (pairCompatible R)] [DecidablePred (pairCompatible (fun x y => label x ≠ label y))]
    (r : ℕ) : compatibleWeight H (pairCompatible R) a r =
      compatibleWeight H (pairCompatible (fun x y => label x ≠ label y)) a r := by
  classical
  unfold compatibleWeight
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTH := (Finset.mem_powersetCard.mp hT).1
  by_cases hz : ∃ e ∈ T, a e = 0
  · obtain ⟨e,he,he0⟩ := hz
    simp [Finset.prod_eq_zero he he0]
  · have hp (e : E) (he : e ∈ T) : 0 < a e := by
      apply lt_of_le_of_ne (ha e)
      intro hh
      exact hz ⟨e,he,hh.symm⟩
    have heq : pairCompatible R T ↔ pairCompatible (fun x y : E => label x ≠ label y) T := by
      constructor
      · exact fun h x hx y hy hxy => (hl x (hTH hx) (hp x hx) y (hTH hy) (hp y hy) hxy).mp (h x hx y hy hxy)
      · exact fun h x hx y hy hxy => (hl x (hTH hx) (hp x hx) y (hTH hy) (hp y hy) hxy).mpr (h x hx y hy hxy)
    simp only [heq]

/-- The quadratic extremizers are exactly the balanced complete multipartite positive supports. -/
theorem quadratic_equality_iff_balanced (H : Finset E) (R : E → E → Prop)
    [DecidablePred (pairCompatible R)] (hR : ∀ ⦃x y⦄, R x y → R y x) (hloop : ∀ x, ¬ R x x)
    (s : ℕ) (hs : 0 < s) (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ s)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hA : 0 < ∑ e ∈ H,a e) :
    compatibleWeight H (pairCompatible R) a 2 =
      (s.choose 2 : ℝ)*((∑ e ∈ H, a e)/(s:ℝ))^2 ↔ BalancedClasses H R a s := by
  classical
  constructor
  · intro hQ
    let P := {e : E // e ∈ H ∧ 0 < a e}
    let S : Setoid P :=
      ⟨fun x y => ¬ R x.val y.val, positive_nonadj_equivalence H R hR hloop s hrank a ha hQ⟩
    let : Finite P := Finite.of_injective (fun x : P => (⟨x.val,x.property.1⟩ : H))
      (fun x y h => Subtype.ext (congrArg (fun v : H => v.val) h))
    have hex : ∃ e ∈ H, 0 < a e := by
      by_contra! hn
      exact (not_lt_of_ge (Finset.sum_nonpos hn)) hA
    obtain ⟨base,hbase,hpos⟩ := hex
    let C := Quotient S
    let : Fintype C := Fintype.ofFinite _
    let : DecidableEq C := Classical.decEq _
    let mk := Quotient.mk S
    let label := fun e : E => if h : e ∈ H ∧ 0 < a e then mk ⟨e,h⟩ else mk ⟨base,hbase,hpos⟩
    have hl (x : E) (hx : x ∈ H) (hax : 0 < a x) (y : E) (hy : y ∈ H) (hay : 0 < a y)
        (_hxy : x ≠ y) : R x y ↔ label x ≠ label y := by
      have hx' : x ∈ H ∧ 0 < a x := ⟨hx,hax⟩
      have hy' : y ∈ H ∧ 0 < a y := ⟨hy,hay⟩
      simp only [label,dite_eq_left hx',dite_eq_left hy']
      constructor
      · intro hr h
        exact (Quotient.exact h : ¬ R x y) hr
      · contrapose!
        exact fun h => Quotient.sound h
    have hrep (c : C) : ∃ e ∈ H, 0 < a e ∧ label e = c := by
      refine Quotient.inductionOn c ?_
      intro x
      exact ⟨x.val,x.property.1,x.property.2,by simp [label,x.property,mk]⟩
    choose rep hrepH hrepP hlrep using hrep
    have hinj : Function.Injective rep := fun c d h =>
      ((hlrep c).symm.trans (congrArg label h)).trans (hlrep d)
    let T := Finset.univ.image rep
    have hsub : T ⊆ H := by
      intro e he
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp he
      exact hrepH c
    have hT : pairCompatible R T := by
      intro x hx y hy hxy
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hy
      apply (hl _ (hrepH c) (hrepP c) _ (hrepH d) (hrepP d) hxy).mpr
      simp only [hlrep]
      exact fun hh => hxy (congrArg rep hh)
    have hcs : Fintype.card C ≤ s := by
      simpa [T,Finset.card_image_of_injective _ hinj] using hrank T hsub hT
    have hh := weights_congr_positive H R a ha label hl 2
    have ⟨hsC,hm⟩ := extremal_part_count_and_balance H a label s hs hcs hA (hh.symm.trans hQ)
    exact ⟨C,inferInstance,inferInstance,label,hsC,hl,hm⟩
  · rintro ⟨C,fc,dc,label,hc,hl,hm⟩
    let := fc
    let := dc
    rw [weights_congr_positive H R a ha label hl 2]
    simpa only [hc] using uniform_parts_attain_weight H a label _ hm 2

/-- Exact positive-transform equality, with both directions for arbitrary nonnegative
activities on the marked family. -/
theorem transform_equality_iff_balanced {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset E) (H : Finset E) (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    (hR : ∀ ⦃x y⦄, R x y → R y x) (hloop : ∀ x, ¬ R x x)
    (s : ℕ) (hs : 0 < s) (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ s)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hA : 0 < ∑ e ∈ H, a e)
    (α : ℕ → ℝ) (hpos : ∀ r, 0 ≤ α r) (hα₂ : 0 < α 2) (hH : 2 ≤ H.card)
    (hinc : ∀ T ⊆ H, inclusionMass w M T = if pairCompatible R T then α T.card else 0) :
    transform w M H a = ∑ r ∈ Finset.range (H.card+1),
      α r * ((s.choose r:ℝ)*((∑ e ∈ H,a e)/(s:ℝ))^r) ↔ BalancedClasses H R a s := by
  classical
  constructor
  · intro heq
    exact (quadratic_equality_iff_balanced H R hR hloop s hs hrank a ha hA).mp
      (envelope_equality_implies_quadratic w M H R s hrank a ha α hpos hα₂ hH hinc heq)
  · rintro ⟨C,fc,dc,label,hc,hl,hm⟩
    let := fc
    let := dc
    rw [transform_by_rank w M H a _ α hinc]
    refine Finset.sum_congr rfl fun r _ => congrArg (α r * ·) ?_
    rw [weights_congr_positive H R a ha label hl r]
    simpa only [hc] using uniform_parts_attain_weight H a label _ hm r

end EqualityCriterion

end PoissonRoute
