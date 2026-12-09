/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.OptimalEight

@[expose] public section
namespace PoissonRoute

def pairEnds (e : EdgeCode) : Finset ℕ := {e.1,e.2}

private theorem partners_erase {b : ℕ} {v : List ℕ} (hb : b ∈ v) :
    (b,v.erase b) ∈ partners v := by
  induction v with
  | nil => simp at hb
  | cons x xs ih =>
    by_cases h : b = x
    · subst b
      simp [partners]
    · have hmem : b ∈ xs := (List.mem_cons.mp hb).resolve_left h
      rw [List.erase_cons_tail (by simpa using (Ne.symm h))]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, ih hmem, rfl⟩)

private theorem card_covered (M : Finset EdgeCode)
    (hord : ∀ e ∈ M, e.1 < e.2)
    (hdis : (M : Set EdgeCode).PairwiseDisjoint pairEnds) :
    (M.biUnion pairEnds).card = 2 * M.card := by
  rw [Finset.card_biUnion hdis]
  calc
    _ = ∑ _e ∈ M, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro e he
      simp [pairEnds, (hord e he).ne]
    _ = _ := by simp [Nat.mul_comm]

private theorem choose_pair_partner {a k : ℕ} {v : List ℕ} (M : Finset EdgeCode)
    (hsize : (a :: v).length = 2*(k+1))
    (hsort : (a :: v).Pairwise (· < ·))
    (hord : ∀ e ∈ M, e.1 < e.2)
    (hvert : ∀ e ∈ M, ∀ x ∈ pairEnds e, x ∈ a :: v)
    (hdis : (M : Set EdgeCode).PairwiseDisjoint pairEnds) :
    ∃ b ∈ v, ∀ e ∈ M, e ≠ (a,b) → ∀ x ∈ pairEnds e, x ≠ a ∧ x ≠ b := by
  let U := M.biUnion pairEnds
  have hmem {e : EdgeCode} (he : e ∈ M) {x : ℕ} (hx : x ∈ pairEnds e) : x ∈ U :=
    Finset.mem_biUnion.mpr ⟨e,he,hx⟩
  obtain ⟨hmin, hv⟩ := List.pairwise_cons.mp hsort
  by_cases ha : a ∈ U
  · obtain ⟨e,he,hea⟩ := Finset.mem_biUnion.mp ha
    have h1 : e.1 ∈ a :: v := hvert e he _ (by simp [pairEnds])
    have hleft : a = e.1 := by
      rcases (show a = e.1 ∨ a = e.2 by simpa [pairEnds] using hea) with h | h
      · exact h
      · rcases List.mem_cons.mp h1 with h1 | h1
        · exact h1.symm
        · have hx := hmin _ h1
          have hy := hord e he
          omega
    have hepair : e = (a,e.2) := Prod.ext hleft.symm rfl
    have h2 : e.2 ∈ a :: v := hvert e he _ (by simp [pairEnds])
    refine ⟨e.2, (List.mem_cons.mp h2).resolve_left (by have := hord e he; omega), ?_⟩
    intro f hf hfe x hx
    have hd := Finset.disjoint_left.mp (hdis hf he (fun h => hfe (h.trans hepair))) hx
    constructor
    · rintro rfl
      exact hd hea
    · rintro rfl
      exact hd (by simp [pairEnds])
  · have hfree : ∃ b ∈ v, b ∉ U := by
      by_contra! hc
      have hUv : U = v.toFinset := by
        apply Finset.Subset.antisymm
        · intro x hx
          obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.mp hx
          exact List.mem_toFinset.mpr ((List.mem_cons.mp (hvert e he x hxe)).resolve_left
            (fun h => ha (h ▸ hx)))
        · intro x hx
          exact hc x (List.mem_toFinset.mp hx)
      have hcard : U.card = 2*M.card := card_covered M hord hdis
      rw [hUv, List.toFinset_card_of_nodup hv.nodup] at hcard
      simp only [List.length_cons] at hsize
      omega
    obtain ⟨b,hb,hbu⟩ := hfree
    refine ⟨b,hb,?_⟩
    intro e he _ x hx
    have hxu := hmem he hx
    exact ⟨fun h => ha (h ▸ hxu), fun h => hbu (h ▸ hxu)⟩

/-- Every partial matching on an ordered even vertex set occurs in at least one
    perfect matching emitted by the recursive enumeration. -/
theorem partial_extends_to_pairings (k : ℕ) (vs : List ℕ) (M : Finset EdgeCode)
    (hsize : vs.length = 2*k)
    (hsort : vs.Pairwise (· < ·))
    (hord : ∀ e ∈ M, e.1 < e.2)
    (hvert : ∀ e ∈ M, ∀ x ∈ pairEnds e, x ∈ vs)
    (hdis : (M : Set EdgeCode).PairwiseDisjoint pairEnds) :
    ∃ f ∈ pairings k vs, M ⊆ f.toFinset := by
  induction k generalizing vs M with
  | zero =>
    have hvs : vs = [] := List.length_eq_zero_iff.mp (by simpa using hsize)
    subst vs
    refine ⟨[], by simp [pairings], ?_⟩
    intro e he
    have hx := hvert e he e.1 (by simp [pairEnds])
    simp at hx
  | succ k ih =>
    cases vs with
    | nil => simp at hsize
    | cons a v =>
      obtain ⟨b,hb,hkeep⟩ := choose_pair_partner M hsize hsort hord hvert hdis
      let N := M.erase (a,b)
      have hNM : N ⊆ M := Finset.erase_subset _ _
      have hvert' : ∀ e ∈ N, ∀ x ∈ pairEnds e, x ∈ v.erase b := by
        intro e he x hx
        obtain ⟨hxa,hxb⟩ := hkeep e (hNM he) (Finset.mem_erase.mp he).1 x hx
        exact (List.mem_erase_of_ne hxb).mpr
          ((List.mem_cons.mp (hvert e (hNM he) x hx)).resolve_left hxa)
      have hlen : (v.erase b).length = 2*k := by
        rw [List.length_erase_of_mem hb]
        simp only [List.length_cons] at hsize
        omega
      obtain ⟨f,hf,hsub⟩ := ih (v.erase b) N hlen
        (List.Pairwise.sublist List.erase_sublist (List.pairwise_cons.mp hsort).2)
        (fun e he => hord e (hNM he)) hvert'
        (fun _ he _ hg hne => hdis (hNM he) (hNM hg) hne)
      refine ⟨(a,b) :: f, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨(b,v.erase b), partners_erase hb,
          List.mem_map.mpr ⟨f,hf,rfl⟩⟩
      · intro e he
        by_cases h : e = (a,b)
        · simp [h]
        · simp only [List.toFinset_cons, Finset.mem_insert]
          exact Or.inr (hsub (Finset.mem_erase.mpr ⟨h,he⟩))

private theorem partners_sound {v : List ℕ} (hN : v.Nodup) {t : ℕ × List ℕ}
    (ht : t ∈ partners v) : t.1 ∈ v ∧ t.2 = v.erase t.1 := by
  induction v generalizing t with
  | nil => simp [partners] at ht
  | cons c v ih =>
    rcases List.mem_cons.mp ht with rfl | ht
    · simp
    · obtain ⟨⟨b,rest⟩, hmem, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hb,hr⟩ := ih (List.nodup_cons.mp hN).2 hmem
      change rest = v.erase b at hr
      have hcb : c ≠ b := fun h => (List.nodup_cons.mp hN).1 (h ▸ hb)
      exact ⟨List.mem_cons_of_mem _ hb, by
        change c :: rest = (c :: v).erase b
        rw [List.erase_cons_tail (by simpa using hcb), hr]⟩

/-- Every row of the recursive enumeration uses distinct pairs of ordered
    vertices, with disjoint endpoint sets. -/
theorem pairings_matching_on (k : ℕ) (vs : List ℕ) (hsort : vs.Pairwise (· < ·))
    (f : PairCode) (hf : f ∈ pairings k vs) :
    (∀ e ∈ f, e.1 < e.2 ∧ ∀ x ∈ pairEnds e, x ∈ vs) ∧
      (f.toFinset : Set EdgeCode).PairwiseDisjoint pairEnds := by
  induction k generalizing vs f with
  | zero =>
    by_cases h : vs.isEmpty
    · have hem : f = [] := by simpa [pairings,h] using hf
      subst f
      simp
    · simp [pairings,h] at hf
  | succ k ih =>
    cases vs with
    | nil => simp [pairings] at hf
    | cons a v =>
      obtain ⟨hmin,hv⟩ := List.pairwise_cons.mp hsort
      obtain ⟨⟨b,rest⟩, hp, hmem⟩ := List.mem_flatMap.mp hf
      obtain ⟨hb,hr⟩ := partners_sound hv.nodup hp
      change rest = v.erase b at hr
      subst rest
      obtain ⟨tail,htail,rfl⟩ := List.mem_map.mp hmem
      obtain ⟨hedges,hdis⟩ := ih _ (List.Pairwise.sublist List.erase_sublist hv) _ htail
      have hin {e : EdgeCode} (he : e ∈ tail) : Disjoint (pairEnds e) (pairEnds (a,b)) := by
        apply Finset.disjoint_left.mpr
        intro x hx hxab
        have hxv := (hedges e he).2 x hx
        rcases (show x = a ∨ x = b by simpa [pairEnds] using hxab) with rfl | rfl
        · exact (hmin _ (List.mem_of_mem_erase hxv)).false
        · exact hv.nodup.not_mem_erase hxv
      constructor
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · refine ⟨hmin _ hb, ?_⟩
          intro x hx
          rcases (show x = a ∨ x = b by simpa [pairEnds] using hx) with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ hb
        · exact ⟨(hedges _ he).1, fun x hx =>
            List.mem_cons_of_mem _ (List.mem_of_mem_erase ((hedges _ he).2 x hx))⟩
      · intro e he g hg hne
        rcases List.mem_cons.mp (List.mem_toFinset.mp he) with rfl | he
        · rcases List.mem_cons.mp (List.mem_toFinset.mp hg) with rfl | hg
          · exact (hne rfl).elim
          · exact (hin hg).symm
        · rcases List.mem_cons.mp (List.mem_toFinset.mp hg) with rfl | hg
          · exact hin he
          · exact hdis (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hg) hne

/-- Ordered codes represent unordered pairs by their smaller and larger endpoint. -/
abbrev EightEdge (e : EdgeCode) : Prop := e.1 < e.2 ∧ e.2 < 8

/-- Two coded graph edges have four distinct endpoints, once each edge is valid. -/
abbrev SeparatedEdges (a b : EdgeCode) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

/-- Intrinsic graph condition, independent of the enumerated partial matchings. -/
def IsEightMatching (M : Finset EdgeCode) : Prop :=
  (∀ e ∈ M, EightEdge e) ∧
    ∀ a ∈ M, ∀ b ∈ M, a ≠ b → SeparatedEdges a b

private theorem pairEnds_disjoint_iff (a b : EdgeCode) :
    Disjoint (pairEnds a) (pairEnds b) ↔ SeparatedEdges a b := by
  simp [pairEnds,SeparatedEdges,not_or]
  grind

set_option maxRecDepth 40000
set_option maxHeartbeats 1600000

/-- The enumerated support is exactly the family of ordinary matchings of the complete graph. -/
theorem k8_partial_iff_matching (M : Finset EdgeCode) :
    M ∈ eightPartials ↔ IsEightMatching M := by
  constructor
  · intro hm
    obtain ⟨f,hf,hmf⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨L,hL,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    have hsub := Finset.mem_powerset.mp hmf
    obtain ⟨hedges,hdis⟩ := pairings_matching_on 4 (List.range 8) List.pairwise_lt_range L hL
    refine ⟨?_, fun e he g hg hne =>
      (pairEnds_disjoint_iff e g).mp (hdis (hsub he) (hsub hg) hne)⟩
    intro e he
    obtain ⟨ho,hv⟩ := hedges e (List.mem_toFinset.mp (hsub he))
    exact ⟨ho,List.mem_range.mp (hv e.2 (by simp [pairEnds]))⟩
  · intro h
    obtain ⟨f,hf,hsub⟩ := partial_extends_to_pairings 4 (List.range 8) M
      (by decide) List.pairwise_lt_range (fun e he => (h.1 e he).1)
      (by
        intro e he x hx
        obtain ⟨hlt,hbound⟩ := h.1 e he
        rcases (show x = e.1 ∨ x = e.2 by simpa [pairEnds] using hx) with rfl | rfl
        · exact List.mem_range.mpr (hlt.trans hbound)
        · exact List.mem_range.mpr hbound)
      (fun e he g hg hne => (pairEnds_disjoint_iff e g).mpr (h.2 e he g hg hne))
    exact Finset.mem_biUnion.mpr ⟨f.toFinset, List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨f,hf,rfl⟩), Finset.mem_powerset.mpr hsub⟩

theorem eight_edge_iff (e : EdgeCode) : e ∈ eightEdges ↔ EightEdge e := by
  have h : ({e} : Finset EdgeCode) ∈ eightPartials ↔ EightEdge e := by
    rw [k8_partial_iff_matching]
    simp [IsEightMatching]
  constructor
  · intro he
    obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
    exact h.mp (Finset.mem_biUnion.mpr ⟨f,hf, Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr hef)⟩)
  · intro he
    obtain ⟨f,hf,hf'⟩ := Finset.mem_biUnion.mp (h.mpr he)
    exact Finset.mem_biUnion.mpr ⟨f,hf,Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hf')⟩

end PoissonRoute
