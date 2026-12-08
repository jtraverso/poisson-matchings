module
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

-- Inline specification definitions for a Mathlib-only Challenge (identical bodies).
section InlineSpec0
namespace PoissonRoute

noncomputable def eightLayerRay (μ u : ℝ) : ℝ :=
  1 + μ*u/((7 : ℕ) : ℝ) + (((3 : ℕ) : ℝ)*μ-((6 : ℕ) : ℝ))*u^(2 : ℕ)/((35 : ℕ) : ℝ) + (((3 : ℕ) : ℝ)*μ-((8 : ℕ) : ℝ))*u^(3 : ℕ)/((105 : ℕ) : ℝ) + (μ-((3 : ℕ) : ℝ))*u^(4 : ℕ)/((105 : ℕ) : ℝ)

end PoissonRoute
end InlineSpec0

section InlineSpec1
open Set Filter
open scoped Topology
namespace PoissonRoute

noncomputable def eightStationaryCubic (m t : ℝ) : ℝ :=
  let k := m/((7 : ℕ) : ℝ)
  let a := (((3 : ℕ) : ℝ)*m-((6 : ℕ) : ℝ))/((35 : ℕ) : ℝ)
  let b := (((3 : ℕ) : ℝ)*m-((8 : ℕ) : ℝ))/((105 : ℕ) : ℝ)
  let c := (m-((3 : ℕ) : ℝ))/((105 : ℕ) : ℝ)
  (((2 : ℕ) : ℝ)*a-k^(2 : ℕ))+(((3 : ℕ) : ℝ)*b-k*a)*t+(((4 : ℕ) : ℝ)*c-k*b)*t^(2 : ℕ)+(-k*c)*t^(3 : ℕ)

def eightOuterTest (m : ℝ) : Prop :=
  ∀ t ∈ Icc (((1581109654113 : ℕ) : ℝ)/((10 : ℕ) : ℝ)^(12 : ℕ)) (((1581109654177 : ℕ) : ℝ)/((10 : ℕ) : ℝ)^(12 : ℕ)),
    eightStationaryCubic m t = 0 → eightLayerRay m t ≤ Real.exp (m*t/((7 : ℕ) : ℝ))

noncomputable def eightMassBracket : ℕ → ℚ × ℚ
  | 0 => (3256263243110/10^12, 3256263243111/10^12)
  | n+1 => by
    classical
    let p := eightMassBracket n
    let q := (p.1+p.2)/2
    exact if eightOuterTest q then (q,p.2) else (p.1,q)

end PoissonRoute
end InlineSpec1

section InlineSpec2
open scoped BigOperators
namespace PoissonRoute

def layerSign (r d j : ℝ) : ℝ :=
  r - (((2 : ℕ) : ℝ)*r-1)*d^(2 : ℕ) - d + j*d*(((2 : ℕ) : ℝ)*d-1)

noncomputable def layerBase (r : ℕ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, ((r:ℝ)-i)/(((2 : ℕ) : ℝ)*(r:ℝ)-1-((2 : ℕ) : ℝ)*(i:ℝ))

noncomputable def layerMoment (r : ℕ) (d : ℝ) (j : ℕ) : ℝ :=
  layerBase r j * (1 - j*d/r)

noncomputable def layerProfile (r : ℕ) (d t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r+1), layerMoment r d j * t^j / j.factorial

end PoissonRoute
end InlineSpec2

section InlineSpec3
open scoped BigOperators
namespace PoissonRoute

noncomputable def sixStationary (m t : ℝ) : ℝ :=
  let k := m/((5 : ℕ) : ℝ)
  let a := (((2 : ℕ) : ℝ)*m-((3 : ℕ) : ℝ))/((15 : ℕ) : ℝ)
  let b := (m-((2 : ℕ) : ℝ))/((15 : ℕ) : ℝ)
  (((2 : ℕ) : ℝ)*a-k^(2 : ℕ))+(((3 : ℕ) : ℝ)*b-k*a)*t-k*b*t^(2 : ℕ)

end PoissonRoute
end InlineSpec3

open scoped BigOperators

namespace PoissonMatching

noncomputable def transform {E Ω : Type*} [DecidableEq E] [Fintype Ω] (w : Ω → ℝ) (M : Ω → Finset E)
    (H : Finset E) (a : E → ℝ) : ℝ :=
  ∑ u, w u * ∏ e ∈ H, (1 + if e ∈ M u then a e else 0)

def pairCompatible {E : Type*} (R : E → E → Prop) (T : Finset E) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → R i j

noncomputable def inclusionMass {E Ω : Type*} [DecidableEq E] [Fintype Ω] (w : Ω → ℝ) (M : Ω → Finset E) (T : Finset E) : ℝ :=
  ∑ u, if T ⊆ M u then w u else 0

end PoissonMatching

namespace PoissonRoute
open PoissonMatching

noncomputable def blockProfile (q m i : ℕ) : ℝ :=
  ((q * m - 1 - q * i).choose (q - 1) : ℕ)

def PoissonOn {E Ω : Type*} [DecidableEq E] [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset E) (H : Finset E) (p : ℝ) : Prop :=
  ∀ a : E → ℝ, (∀ e, 0 ≤ a e) → transform w M H a ≤ Real.exp (p * ∑ e ∈ H, a e)

abbrev Block (m q : ℕ) := {b : Finset (Fin m × Fin q) // b.card = q}

def blockDisjoint {m q : ℕ} (a b : Block m q) : Prop := Disjoint a.val b.val

noncomputable def blockPoints {m q : ℕ} (b : Block m q) : Fin q ≃ b.val :=
  (Finset.equivFinOfCardEq b.property).symm

def fillsRow {m q : ℕ} (σ : Equiv.Perm (Fin m × Fin q))
    (b : Block m q) (j : Fin m) (π : Equiv.Perm (Fin q)) : Prop :=
  ∀ u, σ ((blockPoints b u).val) = (j, π u)

noncomputable def rowSample {m q : ℕ} (σ : Equiv.Perm (Fin m × Fin q)) : Finset (Block m q) := by
  classical
  exact Finset.univ.filter fun b => ∃ j π, fillsRow σ b j π

noncomputable def rowWeight {m q : ℕ} (_ : Equiv.Perm (Fin m × Fin q)) : ℝ :=
  1 / (Nat.card (Equiv.Perm (Fin m × Fin q)) : ℝ)

abbrev TranEdge (n d : ℕ) := Fin n × (Fin d → Fin n)

abbrev TranSample (n d : ℕ) := Fin d → Equiv.Perm (Fin n)

def transMatching {n d : ℕ} (σ : TranSample n d) : Finset (TranEdge n d) :=
  Finset.univ.image (fun x => (x, fun j => σ j x))

def transDisjoint {n d : ℕ} (x y : TranEdge n d) : Prop :=
  x.1 ≠ y.1 ∧ ∀ j, x.2 j ≠ y.2 j

noncomputable def transLaw (n d : ℕ) (_ : TranSample n d) : ℝ :=
  1 / (Fintype.card (TranSample n d) : ℝ)

def partners : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | b :: bs => (b, bs) :: (partners bs).map (fun t => (t.1, b :: t.2))

abbrev EdgeCode := ℕ × ℕ

abbrev PairCode := List EdgeCode

def pairings : ℕ → List ℕ → List PairCode
  | 0, v => if v.isEmpty then [[]] else []
  | _ + 1, [] => []
  | k + 1, a :: v => (partners v).flatMap (fun t =>
      (pairings k t.2).map (fun tail => (a,t.1) :: tail))

def allEight : List PairCode := pairings 4 (List.range 8)

def eightOutcomes : Finset (Finset EdgeCode) := (allEight.map List.toFinset).toFinset

def eightEdges : Finset EdgeCode := eightOutcomes.biUnion id

def eightPartials : Finset (Finset EdgeCode) := eightOutcomes.biUnion Finset.powerset

noncomputable def partialMarginal (w : Finset EdgeCode → ℝ) (e : EdgeCode) : ℝ :=
  ∑ m ∈ eightPartials, if e ∈ m then w m else 0

noncomputable def oddObserved {m : ℕ} (H : Finset (Block m 2))
    (σ : Equiv.Perm (Fin m × Fin 2)) : Finset (Block m 2) :=
  H ∩ rowSample σ

noncomputable def retentionWeight {E : Type*} [DecidableEq E] (q : E → ℝ) (S T : Finset E) : ℝ :=
  (∏ e ∈ T, q e) * ∏ e ∈ S \ T, (1 - q e)

def IsUnorderedPartition {m q : ℕ} (F : Finset (Block m q)) : Prop :=
  pairCompatible blockDisjoint F ∧ F.biUnion Subtype.val = Finset.univ

noncomputable def partitionPointMass {m q : ℕ} (F : Finset (Block m q)) : ℝ :=
  ∑ σ : Equiv.Perm (Fin m × Fin q), if rowSample σ = F then rowWeight σ else 0

abbrev EightEdge (e : EdgeCode) : Prop := e.1 < e.2 ∧ e.2 < 8

abbrev SeparatedEdges (a b : EdgeCode) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

def IsEightMatching (M : Finset EdgeCode) : Prop :=
  (∀ e ∈ M, EightEdge e) ∧
    ∀ a ∈ M, ∀ b ∈ M, a ≠ b → SeparatedEdges a b

noncomputable def compatibleSubfamilies {E : Type*} [DecidableEq E]
    (R : E → E → Prop) (H : Finset E) : Finset (Finset E) := by
  classical
  exact H.powerset.filter (pairCompatible R)

noncomputable def disjointRank {E : Type*} [DecidableEq E]
    (R : E → E → Prop) (H : Finset E) : ℕ :=
  (compatibleSubfamilies R H).sup Finset.card

def cyclicRoundPerm {V : Type*} [AddCommGroup V] (i : V) : Equiv.Perm V where
  toFun x := i + i - x
  invFun x := i + i - x
  left_inv x := sub_sub_cancel (i + i) x
  right_inv x := sub_sub_cancel (i + i) x

noncomputable def uniformEight (m : Finset EdgeCode) : ℝ :=
  if m ∈ eightOutcomes then 1/((105 : ℕ) : ℝ) else 0

def PairwiseIncident {V : Type*} (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, ∃ x, x ∈ e ∧ x ∈ f

def StarOrTriangle {V : Type*} [DecidableEq V] (H : Finset (Finset V)) : Prop :=
  H = ∅ ∨ (∃ x, ∀ e ∈ H, x ∈ e) ∨
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ H = {{a,b},{b,c},{a,c}}

theorem equipartition_pushforward_uniform {m q : ℕ} (hq : 0 < q) {F : Finset (Block m q)}
    (hF : IsUnorderedPartition F) :
    partitionPointMass F = 1 / (Nat.card {G : Finset (Block m q) // IsUnorderedPartition G} : ℝ) := by sorry

theorem equipartition_floor_iff {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (H : Finset (Block m q)) :
    PoissonOn rowWeight rowSample H (1 / blockProfile q m 0) ↔
      disjointRank blockDisjoint H ≤ (q*m-1).choose (q-1) /
        ((q*m-1).choose (q-1) - (q*m-1-q).choose (q-1)) := by sorry

theorem transversal_poisson_rank_iff {n d : ℕ} (hn : 0 < n) (H : Finset (TranEdge n d)) :
    PoissonOn (transLaw n d) transMatching H (1 / (n:ℝ)^d) ↔
      ((disjointRank transDisjoint H : ℝ)-1) * (n:ℝ)^d ≤
      (disjointRank transDisjoint H : ℝ) * ((n-1 : ℕ):ℝ)^d := by sorry

theorem three_classes_half_iff {n : ℕ} (hn : 2 ≤ n) (H : Finset (TranEdge n 2)) :
    PoissonOn (transLaw n 2) transMatching H (1 / (n:ℝ)^2) ↔
      disjointRank transDisjoint H ≤ n/2 := by sorry

theorem perfect_pairing_poisson_iff_no_marked_perfect {m : ℕ} (hm : 2 ≤ m)
    (H : Finset (Block m 2)) :
    PoissonOn rowWeight rowSample H (1 / blockProfile 2 m 0) ↔
      ¬ ∃ K ⊆ H, pairCompatible blockDisjoint K ∧ K.card = m := by sorry

theorem odd_exact_rounding {m : ℕ} (hm : 2 ≤ m) (dummy : Fin m × Fin 2)
    (H : Finset (Block m 2)) (havoid : ∀ e ∈ H, dummy ∉ e.val)
    (z : Block m 2 → ℝ) (hz : ∀ e, 0 ≤ z e)
    (hzcap : ∀ e ∈ H, z e ≤ 1 / blockProfile 2 m 0) :
    let p := 1 / blockProfile 2 m 0
    let q := fun e => if e ∈ H then z e / p else 0
    let S := oddObserved H
    (∀ σ T, 0 ≤ rowWeight σ * retentionWeight q (S σ) T) ∧
    (∑ σ, rowWeight σ * ∑ T ∈ (S σ).powerset, retentionWeight q (S σ) T) = 1 ∧
    (∀ e, (∑ σ, rowWeight σ * ∑ T ∈ (S σ).powerset,
      retentionWeight q (S σ) T * (if e ∈ T then (1 : ℝ) else 0)) =
        if e ∈ H then z e else 0) ∧
    (∑ σ, rowWeight σ * ∑ T ∈ (S σ).powerset,
      retentionWeight q (S σ) T * (T.card : ℝ)) = ∑ e ∈ H, z e ∧
    (∀ a : Block m 2 → ℝ, (∀ e, 0 ≤ a e) →
      (∑ σ, rowWeight σ * ∑ T ∈ (S σ).powerset,
         retentionWeight q (S σ) T * ∏ e ∈ T, (1+a e)) ≤
        Real.exp (∑ e ∈ H, z e*a e)) := by sorry

theorem uniformEight_attains :
    (∀ m ∈ eightPartials, 0 ≤ uniformEight m) ∧
    (∑ m ∈ eightPartials, uniformEight m = 1) ∧
    (∀ e ∈ eightEdges, partialMarginal uniformEight e = 1/7) ∧
    (∑ m ∈ eightPartials, uniformEight m * (m.card : ℝ) = 4) := by sorry

theorem k8_partial_iff_matching (M : Finset EdgeCode) :
    M ∈ eightPartials ↔ IsEightMatching M := by sorry

theorem k8_optimal_obstruction (w : Finset EdgeCode → ℝ)
    (hpos : ∀ m ∈ eightPartials, 0 ≤ w m)
    (hn : ∑ m ∈ eightPartials, w m = 1)
    (hcap : ∀ e ∈ eightEdges, partialMarginal w e ≤ 1/7)
    (hmass : ∑ m ∈ eightPartials, w m * (m.card : ℝ) = 4) :
    ∃ f ∈ eightOutcomes, ∃ u : ℝ, 0 < u ∧
      Real.exp ((4/7)*u) <
        ∑ m ∈ eightPartials, w m * (1+u)^((f ∩ m).card) := by sorry

theorem cyclicRoundPerm_fiber_card {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] (R : ℕ)
    (hV : Fintype.card V = 2 * R + 1)
    (h2 : Function.Injective (fun x : V => 2 • x)) (i : V)
    (τ : Equiv.Perm V) (hτ : τ.cycleType = Multiset.replicate R 2) :
    Nat.card {k : ConjAct (Equiv.Perm V) // k • cyclicRoundPerm i = τ} =
      2^R * R.factorial := by sorry

theorem pairwiseIncident_iff_starOrTriangle {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (hsize : ∀ e ∈ H, e.card = 2) :
    PairwiseIncident H ↔ StarOrTriangle H := by sorry

section PartMasses
variable {E C : Type*} [DecidableEq E] [DecidableEq C] [Fintype C]
noncomputable def classMass (H : Finset E) (a : E → ℝ) (label : E → C) (c : C) :=
  ∑ e ∈ H, if label e = c then a e else 0
end PartMasses

universe u
section EqualityCriterion
variable {E : Type u} [DecidableEq E]
def BalancedClasses (H : Finset E) (R : E → E → Prop) (a : E → ℝ) (s : ℕ) : Prop :=
  ∃ (C : Type u) (_ : Fintype C) (_ : DecidableEq C) (label : E → C),
    Fintype.card C = s ∧
    (∀ x ∈ H, 0 < a x → ∀ y ∈ H, 0 < a y → x ≠ y → (R x y ↔ label x ≠ label y)) ∧
    ∀ c, classMass H a label c = (∑ e ∈ H, a e)/(s:ℝ)

theorem transform_equality_iff_balanced {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset E) (H : Finset E) (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    (hR : ∀ ⦃x y⦄, R x y → R y x) (hloop : ∀ x, ¬ R x x)
    (s : ℕ) (hs : 0 < s) (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ s)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hA : 0 < ∑ e ∈ H, a e)
    (α : ℕ → ℝ) (hpos : ∀ r, 0 ≤ α r) (hα₂ : 0 < α 2) (hH : 2 ≤ H.card)
    (hinc : ∀ T ⊆ H, inclusionMass w M T = if pairCompatible R T then α T.card else 0) :
    transform w M H a = ∑ r ∈ Finset.range (H.card+1),
      α r * ((s.choose r:ℝ)*((∑ e ∈ H,a e)/(s:ℝ))^r) ↔ BalancedClasses H R a s := by sorry
end EqualityCriterion

theorem k8_average_factorial_excess (w : Finset EdgeCode → ℝ)
    (hn : ∑ m ∈ eightOutcomes, w m = 1) :
    (∑ f ∈ eightOutcomes,
      ((∑ m ∈ eightOutcomes, w m * (2 * (((f ∩ m).card).choose 2 : ℝ))) -
        (4 / 7 : ℝ)^2)) / 105 = 4 / 245 := by sorry

theorem joint_exponential_test {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E) (H : Finset E) (p : ℝ)
    (hp : PoissonOn w M H p) (h : E → ℝ) (hh : ∀ e, 0 ≤ h e) :
    (∑ ω, w ω * Real.exp (∑ e ∈ H, if e ∈ M ω then h e else 0)) ≤
      Real.exp (p * ∑ e ∈ H, (Real.exp (h e)-1)) := by sorry

theorem weighted_positive_test {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E) (H : Finset E) (p : ℝ) (hp₀ : 0 ≤ p)
    (hp : PoissonOn w M H p) (v : E → ℝ) (hv₀ : ∀ e, 0 ≤ v e)
    (hv₁ : ∀ e, v e ≤ 1) (l : ℝ) (hl : 0 ≤ l) :
    (∑ ω, w ω * Real.exp (∑ e ∈ H, if e ∈ M ω then l*v e else 0)) ≤
      Real.exp ((p * ∑ e ∈ H, v e) * (Real.exp l - 1)) := by sorry

theorem equipartition_poisson_iff_all {q m : ℕ} (H K : Finset (Block m q))
    (hKH : K ⊆ H) (hK : pairCompatible blockDisjoint K)
    (hrank : ∀ T ⊆ H, pairCompatible blockDisjoint T → T.card ≤ K.card) :
    PoissonOn rowWeight rowSample H (1 / blockProfile q m 0) ↔
      ((K.card:ℝ)-1)*blockProfile q m 0 ≤ (K.card:ℝ)*blockProfile q m 1 := by sorry

theorem triple_blocks_half_iff {m : ℕ} (hm : 2 ≤ m) (H : Finset (Block m 3)) :
    PoissonOn rowWeight rowSample H (1 / blockProfile 3 m 0) ↔
      disjointRank blockDisjoint H ≤ m/2 := by sorry

theorem four_classes_thirds_iff {n : ℕ} (hn : 2 ≤ n) (H : Finset (TranEdge n 3)) :
    PoissonOn (transLaw n 3) transMatching H (1 / (n:ℝ)^3) ↔
      disjointRank transDisjoint H ≤ (n+1)/3 := by sorry

theorem transversal_rank_sandwich {n d : ℕ} (hn : 0 < n) (H : Finset (TranEdge n d)) :
    (d * disjointRank transDisjoint H ≤ n →
      PoissonOn (transLaw n d) transMatching H (1 / (n:ℝ)^d)) ∧
    (PoissonOn (transLaw n d) transMatching H (1 / (n:ℝ)^d) →
      d * disjointRank transDisjoint H ≤ n+d-1) := by sorry

theorem transversal_divisible_iff {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : d ∣ n)
    (H : Finset (TranEdge n d)) :
    PoissonOn (transLaw n d) transMatching H (1 / (n:ℝ)^d) ↔
      disjointRank transDisjoint H ≤ n/d := by sorry

theorem sharp_partition_test_moment {m q : ℕ} (hq : 0 < q) {Ω : Type*} [Fintype Ω]
    (S : Ω → Finset (Block m q)) (w : Ω → ℝ)
    (hS : ∀ ω, w ω ≠ 0 → IsUnorderedPartition (S ω)) (hw : ∑ ω, w ω = 1) (r : ℕ) :
    (∃ F : Finset (Block m q), IsUnorderedPartition F ∧
      (m.choose r : ℝ) / (∏ i ∈ Finset.range r, blockProfile q m i) ≤
        ∑ ω, w ω * (((S ω ∩ F).card.choose r : ℕ) : ℝ)) ∧
    (∀ F : Finset (Block m q), IsUnorderedPartition F →
      (∑ σ, rowWeight σ * (((rowSample σ ∩ F).card.choose r : ℕ) : ℝ)) =
        (m.choose r : ℝ) / (∏ i ∈ Finset.range r, blockProfile q m i)) := by sorry

theorem sharp_optimal_even_matching_excess {m : ℕ} (hm : 2 ≤ m) {Ω : Type*} [Fintype Ω]
    (S : Ω → Finset (Block m 2)) (hS : ∀ ω, pairCompatible blockDisjoint (S ω))
    (w : Ω → ℝ) (hpos : ∀ ω, 0 ≤ w ω) (hw : ∑ ω, w ω = 1)
    (hmass : ∑ ω, w ω * ((S ω).card : ℝ) = m) :
    (∃ F : Finset (Block m 2), IsUnorderedPartition F ∧
      (m : ℝ) / ((2*m-1)^2*(2*m-3)) ≤
        2*(∑ ω, w ω * (((S ω ∩ F).card.choose 2 : ℕ) : ℝ)) -
          ((m:ℝ)/(2*m-1))^2) ∧
    (∀ F : Finset (Block m 2), IsUnorderedPartition F →
      2*(∑ σ, rowWeight σ * (((rowSample σ ∩ F).card.choose 2 : ℕ) : ℝ)) -
        ((m:ℝ)/(2*m-1))^2 = (m : ℝ) / ((2*m-1)^2*(2*m-3))) := by sorry

theorem k8_hit_transform_minimax (t : ℝ) :
    (∀ w : Finset EdgeCode → ℝ, (∀ m ∈ eightPartials, 0 ≤ w m) →
      (∑ m ∈ eightPartials, w m = 1) →
      (∑ m ∈ eightPartials, w m * (m.card:ℝ) = 4) →
      ∃ f ∈ eightOutcomes,
        (60+32*t+12*t^2+t^4)/105 ≤
          ∑ m ∈ eightPartials, w m * t^((f ∩ m).card)) ∧
      (∀ f ∈ eightOutcomes,
        (∑ m ∈ eightPartials, uniformEight m * t^((f ∩ m).card)) =
          (60+32*t+12*t^2+t^4)/105) := by sorry

theorem k8_doubling_minimax :
    Real.exp (4/7) < (188/105 : ℝ) ∧
    (∀ w : Finset EdgeCode → ℝ, (∀ m ∈ eightPartials, 0 ≤ w m) →
      (∑ m ∈ eightPartials, w m = 1) →
      (∑ m ∈ eightPartials, w m * (m.card:ℝ) = 4) →
      ∃ f ∈ eightOutcomes, (188/105 : ℝ) ≤
        ∑ m ∈ eightPartials, w m * 2^((f ∩ m).card)) ∧
    (∀ f ∈ eightOutcomes, (∑ m ∈ eightPartials, uniformEight m * 2^((f ∩ m).card)) =
      (188/105 : ℝ)) := by sorry

theorem benchmark_iff_maximum_ray {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E)
    (H K : Finset E) (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    (hmass : ∀ T ⊆ H, 0 ≤ inclusionMass w M T)
    (hKH : K ⊆ H) (hK : pairCompatible R K)
    (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ K.card)
    (α : ℕ → ℝ)
    (hinc : ∀ T ⊆ H, inclusionMass w M T = if pairCompatible R T then α T.card else 0)
    (F : ℝ → ℝ) :
    (∀ a : E → ℝ, (∀ e ∈ H, 0 ≤ a e) → transform w M H a ≤ F (∑ e ∈ H, a e)) ↔
      ∀ t : ℝ, 0 ≤ t → transform w M K (fun _ => t) ≤ F ((K.card : ℝ) * t) := by sorry

theorem finite_law_poisson_iff_secants {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E)
    (H K : Finset E) (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    (hKH : K ⊆ H) (hK : pairCompatible R K)
    (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ K.card)
    (B : ℕ → ℝ) (hpos : ∀ i < K.card, 0 < B i)
    (hsec : ∀ i, 2 ≤ i → i < K.card → B 0 - B i ≤ (i:ℝ)*(B 0 - B 1))
    (hinc : ∀ T ⊆ H, inclusionMass w M T =
      if pairCompatible R T then 1 / ∏ i ∈ Finset.range T.card, B i else 0) :
    (∀ a : E → ℝ, (∀ e ∈ H, 0 ≤ a e) →
      transform w M H a ≤ Real.exp ((1/B 0)*(∑ e ∈ H, a e))) ↔
      K.card ≤ 1 ∨ ((K.card:ℝ)-1)*B 0 ≤ (K.card:ℝ)*B 1 := by sorry

theorem eight_capped_poisson_mass_secant {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (7/2:ℝ)^(((M i) ∩ F).card)) ≤
        Real.exp ((5/2) * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    (∑ i, w i * ((M i).card : ℝ)) < 289/80 := by sorry

theorem eight_capped_poisson_mass_variance {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (5/2:ℝ)^(((M i) ∩ F).card)) ≤
        Real.exp ((3/2) * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    (∑ i, w i * ((M i).card : ℝ)) < 701/200 := by sorry

theorem eight_retained_explicit_law :
    ∃ (w : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → ℝ)
      (M : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → Finset (Block 4 2)),
      (∀ σ, w (σ, none) = rowWeight σ * (41/160) ∧ M (σ, none) = rowSample σ) ∧
      (∀ σ v, w (σ, some v) = rowWeight σ * (119/1280) ∧
        M (σ, some v) = (rowSample σ).filter (fun e => v ∉ e.val)) ∧
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω) = 1 ∧
      (∀ ω, pairCompatible blockDisjoint (M ω)) ∧
      (∀ e : Block 4 2, inclusionMass w M {e} = 521/4480 ∧ inclusionMass w M {e} ≤ 1/7) ∧
      (∑ ω, w ω * ((M ω).card : ℝ)) = 521/160 ∧
      (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
        transform w M Finset.univ a ≤ Real.exp ((521/4480) * ∑ e, a e)) := by sorry

theorem partition_hit_score_minimax {m q : ℕ} (hq : 0 < q)
    (φ : ℕ → ℝ) (G : Finset (Block m q)) (hG : IsUnorderedPartition G)
    {Ω : Type*} [Fintype Ω] (S : Ω → Finset (Block m q)) (w : Ω → ℝ)
    (hS : ∀ ω, w ω ≠ 0 → IsUnorderedPartition (S ω)) (hw : ∑ ω, w ω = 1) :
    (∃ F : Finset (Block m q), IsUnorderedPartition F ∧
      (∑ σ, rowWeight σ * φ ((G ∩ rowSample σ).card)) ≤
        ∑ ω, w ω * φ ((S ω ∩ F).card)) ∧
    (∀ F : Finset (Block m q), IsUnorderedPartition F →
      (∑ σ, rowWeight σ * φ ((rowSample σ ∩ F).card)) =
      ∑ σ, rowWeight σ * φ ((G ∩ rowSample σ).card)) := by sorry

theorem partition_hit_polynomial_minimax {m q : ℕ} (hq : 0 < q)
    (t : ℝ) {Ω : Type*} [Fintype Ω] (S : Ω → Finset (Block m q)) (w : Ω → ℝ)
    (hS : ∀ ω, w ω ≠ 0 → IsUnorderedPartition (S ω)) (hw : ∑ ω, w ω = 1) :
    (∃ F : Finset (Block m q), IsUnorderedPartition F ∧
      (∑ r ∈ Finset.range (m+1), (t-1)^r * ((m.choose r : ℝ) /
        ∏ i ∈ Finset.range r, blockProfile q m i)) ≤
        ∑ ω, w ω * t^((S ω ∩ F).card)) ∧
    (∀ F : Finset (Block m q), IsUnorderedPartition F →
      (∑ σ, rowWeight σ * t^((rowSample σ ∩ F).card)) =
      ∑ r ∈ Finset.range (m+1), (t-1)^r * ((m.choose r : ℝ) /
        ∏ i ∈ Finset.range r, blockProfile q m i)) := by sorry

theorem eight_constant_test_mass_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (h : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (1+15811/10000:ℝ)^((M i ∩ F).card)) ≤
        Real.exp ((∑ i, w i*((M i).card:ℝ))*(15811/10000)/7)) :
    (∑ i, w i * ((M i).card : ℝ)) < 26125/8023 := by sorry

theorem eight_uniform_mass_criterion (μ : ℝ) (h3 : 3 ≤ μ) (h4 : μ ≤ 4) :
    (∃ (w : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → ℝ)
      (M : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → Finset (Block 4 2)),
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω)=1 ∧ (∀ ω, pairCompatible blockDisjoint (M ω)) ∧
      (∀ e : Block 4 2, inclusionMass w M {e}=μ/28) ∧ (∑ ω, w ω*((M ω).card:ℝ))=μ ∧
      (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
        transform w M Finset.univ a ≤ Real.exp ((μ/28)*∑ e, a e))) ↔
    ∀ u : ℝ, 0 ≤ u → 1+μ*u/7+(3*μ-6)*u^2/35+(3*μ-8)*u^3/105+(μ-3)*u^4/105 ≤ Real.exp (μ*u/7) := by sorry

theorem eight_improved_layer_law :
    ∃ (w : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → ℝ)
      (M : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → Finset (Block 4 2)),
      (∀ σ, w (σ,none) = rowWeight σ * (849/3313) ∧ M (σ,none) = rowSample σ) ∧
      (∀ σ v, w (σ,some v) = rowWeight σ * ((4-10788/3313)/8) ∧
        M (σ,some v) = (rowSample σ).filter (fun e => v ∉ e.val)) ∧
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω)=1 ∧ (∀ ω, pairCompatible blockDisjoint (M ω)) ∧
      (∀ e : Block 4 2, inclusionMass w M {e} = (10788/3313)/28 ∧ inclusionMass w M {e} ≤ 1/7) ∧
      (∑ ω, w ω*((M ω).card:ℝ)) = 10788/3313 ∧
      (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
        transform w M Finset.univ a ≤ Real.exp (((10788/3313)/28)*∑ e, a e)) := by sorry

theorem eight_capped_poisson_mass_edge_chord {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (3:ℝ)^(((M i) ∩ F).card)) ≤
        Real.exp (2 * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    (∑ i, w i * ((M i).card : ℝ)) < 434/125 := by sorry

theorem perfect_weight_constant_iff_vertex_potentials {m : ℕ} (hm : 2 ≤ m)
    (p : Block m 2 → ℝ) :
    (∃ c : ℝ, ∀ F : Finset (Block m 2), IsUnorderedPartition F → (∑ e ∈ F, p e) = c) ↔
    ∃ b : (Fin m × Fin 2) → ℝ, ∀ e : Block m 2, p e = ∑ v ∈ e.val, b v := by sorry

theorem perfect_weight_stability {m : ℕ} (hm : 2 ≤ m) (p : Block m 2 → ℝ)
    (c ε : ℝ)
    (hc : ∀ F : Finset (Block m 2), IsUnorderedPartition F → |(∑ f ∈ F, p f)-c| ≤ ε) :
    ∃ b : (Fin m × Fin 2) → ℝ, ∀ e : Block m 2,
      |p e - ∑ v ∈ e.val, b v| ≤ ((2*(m:ℝ)-3)/(2*m-2))*ε := by sorry

theorem perfect_weight_second_moment {m : ℕ} (hm : 2 ≤ m) (p : Block m 2 → ℝ) :
    ((2*(m:ℝ)-1)*(2*m-3)) * (∑ σ, rowWeight σ * (∑ e ∈ rowSample σ,p e)^2) =
      (2*m-2)*(∑ e,p e ^ 2) + (∑ e,p e)^2 -
        ∑ v, (∑ e : Block m 2, if v ∈ e.val then p e else 0)^2 := by sorry

theorem perfect_thinning_iff {m : ℕ} (hm : 2 ≤ m) (r : Block m 2 → ℝ) (hr : ∀ e, 0 ≤ r e) :
    (∀ a : Block m 2 → ℝ, (∀ e, 0 ≤ a e) →
      (∑ σ, rowWeight σ * ∑ T ∈ (rowSample σ).powerset,
        retentionWeight r (rowSample σ) T * ∏ e ∈ T, (1+a e)) ≤
        Real.exp ((1/blockProfile 2 m 0) * ∑ e, r e*a e)) ↔
      ¬ ∃ K : Finset (Block m 2), (∀ e ∈ K, 0 < r e) ∧
        pairCompatible blockDisjoint K ∧ K.card = m := by sorry

theorem independent_thinning_sharp_mass {m : ℕ} (hm : 2 ≤ m) (dummy : Fin m × Fin 2) :
    let admissible := fun r : Block m 2 → ℝ =>
      (∀ e, 0 ≤ r e ∧ r e ≤ 1) ∧
      ∀ a : Block m 2 → ℝ, (∀ e, 0 ≤ a e) →
        (∑ σ, rowWeight σ * ∑ T ∈ (rowSample σ).powerset,
          retentionWeight r (rowSample σ) T * ∏ e ∈ T, (1+a e)) ≤
        Real.exp ((1/blockProfile 2 m 0) * ∑ e, r e*a e)
    let mass := fun r : Block m 2 → ℝ => ∑ σ, rowWeight σ * ∑ T ∈ (rowSample σ).powerset,
      retentionWeight r (rowSample σ) T * (T.card:ℝ)
    (∀ r, admissible r → mass r ≤ (m:ℝ) - 1) ∧
      ∃ r, admissible r ∧ mass r = (m:ℝ) - 1 ∧
        ∀ e, r e = if dummy ∈ e.val then 0 else 1 := by sorry

theorem perfect_thinning_mixture_failure {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r) :
    (∀ (F : Finset (Block m 2)) (a : Block m 2 → ℝ), (∀ e, 0 ≤ a e) →
      (∑ T ∈ F.powerset, retentionWeight (fun _ => r) F T * ∏ e ∈ T, (1+a e)) ≤
        Real.exp (∑ e ∈ F, r*a e)) ∧
    ¬ (∀ a : Block m 2 → ℝ, (∀ e, 0 ≤ a e) →
      (∑ σ, rowWeight σ * ∑ T ∈ (rowSample σ).powerset,
        retentionWeight (fun _ => r) (rowSample σ) T * ∏ e ∈ T, (1+a e)) ≤
        Real.exp ((1/blockProfile 2 m 0) * ∑ e, r*a e)) := by sorry

theorem adaptive_product_budget {S : Type*} [Fintype S] (n : ℕ)
    (K Z : ℕ → S → S → ℝ) (v B L : ℕ → S → ℝ)
    (hv : ∀ i s, 0 ≤ v i s)
    (hK : ∀ i < n, ∀ s t, 0 ≤ K i s t) (hZ : ∀ i < n, ∀ s t, 0 ≤ Z i s t)
    (hnext : ∀ i < n, ∀ t, v (i+1) t = ∑ s, v i s * (K i s t * Z i s t))
    (hlocal : ∀ i < n, ∀ s, (∑ t, K i s t * Z i s t) ≤ Real.exp (L i s))
    (hbudget : ∀ i < n, ∀ s t, 0 < K i s t → L i s + B (i+1) t ≤ B i s)
    (hend : ∀ t, 0 ≤ B n t) :
    (∑ t, v n t) ≤ ∑ s, v 0 s * Real.exp (B 0 s) := by sorry

theorem adaptive_factorial_budget {S Ω : Type*} [Fintype S] [Fintype Ω]
    (n R : ℕ) (K : ℕ → S → S → ℝ) (X : ℕ → S → S → ℕ)
    (V : ℕ → S → Ω → ℝ) (N : ℕ → S → Ω → ℕ) (A B : ℕ → S → ℝ)
    (hK : ∀ i < n, ∀ s t, 0 ≤ K i s t)
    (hB : ∀ i ≤ n, ∀ s, 0 ≤ B i s)
    (hbudget : ∀ i < n, ∀ s t, 0 < K i s t → B (i+1) t ≤ B i s - A i s)
    (hX : ∀ i < n, ∀ s k, k ≤ R →
      (∑ t, K i s t * ((X i s t).choose k : ℝ)) ≤ (A i s)^k/(k.factorial:ℝ))
    (hnext : ∀ i < n, ∀ s k, k ≤ R →
      (∑ ω, V i s ω * ((N i s ω).choose k : ℝ)) =
        ∑ t, K i s t * ∑ ω, V (i+1) t ω * ((X i s t + N (i+1) t ω).choose k : ℝ))
    (hend : ∀ s k, k ≤ R → (∑ ω, V n s ω * ((N n s ω).choose k : ℝ)) ≤
      (B n s)^k/(k.factorial:ℝ)) :
    ∀ i ≤ n, ∀ s k, k ≤ R →
      (∑ ω, V i s ω * ((N i s ω).choose k : ℝ)) ≤ (B i s)^k/(k.factorial:ℝ) := by sorry

theorem positive_tests_iff_compatible {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E) (H : Finset E) (R : E → E → Prop)
    (p : E → ℝ) (hp : ∀ e ∈ H, 0 < p e) (F : ℝ → ℝ)
    (hw : ∀ T ⊆ H, ¬pairCompatible R T → inclusionMass w M T=0) :
    (∀ a : E → ℝ, (∀ e, 0 ≤ a e) → transform w M H a ≤ F (∑ e ∈ H, p e*a e)) ↔
    (∀ K ⊆ H, pairCompatible R K → ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
      transform w M K a ≤ F (∑ e ∈ K, p e*a e)) := by sorry

theorem eight_negative_activity_upper (x : Block 4 2 → ℝ) (hx : ∀ e, 0 ≤ x e) :
    let z := ∑ e, x e
    transform rowWeight rowSample Finset.univ (fun e => -x e) ≤
      1-z/7+3*z^2/280-z^3/1680+z^4/26880 := by sorry

theorem eight_negative_activity_attained (F : Finset (Block 4 2)) (hF : IsUnorderedPartition F)
    (z : ℝ) :
    transform rowWeight rowSample F (fun _ => -(z/4)) =
      1-z/7+3*z^2/280-z^3/1680+z^4/26880 := by sorry

theorem eight_capped_poisson_mass_sharp_profile {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (3:ℝ)^(((M i) ∩ F).card)) ≤
        Real.exp (2 * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    (∑ i, w i * ((M i).card : ℝ)) < 482/139 := by sorry

theorem eight_capped_poisson_mass_activity_twenty_one_tenths {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (31/10:ℝ)^(((M i) ∩ F).card)) ≤
        Real.exp ((21/10) * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    (∑ i, w i * ((M i).card : ℝ)) < 346741/100000 := by sorry

theorem adaptive_product_budget_initial {S : Type*} [Fintype S] (n : ℕ)
    (K Z : ℕ → S → S → ℝ) (v B L : ℕ → S → ℝ)
    (hv₀ : ∀ s, 0 ≤ v 0 s)
    (hK : ∀ i < n, ∀ s t, 0 ≤ K i s t) (hZ : ∀ i < n, ∀ s t, 0 ≤ Z i s t)
    (hnext : ∀ i < n, ∀ t, v (i+1) t = ∑ s, v i s * (K i s t * Z i s t))
    (hlocal : ∀ i < n, ∀ s, (∑ t, K i s t * Z i s t) ≤ Real.exp (L i s))
    (hbudget : ∀ i < n, ∀ s t, 0 < K i s t → L i s + B (i+1) t ≤ B i s)
    (hend : ∀ t, 0 ≤ B n t) :
    (∑ t, v n t) ≤ ∑ s, v 0 s * Real.exp (B 0 s) := by sorry

theorem eight_exact_deficit_profile {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (u : ℝ) (hu : 0 ≤ u)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i*(1+u)^((M i ∩ F).card)) ≤ Real.exp (u*∑ i, w i*((M i ∩ F).card : ℝ))) :
    let D := 4-∑ i, w i*((M i).card:ℝ)
    let d := fun e : Block 4 2 => 1/7-∑ i, if e ∈ M i then w i else 0
    let z := ∑ e, (1-Real.exp (-u*d e))
    (∑ e, d e) = D ∧ (∀ e, 0 ≤ d e ∧ d e ≤ 1/7) ∧
      (1+4*u/7+6*u^2/35+4*u^3/105+u^4/105) -
        (u/7+3*u^2/35+3*u^3/105+u^4/105)*D ≤
      Real.exp (u*(4/7))*(1-z/7+3*z^2/280-z^3/1680+z^4/26880) := by sorry

theorem box_two_secant_budget {E : Type*} [Fintype E] (d : E → ℝ)
    (f : ℝ → ℝ) (c r b l h : ℝ) (k : ℕ)
    (hc : 0 ≤ c) (hl : 0 ≤ l) (hh : 0 ≤ h) (hd : ∀ e, 0 ≤ d e ∧ d e ≤ c)
    (hlo : ∀ x, 0 ≤ x → x ≤ r → (b+l)*x ≤ f x)
    (hhi : ∀ x, r ≤ x → x ≤ c → b*x+h*(c-x) ≤ f x) :
    let D := ∑ e, d e
    b*D + min (l*(D-k*c)) (h*((k+1)*c-D)) ≤ ∑ e, f (d e) := by sorry

theorem eight_capped_mass_two_secants {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i*(31/10:ℝ)^((M i ∩ F).card)) ≤ Real.exp ((21/10)*∑ i, w i*((M i ∩ F).card : ℝ))) :
    (∑ i, w i*((M i).card : ℝ)) < 6921/2000 := by sorry

theorem perfect_weight_variance_projection {m : ℕ} (hm : 2 ≤ m) (p : Block m 2 → ℝ) :
    let μ := (∑ e, p e)/(2*(m:ℝ)-1)
    let b := fun v : Fin m × Fin 2 =>
      ((∑ e : Block m 2, if v ∈ e.val then p e else 0)-μ)/(2*(m:ℝ)-2)
    let r := fun e : Block m 2 => p e - ∑ v ∈ e.val, b v
    (∑ σ, rowWeight σ*((∑ e ∈ rowSample σ, p e)-μ)^2) =
      ((2*(m:ℝ)-2)/((2*m-1)*(2*m-3)))*∑ e,r e^2 ∧
    ∀ a : (Fin m × Fin 2) → ℝ, (∑ e : Block m 2, (p e - ∑ v ∈ e.val, a v)^2) =
      (∑ e,r e^2) + ∑ e : Block m 2, (∑ v ∈ e.val, (b v-a v))^2 := by sorry

theorem eight_perfect_weight_stability_obstruction :
    ∃ p : Block 4 2 → ℝ,
      (∀ F : Finset (Block 4 2), IsUnorderedPartition F → |(∑ e ∈ F,p e)-1/2| ≤ 1/2) ∧
      (∃ b : (Fin 4 × Fin 2) → ℝ, ∀ e : Block 4 2, |p e-∑ v ∈ e.val,b v| ≤ 1/3) ∧
      ∀ (a : (Fin 4 × Fin 2) → ℝ) (δ : ℝ),
        (∀ e : Block 4 2, |p e-∑ v ∈ e.val,a v| ≤ δ) → 1/3 ≤ δ := by sorry

theorem convex_box_concentration {E : Type*} [Fintype E] (F : (E → ℝ) → ℝ)
    (hF : ConvexOn ℝ Set.univ F) (c : ℝ) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ c) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ c) ∧ (∑ e, y e) = ∑ e, x e ∧
      F x ≤ F y ∧ ∀ i j, 0 < y i → y i < c → 0 < y j → y j < c → i=j := by sorry

theorem eight_capped_laplace_perfect_extremizer (d : Block 4 2 → ℝ) (c u : ℝ)
    (hc : 0 < c) (hu : 0 ≤ u) (hd : ∀ e, 0 ≤ d e ∧ d e ≤ c)
    (hD : ∑ e,d e ≤ 4*c) (F : Finset (Block 4 2)) (hF : IsUnorderedPartition F) :
    ∃ z : Block 4 2 → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ c) ∧ (∑ e,z e) = ∑ e,d e ∧
      (∀ e, e ∉ F → z e=0) ∧ (∀ i j, 0 < z i → z i<c → 0 < z j → z j<c → i=j) ∧
      (∑ σ : Equiv.Perm (Fin 4 × Fin 2), rowWeight σ*Real.exp (-u*∑ e ∈ rowSample σ,d e)) ≤
      ∑ σ : Equiv.Perm (Fin 4 × Fin 2), rowWeight σ*Real.exp (-u*∑ e ∈ rowSample σ,z e) := by sorry

theorem quartic_exp_iff_stationary (k a b c : ℝ) (hk : 0 < k) :
    (∀ t : ℝ, 0 ≤ t → 1+k*t+a*t^2+b*t^3+c*t^4 ≤ Real.exp (k*t)) ↔
    (∀ t : ℝ, 0 < t →
      (2*a-k^2)+(3*b-k*a)*t+(4*c-k*b)*t^2-k*c*t^3=0 →
        1+k*t+a*t^2+b*t^3+c*t^4 ≤ Real.exp (k*t)) := by sorry

theorem eight_precision_feasible (t : ℝ) (ht : 0 ≤ t) :
    let μ : ℝ := 3256263243110/10^12
    1+μ*t/7+(3*μ-6)*t^2/35+(3*μ-8)*t^3/105+(μ-3)*t^4/105 ≤ Real.exp (μ*t/7) := by sorry

theorem eight_precision_obstruction {μ : ℝ} (hm : μ ≤ 4) (hu : (3256263243111/10^12:ℝ) ≤ μ) :
    let t : ℝ := 1581109654/10^9
    Real.exp (μ*t/7) < 1+μ*t/7+(3*μ-6)*t^2/35+(3*μ-8)*t^3/105+(μ-3)*t^4/105 := by sorry

theorem eight_uniform_feasible_mass_threshold :
    ∃! θ : ℝ, 3 ≤ θ ∧ θ ≤ 4 ∧ ∀ μ : ℝ, 3 ≤ μ → μ ≤ 4 →
      ((∀ u : ℝ, 0 ≤ u →
          1+μ*u/7+(3*μ-6)*u^2/35+(3*μ-8)*u^3/105+(μ-3)*u^4/105 ≤ Real.exp (μ*u/7)) ↔
        μ ≤ θ) := by sorry

theorem eight_uniform_law_threshold :
    ∃! θ : ℝ, (3256263243110/10^12:ℝ) ≤ θ ∧ θ < 3256263243111/10^12 ∧
      ∀ μ : ℝ, 3 ≤ μ → μ ≤ 4 →
        ((∃ (w : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → ℝ)
      (M : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → Finset (Block 4 2)),
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω)=1 ∧ (∀ ω, pairCompatible blockDisjoint (M ω)) ∧
      (∀ e : Block 4 2, inclusionMass w M {e}=μ/28) ∧ (∑ ω, w ω*((M ω).card:ℝ))=μ ∧
      (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
        transform w M Finset.univ a ≤ Real.exp ((μ/28)*∑ e, a e))) ↔ μ ≤ θ) := by sorry

theorem eight_capped_mass_residual {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i*(31/10:ℝ)^((M i ∩ F).card)) ≤ Real.exp ((21/10)*∑ i, w i*((M i ∩ F).card : ℝ))) :
    (∑ i, w i*((M i).card : ℝ)) < 13841/4000 := by sorry

theorem eight_threshold_unique_contact {θ : ℝ}
    (threshold : ∀ m : ℝ, 3 ≤ m → m ≤ 4 →
      ((∀ t : ℝ, 0 ≤ t →
        1+m*t/7+(3*m-6)*t^2/35+(3*m-8)*t^3/105+(m-3)*t^4/105 ≤ Real.exp (m*t/7)) ↔ m ≤ θ)) :
    ∃ t : ℝ, (1581109654113/10^12:ℝ) ≤ t ∧ t ≤ 1581109654177/10^12 ∧
      (∀ u : ℝ, 0 < u →
        (1+θ*u/7+(3*θ-6)*u^2/35+(3*θ-8)*u^3/105+(θ-3)*u^4/105 = Real.exp (θ*u/7) ↔ u=t)) ∧
      θ/7 + 2*((3*θ-6)/35)*t + 3*((3*θ-8)/105)*t^2 + 4*((θ-3)/105)*t^3 =
        (θ/7)*Real.exp (θ*t/7) := by sorry

theorem perfect_weight_lower_laplace {m : ℕ} (w : Block m 2 → ℝ)
    (h₀ : ∀ e, 0 ≤ w e) (h₁ : ∀ e, w e ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    let μ := (∑ e, w e)/(2*(m:ℝ)-1)
    (∑ σ : Equiv.Perm (Fin m × Fin 2), rowWeight σ *
      Real.exp (-t * ∑ e ∈ rowSample σ, w e)) ≤ Real.exp (μ/2 * (Real.exp (-2*t)-1)) := by sorry

theorem perfect_weight_lower_chernoff {m : ℕ} (w : Block m 2 → ℝ)
    (h₀ : ∀ e, 0 ≤ w e) (h₁ : ∀ e, w e ≤ 1) (q : ℝ) (hq : 0 < q) (hq₁ : q ≤ 1) :
    let μ := (∑ e, w e)/(2*(m:ℝ)-1)
    (∑ σ : Equiv.Perm (Fin m × Fin 2),
      if (∑ e ∈ rowSample σ, w e) ≤ q*μ then rowWeight σ else 0) ≤
      Real.exp (-(μ/2)*(1-q+q*Real.log q)) := by sorry

theorem perfect_weight_lower_gaussian {m : ℕ} (w : Block m 2 → ℝ)
    (h₀ : ∀ e, 0 ≤ w e) (h₁ : ∀ e, w e ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    let μ := (∑ e, w e)/(2*(m:ℝ)-1)
    (∑ σ : Equiv.Perm (Fin m × Fin 2),
      if (∑ e ∈ rowSample σ, w e) ≤ (1-δ)*μ then rowWeight σ else 0) ≤
      Real.exp (-μ*δ^2/4) := by sorry

theorem perfect_weight_zero_score_bound {m : ℕ} (w : Block m 2 → ℝ)
    (h₀ : ∀ e, 0 ≤ w e) (h₁ : ∀ e, w e ≤ 1) :
    let μ := (∑ e, w e)/(2*(m:ℝ)-1)
    (∑ σ : Equiv.Perm (Fin m × Fin 2),
      if (∑ e ∈ rowSample σ, w e) ≤ 0 then rowWeight σ else 0) ≤ Real.exp (-μ/2) := by sorry

theorem eight_capped_mass_residual_tuned {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i*(31/10:ℝ)^((M i ∩ F).card)) ≤ Real.exp ((21/10)*∑ i, w i*((M i ∩ F).card : ℝ)))
    (htuned : ∀ F, IsUnorderedPartition F →
      (∑ i, w i*(37/12:ℝ)^((M i ∩ F).card)) ≤ Real.exp ((25/12)*∑ i, w i*((M i ∩ F).card : ℝ))) :
    (∑ i, w i*((M i).card : ℝ)) < 3460241/1000000 := by sorry

theorem eight_capped_off_perfect_mass {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset EdgeCode) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hm : ∀ i, IsEightMatching (M i))
    (hcap : ∀ e ∈ eightEdges, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (ht : ∀ f ∈ eightOutcomes, ∀ u : ℝ, u = 1 ∨ u = 3 →
      (∑ i, w i*(1+u)^((f ∩ M i).card)) ≤ Real.exp (u*∑ i, w i*((f ∩ M i).card:ℝ))) :
    (∑ i, w i*((M i \ ([(0,1),(2,3),(4,5),(6,7)] : PairCode).toFinset).card:ℝ)) ≤ 652500/191419 := by sorry

open Set Filter
open scoped Topology

theorem eight_common_test_mean {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2)) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    {c : ℝ} (hc : ∀ F, IsUnorderedPartition F →
      (∑ e ∈ F, inclusionMass w M {e}) = c) :
    c = (∑ i, w i * ((M i).card : ℝ))/7 := by sorry

theorem eight_common_mean_ray {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hc : ∃ c : ℝ, ∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = c)
    (hP : ∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
      Real.exp (∑ e, inclusionMass w M {e} * a e)) :
    ∀ u : ℝ, 0 ≤ u → eightLayerRay (∑ i, w i * ((M i).card : ℝ)) u ≤
      Real.exp ((∑ i, w i * ((M i).card : ℝ))*u/7) := by sorry

theorem eight_common_mean_optimum_contact :
    ∃ θ t : ℝ,
      ((3256263243110/10^12 : ℝ) ≤ θ ∧ θ < 3256263243111/10^12) ∧
      ((1581109654113/10^12 : ℝ) ≤ t ∧ t ≤ 1581109654177/10^12) ∧
      (∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)),
        (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, pairCompatible blockDisjoint (M i)) →
        (∃ c : ℝ, ∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = c) →
        (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
          Real.exp (∑ e, inclusionMass w M {e} * a e)) →
        (∑ i, w i * ((M i).card : ℝ)) ≤ θ) ∧
      (∃ (w : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → ℝ)
        (M : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → Finset (Block 4 2)),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, pairCompatible blockDisjoint (M i)) ∧
        (∀ e : Block 4 2, inclusionMass w M {e} = θ/28) ∧
        (∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = θ/7) ∧
        (∑ i, w i * ((M i).card : ℝ)) = θ ∧
        (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
          Real.exp (∑ e, inclusionMass w M {e} * a e))) ∧
      (∀ u : ℝ, 0 < u →
        (1+θ*u/7+(3*θ-6)*u^2/35+(3*θ-8)*u^3/105+(θ-3)*u^4/105 = Real.exp (θ*u/7) ↔ u=t)) ∧
      θ/7 + 2*((3*θ-6)/35)*t + 3*((3*θ-8)/105)*t^2 + 4*((θ-3)/105)*t^3 =
        (θ/7)*Real.exp (θ*t/7) := by sorry

theorem eight_outer_root_unique {m : ℝ}
    (hm : m ∈ Icc (3256263243110/10^12 : ℝ) (3256263243111/10^12)) :
    ∃! t : ℝ, t ∈ Icc (1581109654113/10^12 : ℝ) (1581109654177/10^12) ∧
      eightStationaryCubic m t = 0 := by sorry

theorem eight_outer_test_iff {m : ℝ}
    (hm : m ∈ Icc (3256263243110/10^12 : ℝ) (3256263243111/10^12)) :
    eightOuterTest m ↔ ∀ t : ℝ, 0 ≤ t → eightLayerRay m t ≤ Real.exp (m*t/7) := by sorry

theorem eight_common_mean_bisection :
    ∃ θ : ℝ,
      (∀ m : ℝ, 3 ≤ m → m ≤ 4 → 
        ((∀ u : ℝ, 0 ≤ u → eightLayerRay m u ≤ Real.exp (m*u/7)) ↔ m ≤ θ)) ∧
      (∀ n : ℕ, ((eightMassBracket n).1 : ℝ) ≤ θ ∧ θ ≤ (eightMassBracket n).2 ∧
        ((eightMassBracket n).2 : ℝ) - (eightMassBracket n).1 = (1/10^12 : ℝ)*(1/2)^n) ∧
      Tendsto (fun n => ((eightMassBracket n).1 : ℝ)) atTop (𝓝 θ) ∧
      Tendsto (fun n => ((eightMassBracket n).2 : ℝ)) atTop (𝓝 θ) := by sorry

theorem eight_positive_tangency_transcendental {m t : ℝ} (hm : 3 < m) (ht : 0 < t)
    (hv : 1+m*t/7+(3*m-6)*t^2/35+(3*m-8)*t^3/105+(m-3)*t^4/105 = Real.exp (m*t/7))
    (hs : m/7+2*((3*m-6)/35)*t+3*((3*m-8)/105)*t^2+4*((m-3)/105)*t^3 =
      (m/7)*Real.exp (m*t/7)) :
    Transcendental ℚ m ∧ Transcendental ℚ t := by sorry

theorem eight_threshold_contact_transcendental :
    ∃ θ t : ℝ, Transcendental ℚ θ ∧ Transcendental ℚ t ∧ 3 < θ ∧ θ ≤ 4 ∧ 0 < t ∧
      (∀ m : ℝ, 3 ≤ m → m ≤ 4 →
        ((∀ u : ℝ, 0 ≤ u →
          1+m*u/7+(3*m-6)*u^2/35+(3*m-8)*u^3/105+(m-3)*u^4/105 ≤ Real.exp (m*u/7))
          ↔ m ≤ θ)) ∧
      (∀ u : ℝ, 0 < u →
        (1+θ*u/7+(3*θ-6)*u^2/35+(3*θ-8)*u^3/105+(θ-3)*u^4/105 = Real.exp (θ*u/7) ↔ u=t)) := by sorry

theorem eight_rational_stationary_separation (m : ℚ) {t : ℝ}
    (hm : 3 < (m : ℝ)) (ht : 0 < t) (hq : eightStationaryCubic m t = 0) :
    eightLayerRay m t ≠ Real.exp (m*t/7) := by sorry

noncomputable def sixLayerRay (m t : ℝ) : ℝ :=
  1+(m/((5 : ℕ) : ℝ))*t+((((2 : ℕ) : ℝ)*m-((3 : ℕ) : ℝ))/((15 : ℕ) : ℝ))*t^(2 : ℕ)+((m-((2 : ℕ) : ℝ))/((15 : ℕ) : ℝ))*t^(3 : ℕ)

abbrev SixBlock := Block 3 2

def SixAdmitsMass (μ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (M : Ω → Finset SixBlock),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, pairCompatible blockDisjoint (M i)) ∧
    (∑ i, w i * ((M i).card : ℝ)) = μ ∧
    (∃ c : ℝ, ∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = c) ∧
    ∀ a : SixBlock → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
      Real.exp (∑ e, inclusionMass w M {e} * a e)

noncomputable def generalLayerRay (r : ℕ) (m t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r+1), t^j * ((r.choose j : ℝ) *
    (1-(j:ℝ)*((r:ℝ)-m)/r) / ∏ i ∈ Finset.range j, blockProfile 2 r i)

def GeneralAdmitsMass (r : ℕ) (μ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (M : Ω → Finset (Block r 2)),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, pairCompatible blockDisjoint (M i)) ∧
    (∑ i, w i * ((M i).card : ℝ)) = μ ∧
    (∃ c : ℝ, ∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = c) ∧
    ∀ a : (Block r 2) → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
      Real.exp (∑ e, inclusionMass w M {e} * a e)

theorem six_common_mean_mass_iff {μ : ℝ} (h2 : 2 ≤ μ) (h3 : μ ≤ 3) :
    SixAdmitsMass μ ↔ ∀ t : ℝ, 0 ≤ t → sixLayerRay μ t ≤ Real.exp (μ*t/5) := by sorry

theorem six_positive_tangency_transcendental {m t : ℝ} (hm : 2 < m) (ht : 0 < t)
    (hv : sixLayerRay m t = Real.exp ((m/5)*t))
    (hs : sixStationary m t=0) : Transcendental ℚ m ∧ Transcendental ℚ t := by sorry

theorem six_common_mean_optimum_contact :
    ∃ θ t : ℝ, 226450688275115987982639766077860/10^32 < θ ∧ θ < 226450688275115987982639766077861/10^32 ∧
      56707828983602291775653076853799/10^32 < t ∧ t < 56707828983602291775653076853862/10^32 ∧
      IsGreatest {m : ℝ | SixAdmitsMass m} θ ∧
      Transcendental ℚ θ ∧ Transcendental ℚ t ∧
      (∀ u : ℝ, 0 < u → (sixLayerRay θ u = Real.exp ((θ/5)*u) ↔ u=t)) ∧
      sixStationary θ t = 0 := by sorry

theorem layer_moment_difference {r j : ℕ} (hj : j < r) (d : ℝ) :
    (r:ℝ)*(2*r-1)*(2*r-1-2*j)*
      (layerMoment r d (j+1) - ((r:ℝ)-d)/(2*r-1)*layerMoment r d j) =
      layerBase r j*j*layerSign r d j := by sorry

theorem layer_cubic_excess {r : ℕ} (hr : 3 ≤ r) {d : ℝ} (hd : 0 ≤ d)
    (h : layerSign r d 1 = 0) :
    let p := ((r:ℝ)-d)/(2*r-1)
    layerMoment r d 2 = p^2 ∧ p^3 < layerMoment r d 3 := by sorry

theorem layer_quadratic_boundary_fails {r : ℕ} (hr : 3 ≤ r) {d : ℝ} (hd : 0 ≤ d)
    (h : layerSign r d 1 = 0) :
    ∃ t : ℝ, 0 < t ∧ Real.exp ((((r:ℝ)-d)/(2*r-1))*t) < layerProfile r d t := by sorry

theorem layer_mass_lt_quadratic_bound {r : ℕ} (hr : 3 ≤ r) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hpass : ∀ t : ℝ, 0 < t → layerProfile r d t ≤ Real.exp ((((r:ℝ)-d)/(2*r-1))*t)) :
    (r:ℝ)-d < r-(Real.sqrt (((r:ℝ)-1)*(2*r-1))-1)/(2*r-3) := by sorry

theorem four_layer_optimal_mass {m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    ((∀ t : ℝ, 0 ≤ t → 1 + m*t/3 + (m-1)*t^2/3 ≤ Real.exp (m*t/3)) ↔
      m ≤ 3 - Real.sqrt 3) ∧
    (m ≤ 3 - Real.sqrt 3 →
      ∀ t : ℝ, 0 < t → 1 + m*t/3 + (m-1)*t^2/3 < Real.exp (m*t/3)) := by sorry

theorem general_common_mean_ray {r : ℕ} (hr : 2 ≤ r) {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block r 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hc : ∃ c : ℝ, ∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = c)
    (hP : ∀ a : Block r 2 → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
      Real.exp (∑ e, inclusionMass w M {e} * a e)) :
    ∀ u : ℝ, 0 ≤ u → generalLayerRay r (∑ i, w i * ((M i).card : ℝ)) u ≤
      Real.exp ((∑ i, w i * ((M i).card : ℝ))*u/(2*(r:ℝ)-1)) := by sorry

theorem general_common_mean_mass_iff {r : ℕ} (hr : 2 ≤ r) {μ : ℝ} (h2 : (r:ℝ)-1 ≤ μ) (h3 : μ ≤ r) :
    GeneralAdmitsMass r μ ↔ ∀ t : ℝ, 0 ≤ t → generalLayerRay r μ t ≤ Real.exp (μ*t/(2*(r:ℝ)-1)) := by sorry

theorem generalLayerRay_eq_layerProfile (r : ℕ) (m t : ℝ) :
    generalLayerRay r m t = layerProfile r ((r:ℝ)-m) t := by sorry

end PoissonRoute

namespace PoissonRoute
open Asymptotics Filter
open scoped Asymptotics
noncomputable def quarterGain (r : ℕ) : ℝ := 1/(((32 : ℕ) : ℝ)*Real.sqrt (Real.sqrt r))
noncomputable def optimalCommonMass (r : ℕ) : ℝ := sSup {m : ℝ | GeneralAdmitsMass r m}

theorem six_threshold_contact_precision :
    ∃ θ t : ℝ, 226450688275115987982639766077860/10^32 < θ ∧ θ < 226450688275115987982639766077861/10^32 ∧
      56707828983602291775653076853799/10^32 < t ∧ t < 56707828983602291775653076853862/10^32 ∧
      Transcendental ℚ θ ∧ Transcendental ℚ t ∧
      (∀ m : ℝ, 2 ≤ m → m ≤ 3 →
        ((∀ u : ℝ, 0 ≤ u → sixLayerRay m u ≤ Real.exp ((m/5)*u)) ↔ m ≤ θ)) ∧
      (∀ u : ℝ, 0 < u → (sixLayerRay θ u = Real.exp ((θ/5)*u) ↔ u=t)) ∧
      sixStationary θ t=0  := by sorry

theorem general_common_mean_optimum {r : ℕ} (hr : 2 ≤ r) :
    ∃ θ ∈ Set.Ioo ((r:ℝ)-1) (r:ℝ), IsGreatest {m : ℝ | GeneralAdmitsMass r m} θ  := by sorry

theorem common_mean_gain_bounds {r : ℕ} (hr : 2 ≤ r) :
    max (1/(6*Real.sqrt r)) (quarterGain r) ≤ optimalCommonMass r-((r:ℝ)-1) ∧
    (5 ≤ r → optimalCommonMass r-((r:ℝ)-1) ≤
        (4/3)*Real.sqrt ((4*Real.sqrt r+1)/((r:ℝ)+1)))  := by sorry

theorem common_mean_gain_order :
    (fun r : ℕ => optimalCommonMass r-((r:ℝ)-1)) =Θ[atTop]
      (fun r : ℕ => 1/Real.sqrt (Real.sqrt (r:ℝ)))  := by sorry
end PoissonRoute
