/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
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
public import Mathlib.Analysis.Asymptotics.Theta

@[expose] public section
open scoped BigOperators

namespace PoissonRoute

noncomputable def eightLayerRay (μ u : ℝ) : ℝ :=
  1 + μ*u/7 + (3*μ-6)*u^2/35 + (3*μ-8)*u^3/105 + (μ-3)*u^4/105

noncomputable def eightStationaryCubic (m t : ℝ) : ℝ :=
  let k := m/7
  let a := (3*m-6)/35
  let b := (3*m-8)/105
  let c := (m-3)/105
  (2*a-k^2)+(3*b-k*a)*t+(4*c-k*b)*t^2+(-k*c)*t^3

def eightOuterTest (m : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (1581109654113/10^12 : ℝ) (1581109654177/10^12),
    eightStationaryCubic m t = 0 → eightLayerRay m t ≤ Real.exp (m*t/7)

noncomputable def eightMassBracket : ℕ → ℚ × ℚ
  | 0 => (3256263243110/10^12, 3256263243111/10^12)
  | n+1 => by
    classical
    let p := eightMassBracket n
    let q := (p.1+p.2)/2
    exact if eightOuterTest q then (q,p.2) else (p.1,q)

def layerSign (r d j : ℝ) : ℝ :=
  r - (2*r-1)*d^2 - d + j*d*(2*d-1)

noncomputable def layerBase (r : ℕ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, ((r:ℝ)-i)/(2*r-1-2*i)

noncomputable def layerMoment (r : ℕ) (d : ℝ) (j : ℕ) : ℝ :=
  layerBase r j * (1 - j*d/r)

noncomputable def layerProfile (r : ℕ) (d t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r+1), layerMoment r d j * t^j / j.factorial

noncomputable def sixStationary (m t : ℝ) : ℝ :=
  let k := m/5
  let a := (2*m-3)/15
  let b := (m-2)/15
  (2*a-k^2)+(3*b-k*a)*t-k*b*t^2

end PoissonRoute

namespace PoissonMatching

noncomputable def transform {E Ω : Type*} [DecidableEq E] [Fintype Ω] (w : Ω → ℝ) (M : Ω → Finset E)
    (H : Finset E) (a : E → ℝ) : ℝ :=
  ∑ u, w u * ∏ e ∈ H, (1 + if e ∈ M u then a e else 0)

def pairCompatible {E : Type*} (R : E → E → Prop) (T : Finset E) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → R i j

noncomputable def inclusionMass {E Ω : Type*} [DecidableEq E] [Fintype Ω] (w : Ω → ℝ) (M : Ω → Finset E) (T : Finset E) : ℝ :=
  ∑ u, if T ⊆ M u then w u else 0

section FiniteLaw

variable {E Ω : Type*} [DecidableEq E] [Fintype Ω]

noncomputable def compatibleWeight (H : Finset E) (D : Finset E → Prop)
    [DecidablePred D] (a : E → ℝ) (r : ℕ) : ℝ :=
  ∑ T ∈ H.powersetCard r, if D T then ∏ e ∈ T, a e else 0

end FiniteLaw

section GraphEnvelope

variable {E : Type*} [DecidableEq E]

theorem weighted_clique_bound (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    (H : Finset E) (s r : ℕ) (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ s)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) :
    compatibleWeight H (pairCompatible R) a r ≤
      (s.choose r : ℝ) * ((∑ e ∈ H, a e)/(s:ℝ))^r := by sorry

end GraphEnvelope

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

noncomputable def oddObserved {m : ℕ} (H : Finset (Block m 2))
    (σ : Equiv.Perm (Fin m × Fin 2)) : Finset (Block m 2) :=
  H ∩ rowSample σ

noncomputable def retentionWeight {E : Type*} [DecidableEq E] (q : E → ℝ) (S T : Finset E) : ℝ :=
  (∏ e ∈ T, q e) * ∏ e ∈ S \ T, (1 - q e)

def IsUnorderedPartition {m q : ℕ} (F : Finset (Block m q)) : Prop :=
  pairCompatible blockDisjoint F ∧ F.biUnion Subtype.val = Finset.univ

noncomputable def partitionPointMass {m q : ℕ} (F : Finset (Block m q)) : ℝ :=
  ∑ σ : Equiv.Perm (Fin m × Fin q), if rowSample σ = F then rowWeight σ else 0

noncomputable def compatibleSubfamilies {E : Type*} [DecidableEq E]
    (R : E → E → Prop) (H : Finset E) : Finset (Finset E) := by
  classical
  exact H.powerset.filter (pairCompatible R)

noncomputable def disjointRank {E : Type*} [DecidableEq E]
    (R : E → E → Prop) (H : Finset E) : ℕ :=
  (compatibleSubfamilies R H).sup Finset.card

noncomputable def profilePolynomial (B : ℕ → ℝ) (s : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (s+1),
    (s.choose r : ℝ) * u^r / ∏ i ∈ Finset.range r, B i

abbrev EightVertex := Fin 4 × Fin 2
abbrev EightRetainedSample := Equiv.Perm EightVertex × Option EightVertex

noncomputable def eightRetainedEdges (ω : EightRetainedSample) : Finset (Block 4 2) := by
  classical
  exact ω.2.elim (rowSample ω.1) (fun v => (rowSample ω.1).filter (fun e => v ∉ e.val))

noncomputable def eightLayerWeight (μ : ℝ) (ω : EightRetainedSample) : ℝ :=
  rowWeight ω.1 * ω.2.elim (μ-3) (fun _ => (4-μ)/8)

section Law

variable {E Ω : Type*} [DecidableEq E] [Fintype Ω]

theorem attain_profile (w : Ω → ℝ) (M : Ω → Finset E)
    {H K : Finset E} (hKH : K ⊆ H) (B : ℕ → ℝ)
    (hinc : ∀ T ⊆ K, inclusionMass w M T = 1 / ∏ i ∈ Finset.range T.card, B i)
    (t : ℝ) :
    transform w M H (fun e => if e ∈ K then t else 0) = profilePolynomial B K.card t := by sorry

end Law

theorem uniform_test_binomial_moment_partial {m q : ℕ} (hq : 0 < q)
    (F : Finset (Block m q)) (hF : pairCompatible blockDisjoint F) (r : ℕ) :
    (∑ σ, rowWeight σ * (((F ∩ rowSample σ).card.choose r : ℕ) : ℝ)) =
      (F.card.choose r : ℝ) / ∏ i ∈ Finset.range r, blockProfile q m i := by sorry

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

theorem weighted_positive_test {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E) (H : Finset E) (p : ℝ) (hp₀ : 0 ≤ p)
    (hp : PoissonOn w M H p) (v : E → ℝ) (hv₀ : ∀ e, 0 ≤ v e)
    (hv₁ : ∀ e, v e ≤ 1) (l : ℝ) (hl : 0 ≤ l) :
    (∑ ω, w ω * Real.exp (∑ e ∈ H, if e ∈ M ω then l*v e else 0)) ≤
      Real.exp ((p * ∑ e ∈ H, v e) * (Real.exp l - 1)) := by sorry

theorem eight_uniform_mass_criterion (μ : ℝ) (h3 : 3 ≤ μ) (h4 : μ ≤ 4) :
    (∃ (w : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → ℝ)
      (M : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → Finset (Block 4 2)),
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω)=1 ∧ (∀ ω, pairCompatible blockDisjoint (M ω)) ∧
      (∀ e : Block 4 2, inclusionMass w M {e}=μ/28) ∧ (∑ ω, w ω*((M ω).card:ℝ))=μ ∧
      (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
        transform w M Finset.univ a ≤ Real.exp ((μ/28)*∑ e, a e))) ↔
    ∀ u : ℝ, 0 ≤ u → 1+μ*u/7+(3*μ-6)*u^2/35+(3*μ-8)*u^3/105+(μ-3)*u^4/105 ≤ Real.exp (μ*u/7) := by sorry

theorem perfect_weight_constant_iff_vertex_potentials {m : ℕ} (hm : 2 ≤ m)
    (p : Block m 2 → ℝ) :
    (∃ c : ℝ, ∀ F : Finset (Block m 2), IsUnorderedPartition F → (∑ e ∈ F, p e) = c) ↔
    ∃ b : (Fin m × Fin 2) → ℝ, ∀ e : Block m 2, p e = ∑ v ∈ e.val, b v := by sorry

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

theorem eight_layer_poisson_iff {μ : ℝ} (h3 : 3 ≤ μ) (h4 : μ ≤ 4) :
    (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
      transform (eightLayerWeight μ) eightRetainedEdges Finset.univ a ≤
        Real.exp ((μ/28)*∑ e, a e)) ↔
    ∀ t : ℝ, 0 ≤ t → eightLayerRay μ t ≤ Real.exp (μ*t/7) := by sorry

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

theorem eight_common_mean_bisection :
    ∃ θ : ℝ,
      (∀ m : ℝ, 3 ≤ m → m ≤ 4 → 
        ((∀ u : ℝ, 0 ≤ u → eightLayerRay m u ≤ Real.exp (m*u/7)) ↔ m ≤ θ)) ∧
      (∀ n : ℕ, ((eightMassBracket n).1 : ℝ) ≤ θ ∧ θ ≤ (eightMassBracket n).2 ∧
        ((eightMassBracket n).2 : ℝ) - (eightMassBracket n).1 = (1/10^12 : ℝ)*(1/2)^n) ∧
      Tendsto (fun n => ((eightMassBracket n).1 : ℝ)) atTop (𝓝 θ) ∧
      Tendsto (fun n => ((eightMassBracket n).2 : ℝ)) atTop (𝓝 θ) := by sorry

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
  1+(m/5)*t+((2*m-3)/15)*t^2+((m-2)/15)*t^3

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

theorem six_common_mean_optimum_contact :
    ∃ θ t : ℝ, 226450688275115987982639766077860/10^32 < θ ∧ θ < 226450688275115987982639766077861/10^32 ∧
      56707828983602291775653076853799/10^32 < t ∧ t < 56707828983602291775653076853862/10^32 ∧
      IsGreatest {m : ℝ | SixAdmitsMass m} θ ∧
      Transcendental ℚ θ ∧ Transcendental ℚ t ∧
      (∀ u : ℝ, 0 < u → (sixLayerRay θ u = Real.exp ((θ/5)*u) ↔ u=t)) ∧
      sixStationary θ t = 0 := by sorry

theorem six_threshold_contact_precision :
    ∃ θ t : ℝ, 226450688275115987982639766077860/10^32 < θ ∧ θ < 226450688275115987982639766077861/10^32 ∧
      56707828983602291775653076853799/10^32 < t ∧ t < 56707828983602291775653076853862/10^32 ∧
      Transcendental ℚ θ ∧ Transcendental ℚ t ∧
      (∀ m : ℝ, 2 ≤ m → m ≤ 3 →
        ((∀ u : ℝ, 0 ≤ u → sixLayerRay m u ≤ Real.exp ((m/5)*u)) ↔ m ≤ θ)) ∧
      (∀ u : ℝ, 0 < u → (sixLayerRay θ u = Real.exp ((θ/5)*u) ↔ u=t)) ∧
      sixStationary θ t=0 := by sorry

theorem layer_mass_lt_quadratic_bound {r : ℕ} (hr : 3 ≤ r) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hpass : ∀ t : ℝ, 0 < t → layerProfile r d t ≤ Real.exp ((((r:ℝ)-d)/(2*r-1))*t)) :
    (r:ℝ)-d < r-(Real.sqrt (((r:ℝ)-1)*(2*r-1))-1)/(2*r-3) := by sorry

theorem four_layer_optimal_mass {m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    ((∀ t : ℝ, 0 ≤ t → 1 + m*t/3 + (m-1)*t^2/3 ≤ Real.exp (m*t/3)) ↔
      m ≤ 3 - Real.sqrt 3) ∧
    (m ≤ 3 - Real.sqrt 3 →
      ∀ t : ℝ, 0 < t → 1 + m*t/3 + (m-1)*t^2/3 < Real.exp (m*t/3)) := by sorry

theorem general_common_mean_mass_iff {r : ℕ} (hr : 2 ≤ r) {μ : ℝ} (h2 : (r:ℝ)-1 ≤ μ) (h3 : μ ≤ r) :
    GeneralAdmitsMass r μ ↔ ∀ t : ℝ, 0 ≤ t → generalLayerRay r μ t ≤ Real.exp (μ*t/(2*(r:ℝ)-1)) := by sorry

theorem general_common_mean_optimum {r : ℕ} (hr : 2 ≤ r) :
    ∃ θ ∈ Set.Ioo ((r:ℝ)-1) (r:ℝ), IsGreatest {m : ℝ | GeneralAdmitsMass r m} θ := by sorry

noncomputable def quarterGain (r : ℕ) : ℝ := 1/(32*Real.sqrt (Real.sqrt r))

noncomputable def optimalCommonMass (r : ℕ) : ℝ := sSup {m : ℝ | GeneralAdmitsMass r m}

theorem common_mean_gain_bounds {r : ℕ} (hr : 2 ≤ r) :
    max (1/(6*Real.sqrt r)) (quarterGain r) ≤ optimalCommonMass r-((r:ℝ)-1) ∧
    (5 ≤ r → optimalCommonMass r-((r:ℝ)-1) ≤
        (4/3)*Real.sqrt ((4*Real.sqrt r+1)/((r:ℝ)+1))) := by sorry

open Asymptotics
open scoped Asymptotics

theorem common_mean_gain_order :
    (fun r : ℕ => optimalCommonMass r-((r:ℝ)-1)) =Θ[atTop]
      (fun r : ℕ => 1/Real.sqrt (Real.sqrt (r:ℝ))) := by sorry

end PoissonRoute
