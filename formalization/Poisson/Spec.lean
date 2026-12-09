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

noncomputable def sixLayerRay (m t : ℝ) : ℝ :=
  1+(m/5)*t+((2*m-3)/15)*t^2+((m-2)/15)*t^3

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

end Law

open Set Filter
open scoped Topology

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

noncomputable def quarterGain (r : ℕ) : ℝ := 1/(32*Real.sqrt (Real.sqrt r))

noncomputable def optimalCommonMass (r : ℕ) : ℝ := sSup {m : ℝ | GeneralAdmitsMass r m}

open Asymptotics
open scoped Asymptotics

end PoissonRoute
