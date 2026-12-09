/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Specification.Ray

@[expose] public section
open Set Filter
open scoped Topology
namespace PoissonRoute

noncomputable def eightStationaryCubic (m t : ℝ) : ℝ :=
  let k := m/7
  let a := (3*m-6)/35
  let b := (3*m-8)/105
  let c := (m-3)/105
  (2*a-k^2)+(3*b-k*a)*t+(4*c-k*b)*t^2+(-k*c)*t^3

def eightOuterTest (m : ℝ) : Prop :=
  ∀ t ∈ Icc (1581109654113/10^12 : ℝ) (1581109654177/10^12),
    eightStationaryCubic m t = 0 → eightLayerRay m t ≤ Real.exp (m*t/7)

noncomputable def eightMassBracket : ℕ → ℚ × ℚ
  | 0 => (3256263243110/10^12, 3256263243111/10^12)
  | n+1 => by
    classical
    let p := eightMassBracket n
    let q := (p.1+p.2)/2
    exact if eightOuterTest q then (q,p.2) else (p.1,q)

end PoissonRoute
