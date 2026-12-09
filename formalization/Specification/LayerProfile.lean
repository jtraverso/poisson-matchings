/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

def layerSign (r d j : ℝ) : ℝ :=
  r - (2*r-1)*d^2 - d + j*d*(2*d-1)

noncomputable def layerBase (r : ℕ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, ((r:ℝ)-i)/(2*r-1-2*i)

noncomputable def layerMoment (r : ℕ) (d : ℝ) (j : ℕ) : ℝ :=
  layerBase r j * (1 - j*d/r)

noncomputable def layerProfile (r : ℕ) (d t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r+1), layerMoment r d j * t^j / j.factorial

end PoissonRoute
