/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace PoissonRoute

noncomputable def eightLayerRay (μ u : ℝ) : ℝ :=
  1 + μ*u/7 + (3*μ-6)*u^2/35 + (3*μ-8)*u^3/105 + (μ-3)*u^4/105

end PoissonRoute
