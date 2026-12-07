module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace PoissonRoute

noncomputable def eightLayerRay (μ u : ℝ) : ℝ :=
  1 + μ*u/7 + (3*μ-6)*u^2/35 + (3*μ-8)*u^3/105 + (μ-3)*u^4/105

end PoissonRoute
