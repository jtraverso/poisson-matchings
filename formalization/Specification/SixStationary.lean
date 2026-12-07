module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

noncomputable def sixStationary (m t : ℝ) : ℝ :=
  let k := m/5
  let a := (2*m-3)/15
  let b := (m-2)/15
  (2*a-k^2)+(3*b-k*a)*t-k*b*t^2

end PoissonRoute
