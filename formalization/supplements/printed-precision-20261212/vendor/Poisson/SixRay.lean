module
public import Poisson.Stationary

@[expose] public section
namespace PoissonRoute

/-- The two/three-edge interpolation on a perfect test in the six-vertex graph. -/
noncomputable def sixLayerRay (m t : ℝ) : ℝ :=
  1+(m/5)*t+((2*m-3)/15)*t^2+((m-2)/15)*t^3

end PoissonRoute
