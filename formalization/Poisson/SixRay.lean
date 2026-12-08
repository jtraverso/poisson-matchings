module
public import Poisson.Stationary

@[expose] public section
namespace PoissonRoute

/-- The two/three-edge interpolation on a perfect test in the six-vertex graph. -/
noncomputable def sixLayerRay (m t : ℝ) : ℝ :=
  1+(m/((5 : ℕ) : ℝ))*t+((((2 : ℕ) : ℝ)*m-((3 : ℕ) : ℝ))/((15 : ℕ) : ℝ))*t^(2 : ℕ)+((m-((2 : ℕ) : ℝ))/((15 : ℕ) : ℝ))*t^(3 : ℕ)

end PoissonRoute
