/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.NoteBisection
public import Poisson.ContactTranscendence
import all Poisson.FinalConstruction
@[expose] public section
namespace PoissonRoute

/-- A rational trial mass cannot produce equality at a positive root of the
stationary cubic. Thus disjoint rational enclosures can certify its sign. -/
theorem eight_rational_stationary_separation (m : ℚ) {t : ℝ}
    (hm : 3 < (m : ℝ)) (ht : 0 < t) (hq : eightStationaryCubic m t = 0) :
    eightLayerRay m t ≠ Real.exp (m*t/7) := by
  intro eq
  apply (eight_positive_tangency_transcendental hm ht eq ?_).1 (isAlgebraic_ratCast ℚ m)
  rw [← eq]
  unfold eightStationaryCubic at hq
  unfold eightLayerRay
  linear_combination t*hq
end PoissonRoute
