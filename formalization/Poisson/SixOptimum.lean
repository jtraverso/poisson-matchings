/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.SixCriterion
public import Poisson.SixContact

@[expose] public section
namespace PoissonRoute

/-- The global maximum over all finite six-vertex matching laws with common
perfect-test means and Poisson comparison at their own edge marginals.
The cubic meets its exponential at a unique positive stationary point. -/
theorem six_common_mean_optimum_contact :
    ∃ θ t : ℝ, 226450688275115987982639766077860/10^32 < θ ∧ θ < 226450688275115987982639766077861/10^32 ∧
      56707828983602291775653076853799/10^32 < t ∧ t < 56707828983602291775653076853862/10^32 ∧
      IsGreatest {m : ℝ | SixAdmitsMass m} θ ∧
      Transcendental ℚ θ ∧ Transcendental ℚ t ∧
      (∀ u : ℝ, 0 < u → (sixLayerRay θ u = Real.exp ((θ/5)*u) ↔ u=t)) ∧
      sixStationary θ t = 0 := by
  obtain ⟨θ,t,hlo,hhi,htlo,hthi,ma,ta,cls,unique,hs⟩ := six_threshold_contact_precision
  have h2 : 2 ≤ θ := by linarith
  have h3 : θ ≤ 3 := by linarith
  have eqn (m u : ℝ) : m*u/5 = (m/5)*u := by ring
  have bridge (m : ℝ) (hm : 2 ≤ m) (hh : m ≤ 3) : SixAdmitsMass m ↔ m ≤ θ := by
    rw [six_common_mean_mass_iff hm hh]
    simpa only [eqn] using cls m hm hh
  refine ⟨θ,t,hlo,hhi,htlo,hthi,⟨(bridge θ h2 h3).2 le_rfl, ?_⟩,ma,ta,unique,hs⟩
  intro m hm
  by_cases hl : 2 ≤ m
  · exact (bridge m hl (six_mass_le_three hm)).1 hm
  · exact (le_of_not_ge hl).trans h2

end PoissonRoute
