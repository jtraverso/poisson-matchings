/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.QuarterLower
public import Poisson.AsymptoticUpper

@[expose] public section
open Asymptotics Filter
open scoped Asymptotics
namespace PoissonRoute

/-- The optimal expected size among matching laws with common test means. -/
noncomputable def optimalCommonMass (r : ℕ) : ℝ := sSup {m : ℝ | GeneralAdmitsMass r m}

/-- The supremum defining the optimal common-mean mass is attained at every rank r≥2. -/
theorem optimalCommonMass_isGreatest {r : ℕ} (hr : 2 ≤ r) :
    IsGreatest {m : ℝ | GeneralAdmitsMass r m} (optimalCommonMass r) := by
  obtain ⟨θ,_,hθ⟩ := general_common_mean_optimum hr
  simpa [optimalCommonMass,hθ.csSup_eq] using hθ

/-- Both explicit finite-rank estimates for the common-mean optimum.
The lower estimates apply at every rank at least two. -/
theorem common_mean_gain_bounds {r : ℕ} (hr : 2 ≤ r) :
    max (1/(6*Real.sqrt r)) (quarterGain r) ≤ optimalCommonMass r-((r:ℝ)-1) ∧
    (5 ≤ r → optimalCommonMass r-((r:ℝ)-1) ≤
        (4/3)*Real.sqrt ((4*Real.sqrt r+1)/((r:ℝ)+1))) := by
  have hg := optimalCommonMass_isGreatest hr
  exact ⟨common_mean_gain_lower hr hg,fun h => general_common_mean_excess_upper h hg.1⟩

private theorem quarter_rate_sandwich {r : ℕ} (hr : 5 ≤ r) :
    let q := 1 / Real.sqrt (Real.sqrt (r:ℝ))
    q/32 ≤ optimalCommonMass r-((r:ℝ)-1) ∧
      optimalCommonMass r-((r:ℝ)-1) ≤ 3*q := by
  have hg := optimalCommonMass_isGreatest (r:=r) (by omega)
  have lower := common_mean_gain_lower (by omega : 2 ≤ r) hg
  have lo := (le_max_right _ _).trans lower
  have hi := general_common_mean_fourth_root_upper hr hg.1
  constructor
  · convert lo using 1
    unfold quarterGain
    ring
  · convert hi using 1
    ring

/-- The excess retained mass has order r^(-1/4) as r tends to infinity. -/
theorem common_mean_gain_order :
    (fun r : ℕ => optimalCommonMass r-((r:ℝ)-1)) =Θ[atTop]
      (fun r : ℕ => 1/Real.sqrt (Real.sqrt (r:ℝ))) := by
  constructor
  · apply IsBigO.of_bound 3
    filter_upwards [eventually_ge_atTop (5:ℕ)] with r hr
    obtain ⟨lo,hi⟩ := quarter_rate_sandwich hr
    have h0 : 0 ≤ 1/Real.sqrt (Real.sqrt (r:ℝ)) := by positivity
    have hnon := (div_nonneg h0 (by norm_num : (0:ℝ) ≤ 32)).trans lo
    simpa only [Real.norm_eq_abs,abs_of_nonneg hnon,abs_of_nonneg h0] using hi
  · apply IsBigO.of_bound 32
    filter_upwards [eventually_ge_atTop (5:ℕ)] with r hr
    obtain ⟨lo,_⟩ := quarter_rate_sandwich hr
    have h0 : 0 ≤ 1/Real.sqrt (Real.sqrt (r:ℝ)) := by positivity
    have hnon := (div_nonneg h0 (by norm_num : (0:ℝ) ≤ 32)).trans lo
    simp only [Real.norm_eq_abs,abs_of_nonneg hnon,abs_of_nonneg h0]
    linarith only [lo]

end PoissonRoute
