/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.AsymptoticProfile
public import Poisson.ProfileCrossing
import all Poisson.AsymptoticProfile

@[expose] public section
namespace PoissonRoute

/-- The endpoint controls the first feasible interval in every rank. -/
theorem normalizedLayerCoeff_endpoint_bound {r j : ℕ} (hr : 2 ≤ r) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/(6*Real.sqrt r)) (hj : j ≤ r) :
    normalizedLayerCoeff r (1-x) j ≤ 1 := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : 0 < (r:ℝ) := by linarith
  have hroot : 1 ≤ Real.sqrt (r:ℝ) := by
    rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hxs : x*(6*Real.sqrt r) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 6*Real.sqrt (r:ℝ))).mp hx'
  have hxsmall : x ≤ 1/6 := by
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hroot)]
  have he : geomRate r x ^ r < 3 := by
    apply (geom_power_le (r:=r) (j:=r) hr hx).trans_lt
    have hb : (r:ℝ)/(2*(r-1)) ≤ 1 :=
      (div_le_iff₀ (by linarith : 0 < 2*((r:ℝ)-1))).mpr (by linarith)
    apply (Real.exp_le_exp.mpr hb).trans_lt
    apply (Real.exp_bound' (x:=1) (n:=7) (by norm_num) (by norm_num) (by decide)).trans_lt
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hw : wallis r r ≤ 2*Real.sqrt (r:ℝ) := by
    simpa using (wallis_le (r:=r) (j:=r) (by omega) le_rfl)
  have hlast : normalizedLayerCoeff r (1-x) r < 1 := by
    rw [factor_coeff hr hx]
    simp only [sub_self, zero_div, zero_add, mul_div_cancel_right₀ _ hrpos.ne']
    by_cases hz : x = 0
    · simp [hz]
    · have hxpos := lt_of_le_of_ne hx (Ne.symm hz)
      have hb := mul_lt_mul_of_pos_right he (mul_pos hxpos (wallis_pos (r:=r) (j:=r) le_rfl))
      have hc := mul_le_mul_of_nonneg_left hw hx
      nlinarith only [hb,hc,hxs]
  obtain ⟨k,head,tail⟩ := layer_coeff_crossing hr (d:=1-x) (by linarith) (by linarith)
  have hk : r < k := by
    by_contra! h
    exact (not_le_of_gt hlast) (tail r (by omega) h)
  exact head j (by omega) (by omega)

end PoissonRoute
