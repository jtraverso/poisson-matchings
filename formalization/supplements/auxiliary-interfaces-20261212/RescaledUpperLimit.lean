module
public import Mathlib

@[expose] public section

open Filter

namespace PoissonRoute

theorem rescaled_upper_identity (x : ℝ) (hx : 0 < x) :
    Real.sqrt (Real.sqrt x) * ((4 / 3 : ℝ) *
      Real.sqrt ((4 * Real.sqrt x + 1) / (x + 1))) =
    (4 / 3 : ℝ) * Real.sqrt ((4 + (Real.sqrt x)⁻¹) / (1 + x⁻¹)) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsquare : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have hfrac : Real.sqrt x * ((4 * Real.sqrt x + 1) / (x + 1)) =
      (4 + (Real.sqrt x)⁻¹) / (1 + x⁻¹) := by
    field_simp [hx.ne', hs.ne']
    nlinarith [hsquare]
  calc
    _ = (4 / 3 : ℝ) * (Real.sqrt (Real.sqrt x) *
        Real.sqrt ((4 * Real.sqrt x + 1) / (x + 1))) := by ring
    _ = _ := by rw [← Real.sqrt_mul (Real.sqrt_nonneg x), hfrac]

/-- The explicit upper bound in Corollary 3.3, multiplied by the fourth
root of the rank, tends to eight thirds. This makes no claim about a limit
of the optimal excess itself. -/
theorem rescaled_common_mean_upper_tendsto :
    Tendsto (fun r : ℕ => Real.sqrt (Real.sqrt (r : ℝ)) *
      ((4 / 3 : ℝ) * Real.sqrt ((4 * Real.sqrt r + 1) / ((r : ℝ) + 1))))
      atTop (nhds (8 / 3 : ℝ)) := by
  have hn : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun r : ℕ => (r : ℝ)⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hn
  have hs : Tendsto (fun r : ℕ => (Real.sqrt (r : ℝ))⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)
  have hratio : Tendsto
      (fun r : ℕ => (4 + (Real.sqrt (r : ℝ))⁻¹) / (1 + (r : ℝ)⁻¹))
      atTop (nhds (4 : ℝ)) := by
    convert (tendsto_const_nhds.add hs).div (tendsto_const_nhds.add hi)
      (by norm_num : (1 : ℝ) + 0 ≠ 0) using 1
    norm_num
  have hlim : Tendsto
      (fun r : ℕ => (4 / 3 : ℝ) *
        Real.sqrt ((4 + (Real.sqrt (r : ℝ))⁻¹) / (1 + (r : ℝ)⁻¹)))
      atTop (nhds (8 / 3 : ℝ)) := by
    convert hratio.sqrt.const_mul (4 / 3 : ℝ) using 1
    norm_num
  apply Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  exact (rescaled_upper_identity r (by exact_mod_cast (show 0 < r by omega))).symm

end PoissonRoute

#print axioms PoissonRoute.rescaled_common_mean_upper_tendsto
