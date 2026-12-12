module
import all Mathlib.Basic.Real.Basic
public import Mathlib
public import Poisson.SixContact

@[expose] public section

namespace UnifiedPSD.PoissonSixWideSigns
open Set PoissonRoute

/-- The manuscript polynomial Q, with its original normalization restored. -/
noncomputable def sixPrintedStationary (m t : ℝ) : ℝ :=
  -3*m^2+20*m-30+(-2*m^2+18*m-30)*t-m*(m-2)*t^2

theorem sixPrintedStationary_eq_original (m t : ℝ) :
    sixPrintedStationary m t = 75*sixStationary m t := by
  unfold sixPrintedStationary sixStationary
  ring

theorem six_printed_at_zero_negative {m : ℝ}
    (hm : m ∈ Icc (2264/1000:ℝ) (2265/1000)) :
    sixPrintedStationary m 0 < 0 := by
  have hc : 0 ≤ 20-3*(m+(2265/1000:ℝ)) := by linarith only [hm.2]
  have hp := mul_nonneg (sub_nonneg.mpr hm.2) hc
  norm_num [sixPrintedStationary]
  nlinarith only [hp]

theorem six_printed_at_half_positive {m : ℝ}
    (hm : m ∈ Icc (2264/1000:ℝ) (2265/1000)) :
    0 < sixPrintedStationary m (1/2) := by
  have hc : 0 ≤ (59/2:ℝ)-(17/4)*(m+(2264/1000:ℝ)) := by
    linarith only [hm.2]
  have hp := mul_nonneg (sub_nonneg.mpr hm.1) hc
  norm_num [sixPrintedStationary]
  nlinarith only [hp]

theorem six_printed_at_three_fifths_negative {m : ℝ}
    (hm : m ∈ Icc (2264/1000:ℝ) (2265/1000)) :
    sixPrintedStationary m (3/5) < 0 := by
  have hc : 0 ≤ (788/25:ℝ)-(114/25)*(m+(2265/1000:ℝ)) := by
    linarith only [hm.2]
  have hp := mul_nonneg (sub_nonneg.mpr hm.2) hc
  norm_num [sixPrintedStationary]
  nlinarith only [hp]

theorem six_printed_wide_interval_signs {m : ℝ}
    (hm : m ∈ Icc (2264/1000:ℝ) (2265/1000)) :
    sixPrintedStationary m 0 < 0 ∧
      0 < sixPrintedStationary m (1/2) ∧
      sixPrintedStationary m (3/5) < 0 :=
  ⟨six_printed_at_zero_negative hm,six_printed_at_half_positive hm,
    six_printed_at_three_fifths_negative hm⟩

theorem six_original_wide_interval_signs {m : ℝ}
    (hm : m ∈ Icc (2264/1000:ℝ) (2265/1000)) :
    sixStationary m 0 < 0 ∧ 0 < sixStationary m (1/2) ∧
      sixStationary m (3/5) < 0 := by
  have h := six_printed_wide_interval_signs hm
  simp only [sixPrintedStationary_eq_original] at h
  constructor
  · linarith only [h.1]
  constructor
  · linarith only [h.2.1]
  · linarith only [h.2.2]

theorem six_printed_mass_hasDerivAt (m t : ℝ) :
    HasDerivAt (fun u : ℝ => sixPrintedStationary u t)
      ((20-6*m)+(18-4*m)*t+(2-2*m)*t^2) m := by
  have he : (fun u : ℝ => sixPrintedStationary u t) =
      (fun u : ℝ => -(3+2*t+t^2)*u^2+(20+18*t+2*t^2)*u-(30+30*t)) := by
    funext u
    unfold sixPrintedStationary
    ring
  rw [he]
  convert ((((hasDerivAt_id m).pow 2).const_mul (-(3+2*t+t^2))).add
    ((hasDerivAt_id m).const_mul (20+18*t+2*t^2))).sub_const (30+30*t) using 1
  · funext u
    dsimp
  · dsimp
    ring

theorem six_printed_mass_derivative_formula (m t : ℝ) :
    deriv (fun u : ℝ => sixPrintedStationary u t) m =
      (20-6*m)+(18-4*m)*t+(2-2*m)*t^2 :=
  (six_printed_mass_hasDerivAt m t).deriv

/-- A strict uniform lower bound on the entire printed rectangle. -/
theorem six_printed_mass_derivative_bound {m t : ℝ}
    (hm : m ∈ Icc (2264/1000:ℝ) (2265/1000))
    (ht : t ∈ Icc (0:ℝ) (3/5)) :
    5 < (20-6*m)+(18-4*m)*t+(2-2*m)*t^2 := by
  have hlinear := mul_nonneg (show 0 ≤ 18-4*m by linarith only [hm.2]) ht.1
  have hquadratic := mul_nonneg (show 0 ≤ 5-2*m by linarith only [hm.2]) (sq_nonneg t)
  have hcross := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have ht2 : t^2 ≤ (9/25:ℝ) := by nlinarith only [hcross,ht.2]
  nlinarith only [hm.2,ht2,hlinear,hquadratic]

theorem six_printed_mass_derivative_positive {m t : ℝ}
    (hm : m ∈ Icc (2264/1000:ℝ) (2265/1000))
    (ht : t ∈ Icc (0:ℝ) (3/5)) :
    0 < deriv (fun u : ℝ => sixPrintedStationary u t) m := by
  rw [six_printed_mass_derivative_formula]
  exact (by norm_num : (0:ℝ) < 5).trans (six_printed_mass_derivative_bound hm ht)

end UnifiedPSD.PoissonSixWideSigns
