import EightPrintedPrecision
import GraphEvenClique

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped BigOperators
open PoissonRoute UnifiedPSD.GraphEvenClique

namespace UnifiedPSD.PoissonNumerical

theorem general_ray_three (m t : ℝ) : generalLayerRay 3 m t = sixLayerRay m t := by
  norm_num [generalLayerRay, blockProfile, sixLayerRay, Finset.sum_range_succ,
    Finset.prod_range_succ, Nat.choose]
  ring

theorem general_ray_four (m t : ℝ) : generalLayerRay 4 m t = profile8 m t := by
  norm_num [generalLayerRay, blockProfile, profile8, Finset.sum_range_succ,
    Finset.prod_range_succ, Nat.choose]
  ring

theorem classification_eq_theta (r : ℕ) (hr : 2 ≤ r) {m : ℝ}
    (hmlo : (r : ℝ)-1 ≤ m) (hmhi : m ≤ r)
    (hclass : ∀ z : ℝ, (r : ℝ)-1 ≤ z → z ≤ r →
      ((∀ t : ℝ, 0 ≤ t → generalLayerRay r z t ≤
        Real.exp (z*t/(2*r-1))) ↔ z ≤ m)) : m = theta r hr := by
  have htheta := theta_spec r hr
  have hpass := (general_common_mean_mass_iff hr htheta.1.1.le htheta.1.2.le).mp htheta.2.1
  have hupper : theta r hr ≤ m := (hclass _ htheta.1.1.le htheta.1.2.le).mp hpass
  have hgood := (hclass m hmlo hmhi).mpr le_rfl
  have hadmit := (general_common_mean_mass_iff hr hmlo hmhi).mpr hgood
  exact le_antisymm (htheta.2.2 hadmit) hupper

/-- The manuscript's 36-place mass and 30-place activity cells, attached to
the original greatest admissible Poisson mass on K6. -/
theorem actual_k6_printed_precision :
    ∃ t : ℝ, mass_lo3 < theta 3 (by decide) ∧ theta 3 (by decide) < mass_hi3 ∧
      time_lo3 < t ∧ t < time_hi3 ∧
      generalLayerRay 3 (theta 3 (by decide)) t =
        Real.exp (theta 3 (by decide)/5*t) ∧
      Transcendental ℚ (theta 3 (by decide)) ∧ Transcendental ℚ t := by
  obtain ⟨m,t,ml,mh,tl,th,hma,hta,cls,unique,_⟩ := six_printed_precision
  have hmlo : (3:ℝ)-1 ≤ m := by
    have hh : (2:ℝ) < mass_lo3 := by norm_num [mass_lo3]
    linarith
  have hmhi : m ≤ (3:ℝ) := mh.le.trans (by norm_num [mass_hi3])
  have hident : m = theta 3 (by decide) := classification_eq_theta 3 (by decide) hmlo hmhi (by
    intro z hzlo hzhi
    have hh := cls z (by norm_num at hzlo; exact hzlo) hzhi
    simpa only [general_ray_three, Nat.cast_ofNat, show (2*(3:ℝ)-1)=5 by norm_num,
      div_mul_eq_mul_div] using hh)
  have ht0 : 0 < t := (by norm_num [time_lo3] : (0:ℝ) < time_lo3).trans tl
  have he := (unique t ht0).mpr rfl
  rw [hident] at ml mh he hma
  exact ⟨t,ml,mh,tl,th,(general_ray_three _ _).trans he,hma,hta⟩

/-- Both width-10^-105 cells, attached to the original greatest admissible
Poisson mass on K8 and its unique positive contact. -/
theorem actual_k8_printed_precision :
    ∃ t : ℝ, mass_printed_lo4 < theta 4 (by decide) ∧ theta 4 (by decide) < mass_printed_hi4 ∧
      time_lo4 < t ∧ t < time_hi4 ∧
      generalLayerRay 4 (theta 4 (by decide)) t =
        Real.exp (theta 4 (by decide)/7*t) ∧
      Transcendental ℚ (theta 4 (by decide)) ∧ Transcendental ℚ t := by
  obtain ⟨m,t,ml,mh,tl,th,hma,hta,cls,unique,_⟩ := eight_printed_precision
  have hmlo : (4:ℝ)-1 ≤ m := by
    have hh : (3:ℝ) < mass_printed_lo4 := by norm_num [mass_printed_lo4]
    linarith
  have hmhi : m ≤ (4:ℝ) := mh.le.trans (by norm_num [mass_printed_hi4])
  have hident : m = theta 4 (by decide) := classification_eq_theta 4 (by decide) hmlo hmhi (by
    intro z hzlo hzhi
    have hh := cls z (by norm_num at hzlo; exact hzlo) hzhi
    simpa only [general_ray_four, Nat.cast_ofNat, show (2*(4:ℝ)-1)=7 by norm_num,
      div_mul_eq_mul_div] using hh)
  have ht0 : 0 < t := (by norm_num [time_lo4] : (0:ℝ) < time_lo4).trans tl
  have he := (unique t ht0).mpr rfl
  rw [hident] at ml mh he hma
  exact ⟨t,ml,mh,tl,th,(general_ray_four _ _).trans he,hma,hta⟩

theorem printed_interval_widths :
    mass_hi3 - mass_lo3 = (1/10^36 : ℝ) ∧
    time_hi3 - time_lo3 = (1/10^30 : ℝ) ∧
    mass_printed_hi4 - mass_printed_lo4 = (1/10^105 : ℝ) ∧
    time_hi4 - time_lo4 = (1/10^105 : ℝ) := by
  norm_num [mass_hi3,mass_lo3,time_hi3,time_lo3,
    mass_printed_hi4,mass_printed_lo4,time_hi4,time_lo4]

theorem k8_printed_rounding :
    ∃ t : ℝ, generalLayerRay 4 (theta 4 (by decide)) t =
      Real.exp (theta 4 (by decide)/7*t) ∧
      |theta 4 (by decide) - (3256263243110708124369221/10^24 : ℝ)| < (1/(2*10^24) : ℝ) ∧
      |t - (1581109654157750614150659/10^24 : ℝ)| < (1/(2*10^24) : ℝ) := by
  obtain ⟨t,ml,mh,tl,th,he,_,_⟩ := actual_k8_printed_precision
  refine ⟨t,he,?_,?_⟩
  · rw [abs_lt]
    constructor
    · have hh : (3256263243110708124369221/10^24 : ℝ) - 1/(2*10^24) < mass_printed_lo4 := by
        norm_num [mass_printed_lo4]
      linarith
    · have hh : mass_printed_hi4 < (3256263243110708124369221/10^24 : ℝ) + 1/(2*10^24) := by
        norm_num [mass_printed_hi4]
      linarith
  · rw [abs_lt]
    constructor
    · have hh : (1581109654157750614150659/10^24 : ℝ) - 1/(2*10^24) < time_lo4 := by
        norm_num [time_lo4]
      linarith
    · have hh : time_hi4 < (1581109654157750614150659/10^24 : ℝ) + 1/(2*10^24) := by
        norm_num [time_hi4]
      linarith

end UnifiedPSD.PoissonNumerical
