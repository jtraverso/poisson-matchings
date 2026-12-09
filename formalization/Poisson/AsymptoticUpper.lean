/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.PoissonWindow
public import Poisson.AsymptoticProfile
public import Poisson.GeneralMassOptimum
import all Poisson.AsymptoticProfile

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

private lemma wallis_lower {r j : ℕ} (hj : j ≤ r) :
    (r:ℝ)+1 ≤ wallis r j ^ 2 * ((r:ℝ)-j+1) := by
  induction j with
  | zero => simp [wallis,layerBase]
  | succ j ih =>
    let k := (r:ℝ)-j
    have hk : 1 ≤ k := by
      have h : (j:ℝ)+1 ≤ r := by exact_mod_cast hj
      dsimp [k]; linarith
    have hden : 0 < 2*k-1 := by linarith
    have hfac : k+1 ≤ (2*k/(2*k-1))^2 * k := by
      rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hden)]
      nlinarith
    have hi := ih (by omega)
    rw [wallis_step, mul_pow, Nat.cast_add_one]
    change (r:ℝ)+1 ≤ wallis r j ^2 * (2*k/(2*k-1))^2 * ((r:ℝ)-(j+1)+1)
    calc
      _ ≤ wallis r j ^2 * (k+1) := hi
      _ ≤ wallis r j ^2 * ((2*k/(2*k-1))^2*k) := mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
      _ = _ := by dsimp [k]; ring

private theorem normalizedLayerCoeff_upper_window {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    x * Real.sqrt (((r:ℝ)+1)/(r-j+1)) ≤ normalizedLayerCoeff r (1-x) j := by
  have hR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hJ : (j:ℝ) ≤ r := by exact_mod_cast hj
  have hden : 0 < (r:ℝ)-j+1 := by linarith
  have hW : Real.sqrt (((r:ℝ)+1)/(r-j+1)) ≤ wallis r j := by
    apply (Real.sqrt_le_left (wallis_pos hj).le).2
    exact (div_le_iff₀ hden).2 (wallis_lower hj)
  have hbase : x ≤ ((r:ℝ)-j)/r + x*j/r := by
    rw [←add_div]
    apply (le_div_iff₀ (by linarith : (0:ℝ)<r)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hJ) (by linarith : 0 ≤ 1-x)]
  have hgeom : 1 ≤ geomRate r x := by
    unfold geomRate
    apply (one_le_div (by linarith)).2
    linarith
  rw [factor_coeff hr hx]
  calc
    _ ≤ (((r:ℝ)-j)/r + x*j/r)*wallis r j :=
      mul_le_mul hbase hW (Real.sqrt_nonneg _) (hx.trans hbase)
    _ ≤ _ := le_mul_of_one_le_left
      (mul_nonneg (hx.trans hbase) (wallis_pos hj).le) (one_le_pow₀ hgeom)

private theorem poissonWeight_near_top {r : ℕ} (hr : 5 ≤ r) :
    3/4 ≤ ∑ j ∈ (Finset.range (r+1)).filter (fun j : ℕ => (r:ℝ)-4*Real.sqrt r < (j:ℝ)),
      poissonWeight ((r:ℝ)-2*Real.sqrt r) j := by
  classical
  let v := Real.sqrt (r:ℝ)
  let s := (r:ℝ)-2*v
  have hr' : (5:ℝ) ≤ r := by exact_mod_cast hr
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v^2 = r := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ s := by dsimp [s]; nlinarith [sq_nonneg (v-1)]
  let S := (Finset.range (r+1)).filter (fun j : ℕ => (r:ℝ)-4*v < (j:ℝ))
  have h := poissonWeight_chebyshev_complement hs S (c:=2*v) (by
    intro j hj
    by_cases h' : j ≤ r
    · have hl : (j:ℝ) ≤ (r:ℝ)-4*v := by
        by_contra! hh
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩)
      have hh : 2*v ≤ s-j := by dsimp [s]; linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ s-j+2*v)]
    · have hi : (r:ℝ) < j := by exact_mod_cast (lt_of_not_ge h')
      have hh : 2*v ≤ (j:ℝ)-s := by dsimp [s]; linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ (j:ℝ)-s+2*v)])
  change 3/4 ≤ ∑ j ∈ S, poissonWeight s j
  apply le_of_mul_le_mul_left (a:=(2*v)^2) _ (by nlinarith)
  dsimp [s] at h
  linarith

/-- Uniform upper bound on the excess mass of every common-mean feasible law.
It follows from the normalized coefficients on a Poisson window just below the rank. -/
theorem general_common_mean_excess_upper {r : ℕ} (hr : 5 ≤ r) {m : ℝ}
    (hm : GeneralAdmitsMass r m) :
    m - ((r:ℝ)-1) ≤ (4/3) * Real.sqrt ((4*Real.sqrt r+1)/((r:ℝ)+1)) := by
  classical
  let x := m-((r:ℝ)-1)
  have hR : (5:ℝ) ≤ r := by exact_mod_cast hr
  by_cases hx : 0 ≤ x
  case neg => exact (le_of_not_ge hx).trans (by positivity)
  have hmlo : (r:ℝ)-1 ≤ m := by simpa [x] using hx
  have hmhi := general_mass_le_rank hm
  have hpass := (general_common_mean_mass_iff (by omega : 2 ≤ r) hmlo hmhi).1 hm
  let p := m/(2*(r:ℝ)-1)
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hd : (r:ℝ)-m = 1-x := by dsimp [x]; ring
  have hP (t : ℝ) (ht : 0 ≤ t) : layerProfile r (1-x) t ≤ Real.exp (p*t) := by
    rw [←hd,←generalLayerRay_eq_layerProfile]
    exact (hpass t ht).trans_eq (by dsimp [p]; ring_nf)
  have hg := layer_strict_quadratic_necessary (by omega : 3 ≤ r) (d:=1-x)
    (by dsimp [x]; linarith) (by linarith) (by
      intro t ht
      have raw := hP t ht.le
      convert raw using 3
      dsimp [x,p]
      ring)
  have hx' : x ≤ 1/2 := by
    by_contra! hx0
    let d := 1-x
    have hd0 : 0 ≤ d := by dsimp [d,x]; linarith
    have hd1 : d ≤ 1/2 := by dsimp [d]; linarith
    have dh : d^2 ≤ 1/4 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1/2-d) (by linarith : 0 ≤ 1/2+d)]
    change layerSign r d 1 < 0 at hg
    unfold layerSign at hg
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*(r:ℝ)-3) (sub_nonneg.mpr dh)]
  let v := Real.sqrt (r:ℝ)
  let s := (r:ℝ)-2*v
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v^2 = r := Real.sq_sqrt (by positivity)
  have hvlt : 2 ≤ v := by nlinarith
  have hs : 0 ≤ s := by dsimp [s]; nlinarith [mul_nonneg hv (by linarith : 0≤v-2)]
  have hpy : ((r:ℝ)-(1-x))/(2*r-1) = p := by dsimp [x,p]; ring
  have hsp : p*(s/p) = s := mul_div_cancel₀ _ hp.ne'
  let w := poissonWeight s
  let a := normalizedLayerCoeff r (1-x)
  let R := Finset.range (r+1)
  let S := R.filter (fun j : ℕ => (r:ℝ)-4*v < (j:ℝ))
  have hav : (∑ j ∈ R, w j*a j) ≤ 1 := by
    have hid := poissonWeight_polynomial (layerMoment r (1-x)) hp.ne' (s/p) R
    rw [hsp] at hid
    have h₁ := mul_le_mul_of_nonneg_left (hP (s/p) (div_nonneg hs hp.le)) (Real.exp_pos (-s)).le
    rw [hsp,←Real.exp_add,neg_add_cancel,Real.exp_zero] at h₁
    change Real.exp (-s) * (∑ j ∈ R, layerMoment r (1-x) j * (s/p)^j/j.factorial) ≤ 1 at h₁
    rw [hid] at h₁
    simpa only [w,a,normalizedLayerCoeff,hpy] using h₁
  let z := Real.sqrt (((r:ℝ)+1)/(4*v+1))
  have hz : 0 < z := by dsimp [z]; positivity
  have hlocal (j : ℕ) (hj : j ∈ S) : x*z ≤ a j := by
    obtain ⟨hj',hb⟩ := Finset.mem_filter.mp hj
    have hjr : j ≤ r := by simpa [R] using hj'
    have hJ : (j:ℝ) ≤ r := by exact_mod_cast hjr
    have he : z ≤ Real.sqrt (((r:ℝ)+1)/(r-j+1)) := by
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left he hx).trans (normalizedLayerCoeff_upper_window (by omega) hjr hx hx')
  have hsuff : x*z*(3/4) ≤ 1 := by
    calc
      _ ≤ x*z*(∑ j ∈ S, w j) := mul_le_mul_of_nonneg_left (poissonWeight_near_top hr) (mul_nonneg hx hz.le)
      _ = ∑ j ∈ S, w j*(x*z) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ ∑ j ∈ S, w j*a j := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hlocal j hj) (poissonWeight_nonneg hs j)
      _ ≤ ∑ j ∈ R, w j*a j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
        intro j hj _
        have hjr : j ≤ r := by simpa [R] using hj
        have ha := normalizedLayerCoeff_upper_window (by omega : 2 ≤ r) hjr hx hx'
        exact mul_nonneg (poissonWeight_nonneg hs j) ((mul_nonneg hx (Real.sqrt_nonneg _)).trans ha))
      _ ≤ 1 := hav
  have hz' : Real.sqrt ((4*v+1)/((r:ℝ)+1)) = 1/z := by
    unfold z
    rw [one_div, ←Real.sqrt_inv,inv_div]
  change x ≤ (4/3) * Real.sqrt ((4*v+1)/((r:ℝ)+1))
  rw [hz', mul_one_div]
  apply (le_div_iff₀ hz).2
  linarith

/-- A simple fourth-root form of the explicit upper bound. -/
theorem general_common_mean_fourth_root_upper {r : ℕ} (hr : 5 ≤ r) {m : ℝ}
    (hm : GeneralAdmitsMass r m) : m - ((r:ℝ)-1) ≤ 3 / Real.sqrt (Real.sqrt r) := by
  let v := Real.sqrt (r:ℝ)
  let c := Real.sqrt ((4*v+1)/((r:ℝ)+1))
  have hR : (5:ℝ) ≤ r := by exact_mod_cast hr
  have hv : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hv2 : v^2 = r := Real.sq_sqrt (by positivity)
  have hQ : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hprod : (c * Real.sqrt v)^2 ≤ (9/4:ℝ)^2 := by
    dsimp [c]
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hv.le,
      div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (v-1)]
  have hraw := general_common_mean_excess_upper hr hm
  change m-((r:ℝ)-1) ≤ (4/3)*c at hraw
  apply (le_div_iff₀ hQ).2
  have hc : c * Real.sqrt v ≤ 9/4 := by nlinarith [sq_nonneg (c*Real.sqrt v-9/4)]
  calc
    _ ≤ ((4/3)*c)*Real.sqrt v := mul_le_mul_of_nonneg_right hraw hQ.le
    _ ≤ _ := by linarith

end PoissonRoute
