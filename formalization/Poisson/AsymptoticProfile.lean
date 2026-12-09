/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.GeneralContactAlgebra
import all Poisson.GeneralContactAlgebra

@[expose] public section
open scoped BigOperators

namespace PoissonRoute

/-- A factorial coefficient divided by the coefficient of the comparison exponential. -/
noncomputable def normalizedLayerCoeff (r : ℕ) (d : ℝ) (j : ℕ) : ℝ :=
  layerMoment r d j / (((r:ℝ)-d)/(2*r-1))^j

private lemma sign_low {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ 1/10) {j : ℕ} (hj : 4*j ≤ 3*r) :
    layerSign r (1-x) j ≤ 0 := by
  let d := 1-x
  have hd : 9/10 ≤ d := by dsimp [d]; linarith
  have hd' : d ≤ 1 := by dsimp [d]; linarith
  have hr' : 0 ≤ (r:ℝ) := by positivity
  have hj' : (j:ℝ) ≤ 3*r/4 := by
    have hp : (4:ℝ)*j ≤ 3*r := by exact_mod_cast hj
    linarith
  have hsq : 81/100 ≤ d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d+9/10 by linarith)]
  have hn : 1 - d^2/2 - 3*d/4 ≤ 0 := by linarith
  have h := (layer_sign_strictMono (r:=(r:ℝ)) (d:=d) (by linarith)).monotone hj'
  unfold layerSign at *
  change _ + _ + _ ≤ 0
  change _ ≤ _ at h
  dsimp [d] at h ⊢
  dsimp [d] at *
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hr' hn, mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 1-x by linarith) (show (1-x)-1 ≤ 0 by linarith)]

/-- All normalized coefficients up to three quarters of the rank are at most one. -/
theorem normalizedLayerCoeff_low {r : ℕ} (hr : 512 ≤ r) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/10) {j : ℕ} (hj : 4*j ≤ 3*r) :
    normalizedLayerCoeff r (1-x) j ≤ 1 := by
  let p := ((r:ℝ)-(1-x))/(2*r-1)
  have hr' : (512:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have raw : layerMoment r (1-x) j ≤ p^j := by
    induction j with
    | zero => simp [layerMoment,layerBase]
    | succ j ih =>
      have hjr : j < r := by omega
      have hj' : 4*j ≤ 3*r := by omega
      have hs := sign_low (by omega : 1 ≤ r) hx hx' hj'
      have hh := layer_moment_difference hjr (1-x)
      have hn : layerBase r j*j*layerSign r (1-x) j ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (layerBase_pos (by omega : j ≤ r)).le (by positivity)) hs
      have H := nonpos_of_mul_nonpos_right (hh.le.trans hn) (layer_diff_scale_pos hjr)
      change layerMoment r (1-x) (j+1) - p*layerMoment r (1-x) j ≤ 0 at H
      calc
        _ ≤ p*layerMoment r (1-x) j := sub_nonpos.mp H
        _ ≤ p*p^j := mul_le_mul_of_nonneg_left (ih hj') hp.le
        _ = _ := by ring
  exact (div_le_one (pow_pos hp _)).mpr raw

private noncomputable abbrev wallis (r j : ℕ) := layerBase r j * (2:ℝ)^j

private lemma wallis_pos {r j : ℕ} (hj : j ≤ r) : 0 < wallis r j :=
  mul_pos (layerBase_pos hj) (by positivity)

private lemma wallis_step (r j : ℕ) :
    wallis r (j+1) = wallis r j * (2*((r:ℝ)-j)/(2*(r-j)-1)) := by
  simp only [wallis,layerBase,Finset.prod_range_succ,pow_succ]
  rw [show (2:ℝ)*(r-j)-1=2*r-1-2*j by ring]
  ring

/-- The squared Wallis product telescopes with the number of remaining edges. -/
private lemma wallis_sq {r j : ℕ} (hj : j ≤ r) :
    wallis r j ^ 2 * ((r:ℝ)-j) ≤ r := by
  induction j with
  | zero => simp [wallis,layerBase]
  | succ j ih =>
    have hj' : j < r := by omega
    have hz : (1:ℝ) ≤ (r:ℝ)-j := by
      have h : (j:ℝ)+1 ≤ r := by exact_mod_cast hj
      linarith
    let z : ℝ := (r:ℝ)-j
    have hpos : 0 < 2*z-1 := by dsimp [z]; linarith
    have he : (2*z/(2*z-1))^2*(z-1) ≤ z := by
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hpos)]
      dsimp [z] at *
      nlinarith
    rw [wallis_step,Nat.cast_add_one,mul_pow]
    change wallis r j^2*(2*z/(2*z-1))^2*((r:ℝ)-(j+1)) ≤ r
    calc
      _ = wallis r j^2*((2*z/(2*z-1))^2*(z-1)) := by dsimp [z]; ring
      _ ≤ wallis r j^2*z := mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ ≤ r := ih (by omega)

private lemma wallis_sq_all {r j : ℕ} (hr : 0 < r) (hj : j ≤ r) :
    wallis r j ^ 2 * ((r:ℝ)-j+1) ≤ 4*r := by
  rcases eq_or_lt_of_le hj with h|h
  · subst j
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hh := wallis_sq (by omega : s ≤ s+1)
    rw [wallis_step]
    simp only [Nat.cast_add_one] at *
    have hc : (↑s+1:ℝ)-s = 1 := by ring
    rw [hc] at hh ⊢
    norm_num at hh ⊢
    nlinarith
  · have hz : (1:ℝ) ≤ (r:ℝ)-j := by
      have h' : (j:ℝ)+1 ≤ r := by exact_mod_cast h
      linarith
    have hh := wallis_sq hj
    nlinarith [mul_nonneg (sq_nonneg (wallis r j)) (sub_nonneg.mpr hz)]

private lemma wallis_base {r j : ℕ} (hr : 0 < r) (hj : j ≤ r) :
    (((r:ℝ)-j)/r)*wallis r j ≤ Real.sqrt (((r:ℝ)-j)/r) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj
  have h := mul_le_mul_of_nonneg_right (wallis_sq hj) (sub_nonneg.mpr hj')
  apply Real.le_sqrt_of_sq_le
  field_simp [hr'.ne']
  nlinarith

private lemma wallis_le {r j : ℕ} (hr : 0 < r) (hj : j ≤ r) :
    wallis r j ≤ 2*Real.sqrt ((r:ℝ)/(r-j+1)) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj
  have hz : 0 < (r:ℝ)-j+1 := by linarith
  have hh := (le_div_iff₀ hz).mpr (wallis_sq_all hr hj)
  have hs := Real.sq_sqrt (div_nonneg hr'.le hz.le)
  have hs' : 4*(r:ℝ)/(r-j+1) = 4*((r:ℝ)/(r-j+1)) := by ring
  rw [hs'] at hh
  nlinarith [Real.sqrt_nonneg ((r:ℝ)/(r-j+1))]

private noncomputable abbrev geomRate (r : ℕ) (x : ℝ) :=
  (2*(r:ℝ)-1)/(2*(r-1+x))

private lemma factor_coeff {r j : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    normalizedLayerCoeff r (1-x) j =
      geomRate r x ^ j * ((((r:ℝ)-j)/r + x*j/r)*wallis r j) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : (r:ℝ) ≠ 0 := by linarith
  have h : (r:ℝ)-(1-x) ≠ 0 := by linarith
  have h' : (r:ℝ)-1+x ≠ 0 := by linarith
  have id : ((((r:ℝ)-(1-x))/(2*r-1))⁻¹) = 2 * geomRate r x := by
    rw [inv_div]
    unfold geomRate
    field_simp
    ring
  unfold normalizedLayerCoeff layerMoment wallis
  rw [div_eq_mul_inv, ← inv_pow, id, mul_pow]
  have eq' : 1 - (j:ℝ)*(1-x)/r = ((r:ℝ)-j)/r + x*j/r := by field_simp; ring
  rw [eq']
  ring

private lemma geom_power_le {r j : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    geomRate r x ^ j ≤ Real.exp ((j:ℝ)/(2*(r-1))) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h : 0 < 2*((r:ℝ)-1) := by linarith
  have h' : 0 < 2*((r:ℝ)-1+x) := by linarith
  have ha : 0 ≤ geomRate r x := div_nonneg (by linarith) h'.le
  have hb : geomRate r x ≤ (2*(r:ℝ)-1)/(2*(r-1)) :=
    div_le_div_of_nonneg_left (by linarith) h (by linarith)
  have he : (2*(r:ℝ)-1)/(2*(r-1)) = 1/(2*(r-1))+1 := by
    apply (div_eq_iff h.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ h.ne']
    ring
  rw [he] at hb
  have hc := pow_le_pow_left₀ ha (hb.trans (Real.add_one_le_exp _)) j
  rw [← Real.exp_nat_mul] at hc
  simpa only [div_eq_mul_inv,one_mul] using hc

private lemma power_uniform {r j : ℕ} (hr : 512 ≤ r) (hj : j ≤ r)
    {x : ℝ} (hx : 0 ≤ x) : geomRate r x ^ j ≤ 5/3 := by
  have hr' : (512:ℝ) ≤ r := by exact_mod_cast hr
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj
  have b : (j:ℝ)/(2*(r-1)) ≤ 256/511 := by
    apply (div_le_iff₀ (by linarith : 0 < 2*((r:ℝ)-1))).mpr
    linarith
  apply (geom_power_le (r:=r) (j:=j) (by omega) hx).trans ((Real.exp_le_exp.mpr b).trans ?_)
  apply (Real.exp_bound' (x:=256/511) (n:=7) (by norm_num) (by norm_num) (by decide)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

private lemma power_mid {r j : ℕ} (hr : 512 ≤ r) (hj : 5*j ≤ 4*r)
    {x : ℝ} (hx : 0 ≤ x) : geomRate r x ^ j ≤ 3/2 := by
  have hr' : (512:ℝ) ≤ r := by exact_mod_cast hr
  have hj' : (5:ℝ)*j ≤ 4*r := by exact_mod_cast hj
  have b : (j:ℝ)/(2*(r-1)) ≤ 1024/2555 := by
    apply (div_le_iff₀ (by linarith : 0 < 2*((r:ℝ)-1))).mpr
    linarith
  apply (geom_power_le (r:=r) (j:=j) (by omega) hx).trans ((Real.exp_le_exp.mpr b).trans ?_)
  apply (Real.exp_bound' (x:=1024/2555) (n:=7) (by norm_num) (by norm_num) (by decide)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

/-- Above three quarters of the rank the full-rank term can grow near the endpoint.
Its singularity is at most inverse square root in the deficit. -/
theorem normalizedLayerCoeff_high {r j : ℕ} (hr : 512 ≤ r) {x : ℝ}
    (hx : 0 ≤ x) (hl : 3*r ≤ 4*j) (hj : j ≤ r) :
    normalizedLayerCoeff r (1-x) j ≤
      3/4 + (10/3)*x*Real.sqrt ((r:ℝ)/(r-j+1)) := by
  have hr' : (512:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r:ℝ) := by linarith
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj
  have hl' : (3:ℝ)*r ≤ 4*j := by exact_mod_cast hl
  let z : ℝ := ((r:ℝ)-j)/r
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hj') hp.le
  have ez : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz
  have a : 0 ≤ geomRate r x := div_nonneg (by linarith) (by linarith)
  have b := power_uniform hr hj hx
  have base : geomRate r x^j*(z*wallis r j) ≤ 3/4 := by
    apply (mul_le_mul_of_nonneg_left (wallis_base (by omega) hj) (pow_nonneg a _)).trans
    by_cases hm : 5*j ≤ 4*r
    · have hz' : z ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
      have hs : Real.sqrt z ≤ 1/2 := by nlinarith [Real.sqrt_nonneg z]
      have hc := mul_le_mul (power_mid hr hm hx) hs (Real.sqrt_nonneg z) (by norm_num)
      exact hc.trans (by norm_num)
    · have hm' : (4:ℝ)*r ≤ 5*j := by exact_mod_cast (by omega : 4*r ≤ 5*j)
      have hz' : z ≤ 1/5 := (div_le_iff₀ hp).mpr (by linarith)
      have hs : Real.sqrt z ≤ 9/20 := by nlinarith [Real.sqrt_nonneg z]
      have hc := mul_le_mul b hs (Real.sqrt_nonneg z) (by norm_num)
      exact hc.trans (by norm_num)
  have hjr : x*j/r ≤ x := (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hj' hx)
  have hwall := wallis_le (by omega) hj
  have hxj : 0 ≤ x*(j:ℝ)/r := by positivity
  have p2 := mul_le_mul hjr hwall (wallis_pos hj).le hx
  have p3 := mul_le_mul b p2 (mul_nonneg hxj (wallis_pos hj).le) (by norm_num)
  rw [factor_coeff (r:=r) (by omega) hx,add_mul,mul_add]
  unfold z at base
  linarith only [base,p3]

end PoissonRoute
