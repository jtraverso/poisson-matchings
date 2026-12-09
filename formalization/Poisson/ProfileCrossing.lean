/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.PoissonSmoothing
public import Poisson.GeneralContactAlgebra
import all Poisson.GeneralContactAlgebra

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

/-- The normalized coefficients can cross the level one only upwards.
This includes the case in which all coefficients lie at or below one. -/
theorem layer_coeff_crossing {r : ℕ} (hr : 2 ≤ r) {d : ℝ}
    (hd : 1/2 < d) (hd1 : d ≤ 1) :
    let a := fun j : ℕ => layerMoment r d j / (((r:ℝ)-d)/(2*r-1))^j
    ∃ k : ℕ, (∀ j < r+1, j < k → a j ≤ 1) ∧
      (∀ j < r+1, k ≤ j → 1 ≤ a j) := by
  let p := ((r:ℝ)-d)/(2*r-1)
  let a := fun j : ℕ => layerMoment r d j / p^j
  change ∃ k : ℕ, (∀ j < r+1, j < k → a j ≤ 1) ∧
      (∀ j < r+1, k ≤ j → 1 ≤ a j)
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have mono := (layer_sign_strictMono (r:=(r:ℝ)) hd).monotone
  have step (i : ℕ) (hi : i < r) :
      (layerSign r d i ≤ 0 → a (i+1) ≤ a i) ∧
      (0 ≤ layerSign r d i → a i ≤ a (i+1)) := by
    have eqd := layer_moment_difference hi d
    have hscale := layer_diff_scale_pos hi
    have hbase := mul_nonneg (layerBase_pos (r:=r) (j:=i) hi.le).le (Nat.cast_nonneg i (α:=ℝ))
    constructor
    · intro hsign
      have hm : layerMoment r d (i+1) ≤ p*layerMoment r d i := by
        apply sub_nonpos.mp
        apply nonpos_of_mul_nonpos_right (a:= (r:ℝ)*(2*r-1)*(2*r-1-2*i)) _ hscale
        rw [show p = ((r:ℝ)-d)/(2*r-1) by rfl, eqd]
        exact mul_nonpos_of_nonneg_of_nonpos hbase hsign
      apply (div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)).mpr
      rw [pow_succ]
      calc
        _ ≤ (p*layerMoment r d i)*p^i := mul_le_mul_of_nonneg_right hm (pow_pos hp _).le
        _ = _ := by ring
    · intro hsign
      have hm : p*layerMoment r d i ≤ layerMoment r d (i+1) := by
        apply sub_nonneg.mp
        apply nonneg_of_mul_nonneg_right (a:= (r:ℝ)*(2*r-1)*(2*r-1-2*i)) _ hscale
        rw [show p = ((r:ℝ)-d)/(2*r-1) by rfl, eqd]
        exact mul_nonneg hbase hsign
      apply (div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)).mpr
      rw [pow_succ]
      calc
        _ = (p*layerMoment r d i)*p^i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (pow_pos hp _).le
  have before (i : ℕ) (hi : i ≤ r) (hs : layerSign r d i ≤ 0) : a i ≤ 1 := by
    induction i with
    | zero => simp [a,layerMoment,layerBase]
    | succ i ih =>
      have hsi : layerSign r d i ≤ 0 :=
        (mono (by exact_mod_cast Nat.le_succ i)).trans hs
      exact ((step i (by omega)).1 hsi).trans (ih (by omega) hsi)
  classical
  by_cases hex : ∃ j : ℕ, j < r+1 ∧ 1 < a j
  · let k := Nat.find hex
    have hk : k < r+1 ∧ 1 < a k := Nat.find_spec hex
    have hks : 0 ≤ layerSign r d k := by
      by_contra! hs
      exact (not_lt_of_ge (before k (by omega) hs.le)) hk.2
    refine ⟨k, ?_, ?_⟩
    · intro j hj h
      by_contra! bad
      exact Nat.find_min hex h ⟨hj,bad⟩
    · intro j hj hkj
      have after (n : ℕ) (hn : k+n ≤ r) : a k ≤ a (k+n) := by
        induction n with
        | zero => simp
        | succ n ih =>
          have hsn : 0 ≤ layerSign r d (k+n) :=
            hks.trans (mono (by exact_mod_cast Nat.le_add_right k n))
          exact (ih (by omega)).trans ((step (k+n) (by omega)).2 (by simpa using hsn))
      exact hk.2.le.trans (by simpa [Nat.add_sub_of_le hkj] using after (j-k) (by omega))
  · exact ⟨r+1, fun j hj _ => le_of_not_gt (fun h => hex ⟨j,hj,h⟩), by omega⟩

end PoissonRoute
