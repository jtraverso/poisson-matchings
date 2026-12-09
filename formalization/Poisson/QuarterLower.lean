/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.AsymptoticProfile
public import Poisson.ProfileCrossing
public import Poisson.PoissonWindow
public import Poisson.GeneralMassProfile
public import Poisson.GeneralMassOptimum
public import Poisson.AsymptoticSmallRank

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

/-- The lower bound for the excess retained mass. -/
noncomputable def quarterGain (r : ℕ) : ℝ := 1/(32*Real.sqrt (Real.sqrt r))

private theorem quarterGain_range {r : ℕ} (hr : 512 ≤ r) :
    0 ≤ quarterGain r ∧ quarterGain r ≤ 1/10 := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have h1 : 1 ≤ Real.sqrt (Real.sqrt (r:ℝ)) := by
    simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hr')
  refine ⟨by unfold quarterGain; positivity, ?_⟩
  unfold quarterGain
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

private theorem normalized_window_bound {r : ℕ} (hr : 512 ≤ r) {s : ℝ} (hs : 0 ≤ s) :
    let S := Finset.range (r+1)
    let H := S.filter (fun j => 3*r ≤ 4*j)
    let A := normalizedLayerCoeff r (1-quarterGain r)
    ∑ j ∈ S, poissonWeight s j*A j ≤
      (∑ j ∈ S, poissonWeight s j) - (1/4)*(∑ j ∈ H, poissonWeight s j) + 5/24 := by
  classical
  let S := Finset.range (r+1)
  let H := S.filter (fun j => 3*r ≤ 4*j)
  let L := S.filter (fun j => 4*j < 3*r)
  let A := normalizedLayerCoeff r (1-quarterGain r)
  let w := poissonWeight s
  change ∑ j ∈ S, w j*A j ≤ (∑ j ∈ S,w j) - (1/4)*(∑ j ∈ H,w j) + 5/24
  have hR : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hroot := Real.sqrt_pos.mpr hR
  have hq := Real.sqrt_pos.mpr hroot
  obtain ⟨hx,hx'⟩ := quarterGain_range hr
  have hw (j : ℕ) : 0 ≤ w j := poissonWeight_nonneg hs j
  have split (v : ℕ → ℝ) : (∑ j ∈ H, v j) + (∑ j ∈ L, v j) = ∑ j ∈ S, v j := by
    simpa only [H,L,not_le] using Finset.sum_filter_add_sum_filter_not S (fun j => 3*r ≤ 4*j) v
  have low : (∑ j ∈ L,w j*A j) ≤ ∑ j ∈ L,w j := by
    apply Finset.sum_le_sum
    intro j hj
    simpa using mul_le_mul_of_nonneg_left
      (normalizedLayerCoeff_low hr hx hx' ((Finset.mem_filter.mp hj).2.le)) (hw j)
  have cap (j : ℕ) (hj : j ∈ H) : w j ≤ (Real.sqrt r)⁻¹ := by
    have ha := poissonWeight_atom_le hr (Finset.mem_filter.mp hj).2 hs
    change poissonWeight s j ≤ _
    refine ha.trans ?_
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hroot (by linarith)
  have smooth := sqrt_weight_window H (Finset.filter_subset ..) w (inv_nonneg.mpr hroot.le)
      (fun j _ => hw j) cap (poissonWeight_sum_le hs H)
  rw [Real.sqrt_inv] at smooth
  let C := (10/3:ℝ)*quarterGain r*Real.sqrt r
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have corr : C*(∑ j ∈ H,w j/Real.sqrt ((r:ℝ)-j+1)) ≤ 5/24 := by
    have v := mul_le_mul_of_nonneg_left smooth hC
    refine v.trans (le_of_eq ?_)
    dsimp [C,quarterGain]
    field_simp [ne_of_gt hq]
    nlinarith [Real.sq_sqrt hroot.le]
  have high : (∑ j ∈ H,w j*A j) ≤
      (3/4)*(∑ j ∈ H,w j) + C*(∑ j ∈ H,w j/Real.sqrt ((r:ℝ)-j+1)) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hjS,hjH⟩ := Finset.mem_filter.mp hj
    have hjr : j ≤ r := by simpa [S] using hjS
    have hc := normalizedLayerCoeff_high hr hx hjH hjr
    rw [Real.sqrt_div hR.le] at hc
    calc
      _ ≤ w j*(3/4 + (10/3)*quarterGain r*(Real.sqrt r / Real.sqrt ((r:ℝ)-j+1))) :=
        mul_le_mul_of_nonneg_left hc (hw j)
      _ = _ := by dsimp [C]; ring
  linarith only [split (fun j => w j*A j),split w,low,high,corr]

/-- The Poisson transform of the normalized two-layer coefficients is at
most one for every nonnegative parameter. -/
theorem quarter_poisson_transform {r : ℕ} (hr : 512 ≤ r) {s : ℝ} (hs : 0 ≤ s) :
    (∑ j ∈ Finset.range (r+1), poissonWeight s j*
      normalizedLayerCoeff r (1-quarterGain r) j) ≤ 1 := by
  classical
  let S := Finset.range (r+1)
  let H := S.filter (fun j => 3*r ≤ 4*j)
  let L := S.filter (fun j => 4*j < 3*r)
  let A := normalizedLayerCoeff r (1-quarterGain r)
  let u := 7*(r:ℝ)/8
  have hR : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hu : 0 < u := by dsimp [u]; positivity
  change (∑ j ∈ S, poissonWeight s j*A j) ≤ 1
  by_cases hus : u ≤ s
  · have bw := normalized_window_bound hr hs
    change (∑ j ∈ S,poissonWeight s j*A j) ≤ (∑ j ∈ S,poissonWeight s j) -
        (1/4)*(∑ j ∈ H,poissonWeight s j) + 5/24 at bw
    have ht := poissonWeight_left_tail hr hus
    change (∑ j ∈ L,poissonWeight s j) ≤ 1/8 at ht
    have split : (∑ j ∈ H,poissonWeight s j)+(∑ j ∈ L,poissonWeight s j) =
        ∑ j ∈ S,poissonWeight s j := by
      simpa only [H,L,not_le] using Finset.sum_filter_add_sum_filter_not S
        (fun j => 3*r ≤ 4*j) (poissonWeight s)
    linarith only [bw,ht,split,poissonWeight_sum_le hs S]
  · obtain ⟨hx,hx'⟩ := quarterGain_range hr
    obtain ⟨k,hlo,hhi⟩ := layer_coeff_crossing (r:=r) (by omega)
      (d:=1-quarterGain r) (by linarith) (by linarith)
    let c := fun j : ℕ => (A j-1)/j.factorial
    have identity (z : ℝ) : Real.exp (-z)*(∑ j ∈ S,c j*z^j) =
        (∑ j ∈ S,poissonWeight z j*A j) - (∑ j ∈ S,poissonWeight z j) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [c,poissonWeight]
      ring
    have hanchor : (∑ j ∈ S,c j*u^j) ≤ 0 := by
      have bw := normalized_window_bound hr hu.le
      change (∑ j ∈ S,poissonWeight u j*A j) ≤ (∑ j ∈ S,poissonWeight u j) -
          (1/4)*(∑ j ∈ H,poissonWeight u j) + 5/24 at bw
      have hmass := poissonWeight_window hr
      change 7/8 ≤ ∑ j ∈ H,poissonWeight u j at hmass
      apply nonpos_of_mul_nonpos_right (a:=Real.exp (-u)) _ (Real.exp_pos _)
      linarith only [identity u,bw,hmass]
    have hsign := single_crossing_power_sum c (r+1) k hs hu (le_of_not_ge hus)
        (fun j hj h => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlo j hj h)) (by positivity))
        (fun j hj h => div_nonneg (sub_nonneg.mpr (hhi j hj h)) (by positivity)) hanchor
    change (∑ j ∈ S,c j*s^j) ≤ 0 at hsign
    linarith only [identity s,mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-s)).le hsign,
      poissonWeight_sum_le hs S]

/-- A Poisson comparison for the normalized coefficients yields a matching
law on the complete graph with every nonnegative edge activity allowed. -/
theorem admitted_of_poisson_transform {r : ℕ} (hr : 2 ≤ r) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (htr : ∀ s : ℝ, 0 ≤ s → (∑ j ∈ Finset.range (r+1),
      poissonWeight s j*normalizedLayerCoeff r (1-x) j) ≤ 1) :
    GeneralAdmitsMass r ((r:ℝ)-1+x) := by
  let m := (r:ℝ)-1+x
  let d := 1-x
  let p := m/(2*(r:ℝ)-1)
  have hR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < p := by dsimp [p,m]; exact div_pos (by linarith) (by linarith)
  apply (general_common_mean_mass_iff hr (by linarith) (by linarith)).mpr
  intro t ht
  change generalLayerRay r m t ≤ Real.exp (m*t/(2*(r:ℝ)-1))
  have eqd : (r:ℝ)-m = d := by dsimp [m,d]; ring
  have eqp : ((r:ℝ)-d)/(2*r-1) = p := by dsimp [p,m,d]; ring
  rw [generalLayerRay_eq_layerProfile,eqd]
  have transform := htr (p*t) (mul_nonneg hp.le ht)
  have eqtr : (∑ j ∈ Finset.range (r+1),poissonWeight (p*t) j*
      normalizedLayerCoeff r d j) = Real.exp (-(p*t))*layerProfile r d t := by
    unfold layerProfile normalizedLayerCoeff
    rw [eqp]
    exact (poissonWeight_polynomial (layerMoment r d) hp.ne' t _).symm
  change (∑ j ∈ Finset.range (r+1),poissonWeight (p*t) j*normalizedLayerCoeff r d j) ≤ 1 at transform
  rw [eqtr,Real.exp_neg,inv_mul_le_one₀ (Real.exp_pos _)] at transform
  have ep : p*t = m*t/(2*(r:ℝ)-1) := by dsimp [p]; ring
  rwa [← ep]

/-- Every excess up to the coefficientwise square-root lower bound is
admitted, in every rank. -/
theorem sqrt_gain_admitted {r : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ 1/(6*Real.sqrt r)) : GeneralAdmitsMass r ((r:ℝ)-1+x) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hs1 : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr'
  apply admitted_of_poisson_transform hr hx (hx'.trans ((div_le_one (by positivity)).mpr (by linarith)))
  intro s hs
  calc
    _ ≤ ∑ j ∈ Finset.range (r+1), poissonWeight s j := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_of_le_one_right (poissonWeight_nonneg hs j)
        (normalizedLayerCoeff_endpoint_bound hr hx hx' (by simpa using hj))
    _ ≤ _ := poissonWeight_sum_le hs _

/-- A common-mean law on the complete graph on 2r vertices attains
r−1+1/(32 r^(1/4)), in every rank r≥2. -/
theorem quarter_gain_admitted {r : ℕ} (hr : 2 ≤ r) :
    GeneralAdmitsMass r ((r:ℝ)-1+quarterGain r) := by
  by_cases hlarge : 512 ≤ r
  · obtain ⟨hx,hx'⟩ := quarterGain_range hlarge
    exact admitted_of_poisson_transform hr hx (by linarith) (fun _ hs => quarter_poisson_transform hlarge hs)
  · apply sqrt_gain_admitted hr (by unfold quarterGain; positivity)
    have hR : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hcap : (r:ℝ) ≤ 625 := by exact_mod_cast (show r ≤ 625 by omega)
    have h1 : Real.sqrt (r:ℝ) ≤ 25 := by
      have h := Real.sqrt_le_sqrt hcap
      norm_num at h
      exact h
    have h2 : Real.sqrt (Real.sqrt (r:ℝ)) ≤ 5 := by
      have h := Real.sqrt_le_sqrt h1
      norm_num at h
      exact h
    have hp := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hR)
    unfold quarterGain
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h2),Real.sq_sqrt (Real.sqrt_nonneg (r:ℝ))]

/-- Explicit combined lower bounds for the global optimum over all
matching laws with common perfect-test means. -/
theorem common_mean_gain_lower {r : ℕ} (hr : 2 ≤ r) {θ : ℝ}
    (hθ : IsGreatest {m : ℝ | GeneralAdmitsMass r m} θ) :
    max (1/(6*Real.sqrt r)) (quarterGain r) ≤ θ-((r:ℝ)-1) := by
  apply max_le
  · have h := hθ.2 (sqrt_gain_admitted hr (by positivity) (le_refl _))
    linarith
  · have h := hθ.2 (quarter_gain_admitted hr)
    linarith

end PoissonRoute
