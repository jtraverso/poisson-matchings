/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
import all Poisson.ActivityOptimization
public import Poisson.ClosureUpper
public import Poisson.AsymmetricMass
public import Poisson.ResidualProfile
public import Poisson.ResidualShape

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

private noncomputable abbrev expA : ℝ := 740818221/10^9
private noncomputable abbrev expL : ℝ := 792193183/10^9
private noncomputable abbrev expR : ℝ := 791777390/10^9
private noncomputable abbrev mix (t : ℝ) : ℝ := (1-t)*expL+t*expR
private noncomputable abbrev weightPoly (a b : ℝ) : ℝ :=
  (a^3*b+6*a^2+6*a*b+24*a+8*b+60)/105

private theorem exp_at_most (x K : ℝ) (hx : 0 ≤ x) (hK : 0 ≤ K)
    (h : 1 ≤ K*∑ j ∈ Finset.range 11, x^j/(j.factorial:ℝ)) : Real.exp (-x) ≤ K := by
  rw [Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx 11) hK)

private theorem exp_bounds :
    Real.exp (-(21/10:ℝ)*(1/7)) ≤ expA ∧
    Real.exp (-(21/10:ℝ)*(1079/2000-3*(1/7))) ≤ expL ∧
    Real.exp (-(21/10:ℝ)*(2159/4000-3*(1/7))) ≤ expR := by
  simp only [neg_mul]
  refine ⟨exp_at_most _ _ (by norm_num) (by norm_num [expA]) ?_,
    exp_at_most _ _ (by norm_num) (by norm_num [expL]) ?_,
    exp_at_most _ _ (by norm_num) (by norm_num [expR]) ?_⟩ <;>
    norm_num [expA,expL,expR,Finset.sum_range_succ,Nat.factorial]

private theorem exp_residual_chord {D : ℝ} (h₀ : 1079/2000 ≤ D) (h₁ : D ≤ 2159/4000) :
    Real.exp (-(21/10)*(D-3*(1/7))) ≤ mix (4000*(D-1079/2000)) := by
  let t := 4000*(D-1079/2000)
  have ht : 0 ≤ t := by dsimp [t]; linarith only [h₀]
  have ht' : 0 ≤ 1-t := by dsimp [t]; linarith only [h₁]
  let x : ℝ := -(21/10)*(1079/2000-3*(1/7))
  let y : ℝ := -(21/10)*(2159/4000-3*(1/7))
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) ht' ht (show 1-t+t=1 by ring)
  simp only [smul_eq_mul] at h
  rw [show (1-t)*x+t*y= -(21/10)*(D-3*(1/7)) by dsimp [x,y,t]; ring] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left exp_bounds.2.1 ht')
    (mul_le_mul_of_nonneg_left exp_bounds.2.2 ht))

private theorem rational_residual {D : ℝ} (h₁ : D ≤ 2159/4000) :
    (3320117/1000000)*weightPoly expA (mix (4000*(D-1079/2000))) <
      174701/50000-(56391/50000)*D := by
  dsimp [weightPoly,mix,expA,expL,expR]
  linarith only [h₁]

private theorem real_residual {D : ℝ} (h₀ : 1079/2000 ≤ D) (h₁ : D ≤ 2159/4000) :
    Real.exp ((21/10)*(4/7))*weightPoly (Real.exp (-(21/10)*(1/7)))
      (Real.exp (-(21/10)*(D-3*(1/7)))) < 174701/50000-(56391/50000)*D := by
  apply lt_of_le_of_lt _ (rational_residual h₁)
  apply mul_le_mul (b := 3320117/1000000) (d := weightPoly expA (mix (4000*(D-1079/2000))))
    tuned_endpoints.2 _ (by dsimp [weightPoly]; positivity) (by norm_num)
  have ha := exp_bounds.1
  have hb := exp_residual_chord h₀ h₁
  dsimp only [weightPoly]
  gcongr

/-- The exact three-full-caps and one-residual profile bounds every deficit vector
of mass between three and four caps, at any nonnegative activity. -/
theorem eight_three_caps_laplace_bound (d : EightBlock → ℝ) {D u : ℝ}
    (hd : ∀ e, 0 ≤ d e ∧ d e ≤ 1/7) (hm : (∑ e, d e) = D)
    (h₀ : 3*(1/7) < D) (h₁ : D < 4*(1/7)) (hu : 0 ≤ u) :
    (∑ σ : EightTestPerm, rowWeight σ*Real.exp (-u*∑ j ∈ rowSample σ,d j)) ≤
      let a := Real.exp (-u*(1/7))
      let b := Real.exp (-u*(D-3*(1/7)))
      (a^3*b+6*a^2+6*a*b+24*a+8*b+60)/105 := by
  classical
  let F := rowSample (Equiv.refl (Fin 4 × Fin 2))
  have hF : IsUnorderedPartition F := rowSample_partition _
  obtain ⟨z,hz,hmz,hout,hi,hLap⟩ := eight_capped_laplace_perfect_extremizer d
    (1/7) u (by norm_num) hu hd (by rw [hm]; exact h₁.le) F hF
  obtain ⟨e,he,hform⟩ := eight_three_caps_shape F hF z (1/7) D hz hout
    (hmz.trans hm) h₀ h₁ hi
  have hall (j) : z j = if j=e then D-3*(1/7) else if j∈F then 1/7 else 0 := by
    by_cases hj : j∈F
    · simpa [hj] using hform j hj
    · have hne : j ≠ e := fun h => hj (h ▸ he)
      simpa [hj,hne] using hout j hj
  have exactProfile := eight_perfect_residual_laplace F hF e he z (1/7) (D-3*(1/7)) u hall
  dsimp only at exactProfile
  have ident : (∑ σ : EightTestPerm,rowWeight σ*Real.exp (-u*∑ j ∈ rowSample σ,z j)) =
      weightPoly (Real.exp (-u*(1/7))) (Real.exp (-u*(D-3*(1/7)))) := by
    rw [exactProfile]
    dsimp only [weightPoly]; ring
  exact hLap.trans_eq ident

/-- Strict residual mass bound at one activity, using the sharp capped Laplace profile. -/
theorem eight_capped_mass_residual {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i*(31/10:ℝ)^((M i ∩ F).card)) ≤ Real.exp ((21/10)*∑ i, w i*((M i ∩ F).card : ℝ))) :
    (∑ i, w i*((M i).card : ℝ)) < 13841/4000 := by
  classical
  let μ := ∑ i, w i*((M i).card : ℝ)
  let D := 4-μ
  let d := fun e : EightBlock => 1/7-∑ i, if e ∈ M i then w i else 0
  have pre := eight_law_deficit_laplace w M hw hn hM hcap (21/10) (by norm_num)
    (by norm_num only [show (1+21/10:ℝ)=31/10 by norm_num]; exact htest)
  obtain ⟨hm,hd,hL⟩ := pre
  change (∑ e,d e) = D at hm
  change ∀ e, 0 ≤ d e ∧ d e ≤ 1/7 at hd
  change _ - _*D ≤ Real.exp ((21/10)*(4/7))*
    (∑ σ : EightTestPerm, rowWeight σ*Real.exp (-(21/10)*∑ e ∈ rowSample σ,d e)) at hL
  norm_num1 at hL
  have hu := eight_capped_mass_two_secants w M hw hn hM hcap htest
  change μ < 6921/2000 at hu
  change μ < 13841/4000
  by_contra! hbad
  have h₀ : 1079/2000 ≤ D := by dsimp [D]; linarith only [hu]
  have h₁ : D ≤ 2159/4000 := by dsimp [D]; linarith only [hbad]
  have hLap := eight_three_caps_laplace_bound d hd hm
    (by linarith only [h₀]) (by linarith only [h₁]) (by norm_num : 0 ≤ (21/10:ℝ))
  have contra := (mul_le_mul_of_nonneg_left hLap (Real.exp_pos ((21/10:ℝ)*(4/7))).le).trans_lt
    (real_residual h₀ h₁)
  norm_num1 at contra
  linarith only [hL,contra]

end PoissonRoute
