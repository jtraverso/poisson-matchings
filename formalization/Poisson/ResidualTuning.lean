/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
import all Poisson.ResidualMass
public import Poisson.ResidualMass

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

private noncomputable abbrev u : ℝ := 25/12
private noncomputable abbrev lo : ℝ := 2159/4000
private noncomputable abbrev hi : ℝ := 539759/10^6
private noncomputable abbrev A : ℝ := 742584175081/10^12
private noncomputable abbrev B₀ : ℝ := 793245894712/10^12
private noncomputable abbrev B₁ : ℝ := 793231021491/10^12
private noncomputable abbrev K : ℝ := 3288646856893/10^12

private theorem exp_upper : Real.exp (u*(4/7)) ≤ K := by
  let x : ℝ := 25/42
  rw [show u*(4/7)=x+x by norm_num [u,x],Real.exp_add]
  have hh := Real.exp_bound' (x := x) (n := 17)
    (by norm_num [x]) (by norm_num [x]) (by decide)
  norm_num [x,Finset.sum_range_succ,Nat.factorial] at hh
  exact (mul_self_le_mul_self (Real.exp_pos _).le hh).trans (by norm_num [K])

/-- Certo-Math 0.40.0 checked the affine margin at activity 25/12. -/
theorem certo_eight_residual_tuned (D : ℝ)
    (deficit_cap : (-539759/1000000 : ℚ) + D ≤ 0)
    : (1013423640124878095048899654961158462164209495787060041223865457/1877548274458800923051097508309470331941418668197707254471500000 : ℚ) - D ≥ 0 := by
  linarith only [deficit_cap]

private theorem residual_comparison {D : ℝ} (hl : lo ≤ D) (hr : D ≤ hi) :
    Real.exp (u*(4/7))*weightPoly (Real.exp (-u*(1/7))) (Real.exp (-u*(D-3*(1/7)))) <
      1505981/435456-(482225/435456)*D := by
  have negs : Real.exp (-u*(1/7)) ≤ A ∧ Real.exp (-u*(lo-3*(1/7))) ≤ B₀ ∧
      Real.exp (-u*(hi-3*(1/7))) ≤ B₁ := by
    simp only [neg_mul]
    refine ⟨exp_at_most _ _ (by norm_num [u]) (by norm_num [A]) ?_,
      exp_at_most _ _ (by norm_num [u,lo]) (by norm_num [B₀]) ?_,
      exp_at_most _ _ (by norm_num [u,hi]) (by norm_num [B₁]) ?_⟩ <;>
      norm_num [Finset.sum_range_succ,Nat.factorial,u,A,B₀,B₁,lo,hi]
  let t := (D-lo)/(hi-lo)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (by norm_num [lo,hi])
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one (by norm_num [lo,hi])).mpr (by linarith only [hr]))
  have ch := convexOn_exp.2 (Set.mem_univ (-u*(lo-3*(1/7)))) (Set.mem_univ (-u*(hi-3*(1/7))))
    ht' ht (show 1-t+t=1 by ring)
  simp only [smul_eq_mul] at ch
  rw [show (1-t)*(-u*(lo-3*(1/7)))+t*(-u*(hi-3*(1/7)))= -u*(D-3*(1/7)) by
    dsimp [t,lo,hi,u]; ring] at ch
  have b := ch.trans (add_le_add (mul_le_mul_of_nonneg_left negs.2.1 ht') (mul_le_mul_of_nonneg_left negs.2.2 ht))
  have p : weightPoly (Real.exp (-u*(1/7))) (Real.exp (-u*(D-3*(1/7)))) ≤
      weightPoly A ((1-t)*B₀+t*B₁) := by
    have a := negs.1
    dsimp only [weightPoly]
    gcongr
  apply (mul_le_mul exp_upper p (by dsimp [weightPoly]; positivity) (by norm_num [K])).trans_lt
  dsimp only [t,weightPoly,A,B₀,B₁,K]
  rw [show hi-lo=(9/10^6:ℝ) by norm_num [hi,lo]]
  dsimp only [hi,lo] at hr ⊢
  have margin := certo_eight_residual_tuned D (by norm_num; linarith only [hr])
  norm_num at margin
  linarith only [margin]

/-- Two rational activities on perfect tests give a strict upper bound for the
mean size, allowing nonuniform edge marginals up to one seventh. -/
theorem eight_capped_mass_residual_tuned {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i*(31/10:ℝ)^((M i ∩ F).card)) ≤ Real.exp ((21/10)*∑ i, w i*((M i ∩ F).card : ℝ)))
    (htuned : ∀ F, IsUnorderedPartition F →
      (∑ i, w i*(37/12:ℝ)^((M i ∩ F).card)) ≤ Real.exp ((25/12)*∑ i, w i*((M i ∩ F).card : ℝ))) :
    (∑ i, w i*((M i).card : ℝ)) < 3460241/1000000 := by
  classical
  let D := 4-∑ i, w i*((M i).card:ℝ)
  obtain ⟨hs,hd,hL⟩ := eight_law_deficit_laplace w M hw hn hM hcap u (by norm_num [u])
    (by rwa [show 1+u=(37/12:ℝ) by norm_num [u]])
  have old := eight_capped_mass_residual w M hw hn hM hcap htest
  by_contra! bad
  have hl : lo ≤ D := by dsimp only [lo,D]; linarith only [old]
  have hr : D ≤ hi := by dsimp only [hi,D]; linarith only [bad]
  have hP := eight_three_caps_laplace_bound _ hd hs
    ((by norm_num [lo] : 3*(1/7:ℝ) < lo).trans_le hl)
    (hr.trans_lt (by norm_num [hi])) (by norm_num [u] : 0 ≤ u)
  have contra := (mul_le_mul_of_nonneg_left hP (Real.exp_pos (u*(4/7))).le).trans_lt
    (residual_comparison hl hr)
  change _ - _*D ≤ _ at hL
  rw [show 1+4*u/7+6*u^2/35+4*u^3/105+u^4/105=(1505981/435456:ℝ) by norm_num [u],
    show u/7+3*u^2/35+3*u^3/105+u^4/105=(482225/435456:ℝ) by norm_num [u]] at hL
  exact (not_lt_of_ge hL) contra

end PoissonRoute
