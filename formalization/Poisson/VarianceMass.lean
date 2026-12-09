/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.VarianceBridge
public import Poisson.CertoArithmetic

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

private theorem row_lower_three_halves (S : Finset EightBlock)
    (hS : pairCompatible blockDisjoint S) :
    17/80 + (309/560) * (S.card : ℝ) ≤
      ∑ σ : EightTestPerm, rowWeight σ * (5/2 : ℝ) ^ ((S ∩ rowSample σ).card) := by
  have ht := eight_uniform_hitting_polynomial S hS (3/2)
  norm_num only [show (1+3/2:ℝ)=5/2 by norm_num] at ht
  rw [ht]
  have hs := block_rank_le (by decide : 0 < 2) S hS
  generalize hk : S.card = k at *
  interval_cases k <;> norm_num [blockProfile, Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose]

private theorem exp_neg_quadratic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t^2 / 2 := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hpos : 0 ≤ 1-t+t^2/2 := by nlinarith only [sq_nonneg (t-1)]
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  calc
    1 ≤ (1-t+t^2/2)*(1+t+t^2/2) := by nlinarith only [sq_nonneg (t^2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h]) hpos

private theorem exp_hit_deficit {m : ℝ} (hd : 0 ≤ 4/7-m) :
    Real.exp ((3/2)*m) ≤ (28289/12005)*(1-(3/2)*(4/7-m)+(9/8)*(4/7-m)^2) := by
  let t : ℝ := (3/2)*(4/7-m)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hp : 0 ≤ 1-t+t^2/2 := by nlinarith only [sq_nonneg (t-1)]
  have he := Real.exp_bound' (x := (6/7:ℝ)) (n := 6) (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  rw [show (3/2)*m = 6/7 + (-t) by dsimp [t]; ring, Real.exp_add]
  calc
    _ ≤ Real.exp (6/7)*(1-t+t^2/2) :=
      mul_le_mul_of_nonneg_left (exp_neg_quadratic ht) (Real.exp_pos _).le
    _ ≤ (28289/12005)*(1-t+t^2/2) := mul_le_mul_of_nonneg_right (by linarith only [he]) hp
    _ = _ := by dsimp [t]; ring

/-- A single positive comparison at activity 3/2 on every perfect test, referred
to that test's own mean, forces expected mass strictly below 701/200. -/
theorem eight_capped_poisson_mass_variance {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (5/2:ℝ)^(((M i) ∩ F).card)) ≤
        Real.exp ((3/2) * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    (∑ i, w i * ((M i).card : ℝ)) < 701/200 := by
  classical
  let μ := ∑ i, w i * ((M i).card : ℝ)
  let D : ℝ := 4-μ
  let δ := fun σ : EightTestPerm => (4/7:ℝ) - ∑ i, w i * (((M i ∩ rowSample σ).card) : ℝ)
  obtain ⟨hδ,hm,hq⟩ := eight_law_deficit_moments w M hw hcap
  change ∀ σ, 0 ≤ δ σ at hδ
  change (∑ σ, rowWeight σ * δ σ) = D/7 at hm
  change (∑ σ, rowWeight σ * (δ σ)^2) ≤ (D^2+4*D/7)/35 at hq
  have hwσ (σ : EightTestPerm) : 0 ≤ rowWeight σ := by unfold rowWeight; positivity
  have hD : 0 ≤ D := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun σ _ => mul_nonneg (hwσ σ) (hδ σ))
    linarith only [h,hm]
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (row_lower_three_halves (M i) (hM i)) (hw i)
  have heq : (∑ i, w i * (17/80+(309/560)*((M i).card:ℝ))) = 17/80+(309/560)*μ := by
    simp_rw [mul_add, show ∀ i, w i*((309/560)*((M i).card:ℝ)) =
      (309/560)*(w i*((M i).card:ℝ)) by intro i; ring]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hn, ← Finset.mul_sum, one_mul]
  rw [heq, ← eight_exchange_sums] at hl
  have hu := Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
    mul_le_mul_of_nonneg_left ((htest _ (rowSample_partition σ)).trans (exp_hit_deficit (hδ σ))) (hwσ σ)
  have hh := hl.trans hu
  change _ ≤ ∑ σ, rowWeight σ * ((28289/12005)*(1-3/2*δ σ+9/8*(δ σ)^2)) at hh
  have hu' : (∑ σ, rowWeight σ * ((28289/12005)*(1-3/2*δ σ+9/8*(δ σ)^2))) =
      (28289/12005)*(1-3/2*(D/7)+9/8*(∑ σ, rowWeight σ*(δ σ)^2)) := by
    simp_rw [show ∀ σ : EightTestPerm, rowWeight σ * ((28289/12005)*(1-3/2*δ σ+9/8*(δ σ)^2)) =
      (28289/12005)*(rowWeight σ-3/2*(rowWeight σ*δ σ)+9/8*(rowWeight σ*(δ σ)^2)) by intro σ; ring]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, eight_sum_row_weights, hm]
  rw [hu'] at hh
  change μ < 701/200
  by_contra! hbad
  have hD' : D ≤ 99/200 := by dsimp [D]; linarith only [hbad]
  have hprod := mul_nonneg hD (sub_nonneg.mpr hD')
  have hμ : μ = 4-D := by dsimp [D]; ring
  rw [hμ] at hh
  have margin := CertoArithmetic.eightDeficitMargin D (D^2) hD' (by nlinarith only [hprod])
  linarith only [margin,hh,hq]

end PoissonRoute
