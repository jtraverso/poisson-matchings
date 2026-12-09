/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.PairSwitch
import all Poisson.PairSwitch
import all Poisson.VarianceMass

@[expose] public section
open scoped BigOperators Topology
open Filter
namespace PoissonRoute

/-- Gaussian lower-tail bound at every nonnegative relative deviation, including
the zero-score threshold at deviation one. -/
theorem perfect_weight_lower_gaussian {m : ℕ} (w : Block m 2 → ℝ)
    (h₀ : ∀ e, 0 ≤ w e) (h₁ : ∀ e, w e ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    let μ := (∑ e, w e)/(2*(m:ℝ)-1)
    (∑ σ : Equiv.Perm (Fin m × Fin 2),
      if (∑ e ∈ rowSample σ, w e) ≤ (1-δ)*μ then rowWeight σ else 0) ≤
      Real.exp (-μ*δ^2/4) := by
  let μ := (∑ e, w e)/(2*(m:ℝ)-1)
  have hμ : 0 ≤ μ := by
    cases m with
    | zero =>
      have he (e : Block 0 2) : False := by
        have hc : e.val.card ≤ 0 := by simpa using e.val.card_le_univ
        rw [e.property] at hc
        omega
      let _ : IsEmpty (Block 0 2) := ⟨he⟩
      simp [μ]
    | succ n =>
      exact div_nonneg (Finset.sum_nonneg fun e _ => h₀ e)
        (by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n])
  refine (lower_markov w h₀ h₁ ((1-δ)*μ) (δ/2) (by positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  change δ/2*((1-δ)*μ) + μ/2*(Real.exp (-2*(δ/2))-1) ≤ -μ*δ^2/4
  rw [show -2*(δ/2) = -δ by ring]
  linarith only [mul_le_mul_of_nonneg_left (exp_neg_quadratic hδ) hμ]

/-- Sending the Laplace parameter to infinity bounds the mass at zero. -/
theorem perfect_weight_zero_score_bound {m : ℕ} (w : Block m 2 → ℝ)
    (h₀ : ∀ e, 0 ≤ w e) (h₁ : ∀ e, w e ≤ 1) :
    let μ := (∑ e, w e)/(2*(m:ℝ)-1)
    (∑ σ : Equiv.Perm (Fin m × Fin 2),
      if (∑ e ∈ rowSample σ, w e) ≤ 0 then rowWeight σ else 0) ≤ Real.exp (-μ/2) := by
  let μ := (∑ e, w e)/(2*(m:ℝ)-1)
  have hlim : Tendsto (fun t : ℝ => Real.exp (-2*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h := Real.continuous_exp.continuousAt.tendsto.comp ((hlim.sub_const 1).const_mul (μ/2))
  have hbound : Tendsto (fun t : ℝ => Real.exp (μ/2*(Real.exp (-2*t) - 1)))
      atTop (𝓝 (Real.exp (-μ/2))) := by simpa [Function.comp_def, neg_div] using h
  apply ge_of_tendsto hbound
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simpa using lower_markov w h₀ h₁ 0 t ht

end PoissonRoute
