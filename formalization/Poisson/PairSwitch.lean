/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.UniformPartition
import all Poisson.UniformPartition
import all Poisson.Equipartition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

private abbrev V (m : ℕ) := Fin m × Fin 2
private abbrev P (m : ℕ) := Equiv.Perm (V m)

private theorem rowScore_eq {m : ℕ} (σ : P m) (w : Block m 2 → ℝ) :
    (∑ e ∈ rowSample σ, w e) = ∑ j, w (explicitRow σ j) := by
  classical
  symm
  apply Finset.sum_bij (fun j _ => explicitRow σ j)
  · exact fun _ _ => explicitRow_selected _ _
  · intro j _ k _ he
    let x := σ.symm (j,0)
    have hj : x ∈ (explicitRow σ j).val := (mem_explicitRow _ _ _).mpr (by simp [x])
    rw [he] at hj
    simpa [x] using (mem_explicitRow _ _ _).mp hj
  · intro b hb
    obtain ⟨j,π,h⟩ := (mem_rowSample σ b).mp hb
    refine ⟨j,Finset.mem_univ _,Subtype.ext ?_⟩
    ext x
    rw [row_iff h, mem_explicitRow]
  · exact fun _ _ => rfl

private theorem swapScore_le {m : ℕ} (σ : P m) (b c : V m) (w : Block m 2 → ℝ)
    (h₀ : ∀ e, 0 ≤ w e) (h₁ : ∀ e, w e ≤ 1) :
    (∑ e ∈ rowSample ((Equiv.swap b c).trans σ), w e) ≤
      (∑ e ∈ rowSample σ, w e) + 2 := by
  classical
  simp only [rowScore_eq]
  let τ := (Equiv.swap b c).trans σ
  have same (j : Fin m) (hb : (σ b).1 ≠ j) (hc : (σ c).1 ≠ j) :
      explicitRow τ j = explicitRow σ j := by
    apply Subtype.ext
    ext x
    simp only [mem_explicitRow, τ, Equiv.trans_apply]
    by_cases h : x = b
    · simp [h, hb, hc]
    by_cases h' : x = c
    · simp [h', hb, hc]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  calc
    _ ≤ ∑ j, (w (explicitRow σ j) + (if (σ b).1 = j then 1 else 0) +
           (if (σ c).1 = j then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hb : (σ b).1 = j <;> by_cases hc : (σ c).1 = j <;>
        simp only [hb, hc, ite_true, ite_false, add_zero]
      all_goals first | exact le_of_eq (congrArg w (same j hb hc)) |
        linarith only [h₁ (explicitRow τ j), h₀ (explicitRow σ j)]
    _ = _ := by simp [Finset.sum_add_distrib]; ring

private theorem pairSelected {m : ℕ} (σ : P m) {a b : V m} (e : Block m 2)
    (he : e.val = {a,b}) : e ∈ rowSample σ ↔ (σ a).1 = (σ b).1 := by
  classical
  constructor
  · intro h
    obtain ⟨j,π,hj⟩ := (mem_rowSample σ e).mp h
    exact ((row_iff hj a).mp (by simp [he])).trans ((row_iff hj b).mp (by simp [he])).symm
  · intro h
    have hh : e = explicitRow σ (σ a).1 := by
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le _ (le_of_eq ((explicitRow σ (σ a).1).property.trans e.property.symm))
      intro x hx
      simp only [he, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact (mem_explicitRow _ _ _).mpr (by first | rfl | exact h.symm)
    rw [hh]
    exact explicitRow_selected _ _

private theorem swap_sum_perm {m : ℕ} (b c : V m) (f : P m → ℝ) :
    (∑ σ : P m, f ((Equiv.swap b c).trans σ)) = ∑ σ, f σ := by
  let τ := Equiv.swap b c
  let φ : P m ≃ P m := ⟨fun σ => τ.trans σ, fun σ => τ.symm.trans σ,
    by intro σ; apply Equiv.ext; intro x; simp [Equiv.trans_apply], by intro σ; apply Equiv.ext; intro x; simp [Equiv.trans_apply]⟩
  exact Equiv.sum_comp φ f

private theorem tilted_pair {m : ℕ} (w : Block m 2 → ℝ) (h₀ : ∀ e, 0 ≤ w e)
    (h₁ : ∀ e, w e ≤ 1) (t : ℝ) (ht : 0 ≤ t) (e : Block m 2) :
    let f := fun σ : P m => rowWeight σ * Real.exp (-t * ∑ h ∈ rowSample σ, w h)
    Real.exp (-2*t) * (∑ σ, f σ) ≤
      (2*(m:ℝ)-1) * ∑ σ, if e ∈ rowSample σ then f σ else 0 := by
  classical
  dsimp only
  let f := fun σ : P m => rowWeight σ * Real.exp (-t * ∑ h ∈ rowSample σ, w h)
  let g := fun σ : P m => if e ∈ rowSample σ then f σ else 0
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp e.property
  let C := (Finset.univ : Finset (V m)).erase a
  have hc : (C.card : ℝ) = 2*m-1 := by
    have ha : 0 < m := Nat.zero_lt_of_lt a.1.isLt
    simp [C, Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ m*2), V]
    ring
  have hrow (σ : P m) : Real.exp (-2*t) * f σ ≤
      ∑ c ∈ C, g ((Equiv.swap b c).trans σ) := by
    let R := (explicitRow σ (σ a).1).val
    have haR : a ∈ R := (mem_explicitRow _ _ _).mpr rfl
    have hcard : (R.erase a).card = 1 := by rw [Finset.card_erase_of_mem haR, (explicitRow _ _).property]
    obtain ⟨c,hc'⟩ := Finset.card_eq_one.mp hcard
    have hcR : c ∈ R.erase a := by rw [hc']; exact Finset.mem_singleton_self _
    obtain ⟨hca,hcR⟩ := Finset.mem_erase.mp hcR
    have hsel : e ∈ rowSample ((Equiv.swap b c).trans σ) := by
      apply (pairSelected _ e he).mpr
      simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hab hca.symm, Equiv.swap_apply_left]
      exact ((mem_explicitRow _ _ _).mp hcR).symm
    calc
      _ ≤ g ((Equiv.swap b c).trans σ) := by
        rw [show g ((Equiv.swap b c).trans σ) = f _ by exact ite_eq_left hsel]
        unfold f
        have hb := swapScore_le σ b c w h₀ h₁
        rw [mul_left_comm, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by unfold rowWeight; positivity)
        apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left hb ht]
      _ ≤ _ := Finset.single_le_sum (f := fun c => g ((Equiv.swap b c).trans σ))
        (fun c _ => by dsimp [g,f]; split_ifs <;> first | exact le_rfl | unfold rowWeight; positivity)
        (Finset.mem_erase.mpr ⟨hca,Finset.mem_univ _⟩)
  change _ ≤ (2*(m:ℝ)-1) * ∑ σ, g σ
  rw [Finset.mul_sum]
  calc
    _ ≤ _ := Finset.sum_le_sum (fun σ _ => hrow σ)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [swap_sum_perm, Finset.sum_const, nsmul_eq_mul, hc]

private theorem tilted_score {m : ℕ} (hm : 0 < m) (w : Block m 2 → ℝ)
    (h₀ : ∀ e, 0 ≤ w e) (h₁ : ∀ e, w e ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    let X := fun σ : P m => ∑ e ∈ rowSample σ, w e
    let f := fun σ : P m => rowWeight σ * Real.exp (-t * X σ)
    ((∑ e, w e)/(2*(m:ℝ)-1)) * Real.exp (-2*t) * (∑ σ, f σ) ≤ ∑ σ, X σ * f σ := by
  classical
  dsimp only
  let f := fun σ : P m => rowWeight σ * Real.exp (-t * ∑ h ∈ rowSample σ, w h)
  let d : ℝ := 2*m-1
  have hd : 0 < d := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    dsimp [d]
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun e _ =>
    mul_le_mul_of_nonneg_left (tilted_pair w h₀ h₁ t ht e) (h₀ e)
  change (∑ e, w e * (Real.exp (-2*t) * ∑ σ, f σ)) ≤
    ∑ e, w e * (d * ∑ σ, if e ∈ rowSample σ then f σ else 0) at h
  simp only [← Finset.sum_mul] at h
  have hh : (∑ e, w e * (d * ∑ σ, if e ∈ rowSample σ then f σ else 0)) =
      d * ∑ σ, (∑ e ∈ rowSample σ, w e) * f σ := by
    simp_rw [mul_left_comm (w _) d, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    simp [mul_ite, Finset.sum_mul]
  rw [hh] at h
  change ((∑ e, w e)/d) * Real.exp _ * (∑ σ, f σ) ≤ _
  apply (le_of_mul_le_mul_left ?_ hd)
  convert h using 1
  field_simp

/-- Switching two vertices changes at most two selected edge weights. The
resulting bounded size-bias estimate controls the whole lower Laplace ray. -/
theorem perfect_weight_lower_laplace {m : ℕ} (w : Block m 2 → ℝ)
    (h₀ : ∀ e, 0 ≤ w e) (h₁ : ∀ e, w e ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    let μ := (∑ e, w e)/(2*(m:ℝ)-1)
    (∑ σ : Equiv.Perm (Fin m × Fin 2), rowWeight σ *
      Real.exp (-t * ∑ e ∈ rowSample σ, w e)) ≤ Real.exp (μ/2 * (Real.exp (-2*t)-1)) := by
  classical
  cases m with
  | zero =>
    have he (e : Block 0 2) : False := by
      have : e.val.card ≤ 0 := by simpa using e.val.card_le_univ
      rw [e.property] at this
      omega
    let _ : IsEmpty (Block 0 2) := ⟨he⟩
    have rem (σ : P 0) : rowSample σ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e _ => he e)
    simp [rem, rowWeight, Nat.card_eq_fintype_card]
  | succ n =>
    let X := fun σ : P (n+1) => ∑ e ∈ rowSample σ, w e
    let μ := (∑ e, w e)/(2*((n+1:ℕ):ℝ)-1)
    let L := fun s : ℝ => ∑ σ, rowWeight σ * Real.exp (-s*X σ)
    let J := fun s : ℝ => ∑ σ, X σ * (rowWeight σ * Real.exp (-s*X σ))
    let B := fun s : ℝ => μ/2 * (1-Real.exp (-2*s))
    let H := fun s : ℝ => L s * Real.exp (B s)
    have dL (s : ℝ) : HasDerivAt L (-J s) s := by
      unfold L J
      rw [← Finset.sum_neg_distrib]
      apply HasDerivAt.fun_sum
      intro σ _
      convert ((((hasDerivAt_id' s).neg.mul_const (X σ)).exp).const_mul (rowWeight σ)) using 1
      dsimp
      ring
    have dH (s : ℝ) : HasDerivAt H
        ((μ*Real.exp (-2*s)*L s - J s)*Real.exp (B s)) s := by
      have dB : HasDerivAt B (μ*Real.exp (-2*s)) s := by
        convert (((hasDerivAt_const s (1:ℝ)).sub
          (((hasDerivAt_id' s).const_mul (-2:ℝ)).exp)).const_mul (μ/2)) using 1
        ring
      convert (dL s).mul dB.exp using 1
      ring
    have hH : AntitoneOn H (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · exact (continuous_iff_continuousAt.mpr (fun s => (dH s).continuousAt)).continuousOn
      · exact fun s _ => (dH s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(dH s).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (tilted_score (Nat.succ_pos n) w h₀ h₁ s (interior_subset hs))) (Real.exp_pos _).le
    have h := hH ((show (0:ℝ) ∈ Set.Ici 0 from le_rfl)) ht ht
    have hzero : H 0 = 1 := by simp [H,B,L,row_weight_normalized]
    rw [hzero] at h
    dsimp only
    change L t ≤ Real.exp _
    rw [show μ/2*(Real.exp (-2*t)-1) = -B t by dsimp [B]; ring, Real.exp_neg,
      ← one_div, le_div_iff₀ (Real.exp_pos _)]
    exact h

private theorem lower_markov {m : ℕ} (w : Block m 2 → ℝ)
    (h₀ : ∀ e, 0 ≤ w e) (h₁ : ∀ e, w e ≤ 1) (r t : ℝ) (ht : 0 ≤ t) :
    let μ := (∑ e, w e)/(2*(m:ℝ)-1)
    (∑ σ : P m, if (∑ e ∈ rowSample σ, w e) ≤ r then rowWeight σ else 0) ≤
      Real.exp (t*r + μ/2*(Real.exp (-2*t)-1)) := by
  dsimp only
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (perfect_weight_lower_laplace w h₀ h₁ t ht)
    (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  rw [mul_left_comm, ← Real.exp_add]
  have hn : 0 ≤ rowWeight σ := by unfold rowWeight; positivity
  split_ifs with hs
  · conv_lhs => rw [← mul_one (rowWeight σ)]
    apply mul_le_mul_of_nonneg_left _ hn
    apply Real.one_le_exp_iff.mpr
    linarith only [mul_le_mul_of_nonneg_left hs ht]
  · exact mul_nonneg hn (Real.exp_pos _).le

/-- For relative thresholds in (0,1], optimizing the Laplace parameter gives
a dimension-free lower tail at the scale of the mean. -/
theorem perfect_weight_lower_chernoff {m : ℕ} (w : Block m 2 → ℝ)
    (h₀ : ∀ e, 0 ≤ w e) (h₁ : ∀ e, w e ≤ 1) (q : ℝ) (hq : 0 < q) (hq₁ : q ≤ 1) :
    let μ := (∑ e, w e)/(2*(m:ℝ)-1)
    (∑ σ : Equiv.Perm (Fin m × Fin 2),
      if (∑ e ∈ rowSample σ, w e) ≤ q*μ then rowWeight σ else 0) ≤
      Real.exp (-(μ/2)*(1-q+q*Real.log q)) := by
  let μ := (∑ e, w e)/(2*(m:ℝ)-1)
  have ht : 0 ≤ -Real.log q/2 := by linarith only [Real.log_nonpos hq.le hq₁]
  have h := lower_markov w h₀ h₁ (q*μ) (-Real.log q/2) ht
  dsimp only at h ⊢
  rw [show -2*(-Real.log q/2) = Real.log q by ring, Real.exp_log hq] at h
  apply h.trans_eq
  congr 1
  dsimp [μ]
  ring

end PoissonRoute
