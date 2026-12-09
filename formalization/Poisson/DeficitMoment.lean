/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.Equipartition

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

private abbrev Edge8 := Block 4 2
private abbrev Perm8 := Equiv.Perm (Fin 4 × Fin 2)

private noncomputable def hit (σ : Perm8) (e : Edge8) : ℝ :=
  if e ∈ rowSample σ then 1 else 0

private theorem one_edge_mass (e : Edge8) : inclusionMass rowWeight rowSample {e} = 1/7 := by
  classical
  have h := blocks_inclusionMass (m := 4) (q := 2) (by decide) {e}
  have hc : pairCompatible blockDisjoint {e} := by
    intro a ha b hb h
    simp only [Finset.mem_singleton] at ha hb
    exact (h (ha.trans hb.symm)).elim
  rw [ite_eq_left hc] at h
  norm_num [blockProfile, Finset.prod_range_succ] at h
  exact h

private theorem two_edge_mass (e f : Edge8) (hef : e ≠ f) :
    inclusionMass rowWeight rowSample {e,f} ≤ 1/35 := by
  classical
  rw [blocks_inclusionMass (m := 4) (q := 2) (by decide)]
  split_ifs
  · norm_num [hef, blockProfile, Finset.prod_range_succ]
  · norm_num

private theorem hit_mean (e : Edge8) :
    (∑ σ : Perm8, rowWeight σ * hit σ e) = 1/7 := by
  rw [← one_edge_mass e]
  unfold inclusionMass hit
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : e ∈ rowSample σ <;> simp [h]

private theorem hits_mass (e f : Edge8) :
    (∑ σ : Perm8, rowWeight σ * (hit σ e * hit σ f)) =
      inclusionMass rowWeight rowSample {e,f} := by
  unfold inclusionMass hit
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : e ∈ rowSample σ <;> by_cases g : f ∈ rowSample σ <;>
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, h, g]

private theorem weighted_hit_sum (σ : Perm8) (d : Edge8 → ℝ) :
    (∑ e ∈ rowSample σ, d e) = ∑ e, hit σ e * d e := by
  classical
  simp only [hit, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  simp

/-- Uniform perfect matching on eight vertices. Single-edge inclusion gives
the mean. Distinct-edge joint inclusion and the diagonal give the second moment. -/
theorem k8_deficit_moments (d : Block 4 2 → ℝ) (h₀ : ∀ e, 0 ≤ d e)
    (h₁ : ∀ e, d e ≤ 1/7) :
    (∑ σ, rowWeight σ * (∑ e ∈ rowSample σ, d e)) = (∑ e, d e)/7 ∧
    (∑ σ, rowWeight σ * (∑ e ∈ rowSample σ, d e)^2) ≤
      ((∑ e, d e)^2+4*(∑ e, d e)/7)/35 := by
  classical
  simp_rw [weighted_hit_sum]
  constructor
  · simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hit_mean]
    rw [← Finset.mul_sum]
    ring
  · let K := fun e f : Edge8 => inclusionMass rowWeight rowSample {e,f} * (d e * d f)
    have per (e f : Edge8) :
        35 * K e f ≤ d e * d f + (if e = f then 4*(d e)/7 else 0) := by
      by_cases h : e = f
      · subst f
        simp only [K, Finset.insert_eq_of_mem (Finset.mem_singleton_self e),one_edge_mass,ite_true]
        nlinarith only [mul_le_mul_of_nonneg_left (h₁ e) (h₀ e)]
      · simp only [K, ite_eq_right h, add_zero]
        nlinarith only [mul_le_mul_of_nonneg_right (two_edge_mass e f h) (mul_nonneg (h₀ e) (h₀ f))]
    have hm (e f : Edge8) :
        (∑ σ : Perm8, rowWeight σ * ((hit σ e * d e) * (hit σ f * d f))) = K e f := by
      dsimp [K]
      rw [← hits_mass, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    have hexp : (∑ σ : Perm8, rowWeight σ * (∑ e, hit σ e * d e)^2) = ∑ e, ∑ f, K e f := by
      have square (σ : Perm8) : (∑ e, hit σ e * d e)^2 =
          ∑ e, ∑ f, (hit σ e * d e) * (hit σ f * d f) := by
        rw [pow_two, Fintype.sum_mul_sum]
      simp_rw [square, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => hm e f
    rw [hexp,le_div_iff₀ (by norm_num : (0:ℝ)<35)]
    calc
      _ = ∑ e, ∑ f, 35*K e f := by rw [mul_comm]; simp_rw [Finset.mul_sum]
      _ ≤ ∑ e, ∑ f, (d e*d f + if e=f then 4*d e/7 else 0) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => per e f
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [← Fintype.sum_mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
        ring

end PoissonRoute
