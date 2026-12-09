/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.AsymmetricMass
import all Poisson.AsymmetricMass

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

/-- Exact Laplace profile for three equal edge deficits and one distinguished
residual on a fixed perfect matching. The formula allows signed parameters. -/
theorem eight_perfect_residual_laplace (F : Finset (Block 4 2)) (hF : IsUnorderedPartition F)
    (j : Block 4 2) (hj : j ∈ F) (d : Block 4 2 → ℝ) (c r u : ℝ)
    (hd : ∀ e, d e = if e=j then r else if e ∈ F then c else 0) :
    let a := 1-Real.exp (-u*c)
    let b := 1-Real.exp (-u*r)
    (∑ σ : Equiv.Perm (Fin 4 × Fin 2), rowWeight σ * Real.exp (-u*∑ e ∈ rowSample σ,d e)) =
      1-(3*a+b)/7+(3*a^2+3*a*b)/35-(a^3+3*a^2*b)/105+a^3*b/105 := by
  classical
  let a := 1-Real.exp (-u*c)
  let b := 1-Real.exp (-u*r)
  let K := F.erase j
  let B := fun k : ℕ => (1:ℝ) / ∏ i ∈ Finset.range k,blockProfile 2 4 i
  let act := fun e : Block 4 2 => -(1-Real.exp (-u*d e))
  let f := fun T : Finset (Block 4 2) => inclusionMass rowWeight rowSample T * ∏ e ∈ T,act e
  have hK : j ∉ K := Finset.notMem_erase j F
  have hK' : insert j K = F := Finset.insert_erase hj
  have hkcard : K.card=3 := by
    rw [Finset.card_erase_of_mem hj,unorderedPartition_card (by decide) hF]
  have hsub : K ⊆ F := Finset.erase_subset _ _
  have inc {T : Finset (Block 4 2)} (hT : T ⊆ F) :
      inclusionMass rowWeight rowSample T = B T.card := by
    have hc : pairCompatible blockDisjoint T := fun x hx y hy hxy => hF.1 x (hT hx) y (hT hy) hxy
    simpa only [ite_eq_left hc] using blocks_inclusionMass (by decide : 0 < 2) T
  have af (e) (he : e ∈ K) : act e = -a := by
    obtain ⟨hne,hin⟩ := Finset.mem_erase.mp he
    simp [act,a,hd,hne,hin]
  have aj : act j = -b := by simp [act,b,hd]
  have core (T : Finset (Block 4 2)) (hT : T ⊆ K) :
      (∏ e ∈ T,act e) = (-a)^T.card := by
    calc
      _ = ∏ _e ∈ T,(-a) := Finset.prod_congr rfl fun e he => af e (hT he)
      _ = _ := Finset.prod_const _
  have no_j (T) (hT : T ∈ K.powerset) : f T = B T.card * (-a)^T.card := by
    have ht := Finset.mem_powerset.mp hT
    simp only [f,inc (ht.trans hsub),core T ht]
  have with_j (T) (hT : T ∈ K.powerset) :
      f (insert j T) = B (T.card+1) * (-b * (-a)^T.card) := by
    have ht := Finset.mem_powerset.mp hT
    have hnot : j ∉ T := fun H => hK (ht H)
    have hs : insert j T ⊆ F := Finset.insert_subset hj (ht.trans hsub)
    simp only [f,inc hs,Finset.card_insert_of_notMem hnot,Finset.prod_insert hnot,aj,core T ht]
  have zero (e) (he : e ∉ F) : d e=0 := by
    have hne : e ≠ j := fun h => he (h ▸ hj)
    simp [hd,hne,he]
  change _ = 1-(3*a+b)/7+(3*a^2+3*a*b)/35-(a^3+3*a^2*b)/105+a^3*b/105
  rw [laplace_eq_negative d u F zero, transform_expansion]
  change (∑ T ∈ F.powerset, f T) = _
  rw [← hK', Finset.sum_powerset_insert hK f, Finset.sum_congr rfl no_j,Finset.sum_congr rfl with_j,
    Finset.sum_powerset_apply_card (fun k => B k*(-a)^k),
    Finset.sum_powerset_apply_card (fun k => B (k+1)*(-b*(-a)^k)),hkcard]
  norm_num [B,Finset.sum_range_succ,Finset.prod_range_succ,blockProfile,Nat.choose,nsmul_eq_mul]
  ring

end PoissonRoute
