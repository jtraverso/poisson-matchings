/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.PerfectMeans

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

private abbrev V (m : ℕ) := Fin m × Fin 2

private theorem degree_of_vertex_sum {m : ℕ} (v : V m) (b : V m → ℝ) :
    (∑ e : Block m 2, if v ∈ e.val then ∑ u ∈ e.val, b u else 0) =
      (2*(m:ℝ)-2)*b v + ∑ u,b u := by
  classical
  have hh : (∑ u ∈ (Finset.univ.erase v), (b v + b u)) =
      ∑ e ∈ (Finset.univ.filter fun e : Block m 2 => v ∈ e.val), ∑ u ∈ e.val, b u := by
    apply Finset.sum_bij (fun u hu => (⟨{v,u}, by
      have hn : v ≠ u := (Finset.mem_erase.mp hu).1.symm
      simp [hn]⟩ : Block m 2))
    · intro u hu
      simp
    · intro u hu t ht he
      have hv : u ≠ v := (Finset.mem_erase.mp hu).1
      have hh : ({v,u} : Finset (V m)) = {v,t} := congrArg Subtype.val he
      have h : u ∈ ({v,t} : Finset (V m)) := hh ▸ (by simp : u ∈ ({v,u} : Finset (V m)))
      simpa [hv] using h
    · intro e he
      have hv : v ∈ e.val := (Finset.mem_filter.mp he).2
      obtain ⟨u,t,hut,eqv⟩ := Finset.card_eq_two.mp e.property
      rw [eqv] at hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨t, by simp [hut.symm], Subtype.ext eqv.symm⟩
      · exact ⟨u, by simp [hut], Subtype.ext ((Finset.pair_comm _ _).trans eqv.symm)⟩
    · intro u hu
      have hn : v ≠ u := (Finset.mem_erase.mp hu).1.symm
      simp [hn]
  rw [← Finset.sum_filter, ← hh, Finset.sum_add_distrib]
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin, nsmul_eq_mul]
  have hm : 1 ≤ m*2 := by have := v.1.isLt; omega
  rw [Nat.cast_sub hm]
  push_cast
  have hs := Finset.sum_erase_add (s := Finset.univ) b (Finset.mem_univ v)
  linarith only [hs]

private theorem total_degree {m : ℕ} (p : Block m 2 → ℝ) :
    (∑ v, ∑ e : Block m 2, if v ∈ e.val then p e else 0) = 2*∑ e,p e := by
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter]
  simp [e.property,nsmul_eq_mul]

private theorem degree_orthogonal {m : ℕ} (r : Block m 2 → ℝ)
    (hD : ∀ v, (∑ e : Block m 2, if v ∈ e.val then r e else 0)=0)
    (b : V m → ℝ) : (∑ e, r e * ∑ v ∈ e.val, b v) = 0 := by
  classical
  have h (e : Block m 2) : r e * (∑ v ∈ e.val, b v) =
      ∑ v, (if v ∈ e.val then r e else 0)*b v := by
    rw [Finset.mul_sum]
    simp [ite_mul]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,hD,zero_mul,Finset.sum_const_zero]

/-- The variance of perfect-matching scores is the squared distance to additive
edge weights, up to an explicit factor. Weighted degrees give a minimizing
potential; the second conclusion is its Pythagorean identity for every competitor. -/
theorem perfect_weight_variance_projection {m : ℕ} (hm : 2 ≤ m) (p : Block m 2 → ℝ) :
    let μ := (∑ e, p e)/(2*(m:ℝ)-1)
    let b := fun v : Fin m × Fin 2 =>
      ((∑ e : Block m 2, if v ∈ e.val then p e else 0)-μ)/(2*(m:ℝ)-2)
    let r := fun e : Block m 2 => p e - ∑ v ∈ e.val, b v
    (∑ σ, rowWeight σ*((∑ e ∈ rowSample σ, p e)-μ)^2) =
      ((2*(m:ℝ)-2)/((2*m-1)*(2*m-3)))*∑ e,r e^2 ∧
    ∀ a : (Fin m × Fin 2) → ℝ, (∑ e : Block m 2, (p e - ∑ v ∈ e.val, a v)^2) =
      (∑ e,r e^2) + ∑ e : Block m 2, (∑ v ∈ e.val, (b v-a v))^2 := by
  classical
  let D := fun v : V m => ∑ e : Block m 2, if v ∈ e.val then p e else 0
  let μ := (∑ e, p e)/(2*(m:ℝ)-1)
  let C := 2*(m:ℝ)-2
  let b := fun v : V m => (D v - μ)/C
  let r := fun e : Block m 2 => p e - ∑ v ∈ e.val, b v
  change (∑ σ, rowWeight σ*((∑ e ∈ rowSample σ, p e)-μ)^2) =
      _*(∑ e,r e^2) ∧ ∀ a : V m → ℝ, (∑ e : Block m 2, (p e - ∑ v ∈ e.val, a v)^2) = (∑ e,r e^2) + ∑ e : Block m 2, (∑ v ∈ e.val, (b v-a v))^2
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hc : C ≠ 0 := by dsimp [C]; linarith
  have ha : 2*(m:ℝ)-1 ≠ 0 := by linarith
  have hb : (∑ v,b v) = μ := by
    simp only [b, ← Finset.sum_div, Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,D,total_degree]
    push_cast
    apply (div_eq_iff hc).mpr
    unfold μ C
    field_simp [ha]
    ring
  have hr (v : V m) : (∑ e : Block m 2, if v ∈ e.val then r e else 0) = 0 := by
    have id (e : Block m 2) : (if v ∈ e.val then r e else 0) =
        (if v ∈ e.val then p e else 0)-(if v ∈ e.val then ∑ u ∈ e.val,b u else 0) := by
      by_cases he : v ∈ e.val <;> simp [he,r]
    simp_rw [id,Finset.sum_sub_distrib,degree_of_vertex_sum,hb]
    change D v - (C*((D v-μ)/C)+μ) = 0
    field_simp
    ring
  constructor
  · have hscore (σ : Equiv.Perm (V m)) :
        (∑ e ∈ rowSample σ, r e) = (∑ e ∈ rowSample σ, p e)-μ := by
      have hF := rowSample_partition (q:=2) σ
      have hd : ((rowSample σ : Finset (Block m 2)) : Set (Block m 2)).PairwiseDisjoint Subtype.val := hF.1
      simp only [r, Finset.sum_sub_distrib, ← Finset.sum_biUnion hd, hF.2, hb]
    simpa only [hscore] using zero_degree_perfect_weight_isometry hm r hr
  · intro a
    let t := fun e : Block m 2 => ∑ v ∈ e.val, (b v - a v)
    have he (e : Block m 2) : (p e-∑ v ∈ e.val, a v)^2 =
        r e^2 + 2*(r e*t e) + t e ^ 2 := by
      dsimp [r,t]; rw [Finset.sum_sub_distrib]; ring
    simp only [he,Finset.sum_add_distrib, ← Finset.mul_sum]
    have horth : (∑ e,r e*t e) = 0 := degree_orthogonal r hr (fun v => b v-a v)
    rw [horth]; ring

/-- Two marked edges at the same vertex give an exact obstruction for uniform
stability of perfect scores. Their scores lie in a radius-one-half interval
and their optimal vertex-potential approximation has error one third. -/
theorem eight_perfect_weight_stability_obstruction :
    ∃ p : Block 4 2 → ℝ,
      (∀ F : Finset (Block 4 2), IsUnorderedPartition F → |(∑ e ∈ F,p e)-1/2| ≤ 1/2) ∧
      (∃ b : (Fin 4 × Fin 2) → ℝ, ∀ e : Block 4 2, |p e-∑ v ∈ e.val,b v| ≤ 1/3) ∧
      ∀ (a : (Fin 4 × Fin 2) → ℝ) (δ : ℝ),
        (∀ e : Block 4 2, |p e-∑ v ∈ e.val,a v| ≤ δ) → 1/3 ≤ δ := by
  classical
  let o : V 4 := (0,0)
  let a : V 4 := (0,1)
  let b : V 4 := (1,0)
  let c : V 4 := (1,1)
  let d : V 4 := (2,0)
  let mark := fun e : Block 4 2 => o ∈ e.val ∧ (a ∈ e.val ∨ b ∈ e.val)
  let p := fun e : Block 4 2 => if mark e then (1:ℝ) else 0
  refine ⟨p, ?_, ?_, ?_⟩
  · intro F hF
    have hcard : (F.filter mark).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra h
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      exact Finset.disjoint_left.mp (hF.1 x hx'.1 y hy'.1 h) hx'.2.1 hy'.2.1
    have h1 : (((F.filter mark).card:ℕ):ℝ) ≤ 1 := by exact_mod_cast hcard
    have hp : (∑ e ∈ F,p e) = ((F.filter mark).card:ℝ) := Finset.sum_boole mark F
    rw [hp]
    exact abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α:=ℝ) (F.filter mark).card],
      by linarith only [h1]⟩
  · refine ⟨fun v => if v=o then 1/2 else if v=a ∨ v=b then 1/6 else -1/6, ?_⟩
    intro e
    obtain ⟨x,y,hxy,h⟩ := Finset.card_eq_two.mp e.property
    have h₁ : o ≠ a := by decide
    have h₂ : o ≠ b := by decide
    simp only [p,mark,h, Finset.mem_insert, Finset.mem_singleton,Finset.sum_pair hxy]
    split_ifs <;> try norm_num <;> grind
  · intro g δ h
    let pair := fun (x y : V 4) (hn : x ≠ y) => (⟨{x,y}, by simp [hn]⟩ : Block 4 2)
    have H (x y : V 4) (hn : x ≠ y) :
        |(if (o=x ∨ o=y) ∧ ((a=x ∨ a=y) ∨ b=x ∨ b=y) then (1:ℝ) else 0) -
        (g x+g y)| ≤ δ := by
      simpa only [pair,p,mark,Finset.mem_insert,Finset.mem_singleton,Finset.sum_pair hn] using h (pair x y hn)
    have oa := abs_le.mp (H o a (by decide))
    have ob := abs_le.mp (H o b (by decide))
    have cd := abs_le.mp (H c d (by decide))
    have ab := abs_le.mp (H a b (by decide))
    have oc := abs_le.mp (H o c (by decide))
    have od := abs_le.mp (H o d (by decide))
    norm_num [o,a,b,c,d] at oa ob cd ab oc od
    linarith only [oa.2,ob.2,cd.2,ab.1,oc.1,od.1]

end PoissonRoute
