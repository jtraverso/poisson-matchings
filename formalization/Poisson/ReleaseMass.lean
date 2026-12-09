/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.K8Coverage

@[expose] public section
open scoped BigOperators
namespace PoissonRoute
set_option maxRecDepth 24000

private def complementaryTests : Finset (Finset EdgeCode) :=
  eightOutcomes.filter fun f => Disjoint f standardEight.toFinset

/-- In a complementary perfect matching, the partners of vertices 0 and 1
belong to the same standard pair exactly in the two-four-cycle orbit. -/
private def twoSquares (f : Finset EdgeCode) : Bool :=
  ((f.filter fun e => e.1 < 2).image fun e => e.2 / 2).card == 1

private def shortTests := complementaryTests.filter fun f => twoSquares f
private def longTests := complementaryTests.filter fun f => !(twoSquares f)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem orbit_sizes : shortTests.card = 12 ∧ longTests.card = 48 := by decide +kernel

set_option maxHeartbeats 0

private def rowChecks (f : PairCode) : Bool :=
  decide <| ∀ m ∈ f.toFinset.powerset, 525+537*(m \ standardEight.toFinset).card ≤
    27 * (∑ t ∈ longTests, 2^((t ∩ m).card)) + ∑ t ∈ shortTests, 4^((t ∩ m).card)
private def chunk (k : ℕ) := (allEight.drop (15*k)).take 15

/-- Seven separate kernel checks keep intermediate reductions small. -/
private theorem checked_chunk (k : Fin 7) : (chunk k).all rowChecks = true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

private theorem exterior_rows : ∀ m ∈ eightPartials,
    525 + 537 * (m \ standardEight.toFinset).card ≤
      27 * (∑ f ∈ longTests, 2^((f ∩ m).card)) +
        ∑ f ∈ shortTests, 4^((f ∩ m).card)  := by
  intro m hm
  obtain ⟨f,hf,hmf⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
  have cover : (List.finRange 7).flatMap (fun k : Fin 7 => chunk k) = allEight := by decide +kernel
  have hflat : r ∈ (List.finRange 7).flatMap (fun k : Fin 7 => chunk k) := by rw [cover]; exact hr
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hflat
  exact (of_decide_eq_true (List.all_eq_true.mp (checked_chunk k) r hk)) m hmf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbit_incidences : ∀ e ∈ eightEdges,
    (longTests.filter (fun f => e ∈ f)).card = (if e ∈ standardEight.toFinset then 0 else 8) ∧
    (shortTests.filter (fun f => e ∈ f)).card = (if e ∈ standardEight.toFinset then 0 else 2) := by decide +kernel

private theorem orbit_linear (T : Finset (Finset EdgeCode)) (a : ℕ)
    (hc : ∀ e ∈ eightEdges, (T.filter (fun f => e ∈ f)).card =
      if e ∈ standardEight.toFinset then 0 else a)
    (m : Finset EdgeCode) (hm : IsEightMatching m) :
    (∑ f ∈ T, (f ∩ m).card) = a*(m \ standardEight.toFinset).card := by
  classical
  calc
    _ = ∑ f ∈ T, ∑ e ∈ m, if e ∈ f then 1 else 0 := by
      refine Finset.sum_congr rfl fun f _ => ?_
      simp [Finset.inter_comm]
    _ = ∑ e ∈ m, if e ∈ standardEight.toFinset then 0 else a := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e he => by
        exact (Finset.card_filter (fun f => e ∈ f) T).symm.trans (hc e ((eight_edge_iff e).mpr (hm.1 e he)))
    _ = _ := by
      simp [Finset.sum_ite, Finset.sdiff_eq_filter, Nat.mul_comm]

private theorem score_chord (u k x : ℝ) (hx : 0 ≤ x) (hc : x ≤ 4/7)
    (he : Real.exp (u*(4/7)) ≤ 1+(4/7)*k) : Real.exp (u*x) ≤ 1+k*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (u*(4/7)))
    (show 0 ≤ 1-7/4*x by linarith) (show 0 ≤ 7/4*x by positivity)
    (show 1-7/4*x+7/4*x=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
  rw [show 7/4*x*(u*(4/7)) = u*x by ring] at h
  linarith only [h,mul_le_mul_of_nonneg_left he (show 0 ≤ 7/4*x by positivity)]

private theorem two_endpoints : Real.exp (1*(4/7:ℝ)) ≤ 1+(4/7)*(13489/10000) ∧
    Real.exp (3*(4/7:ℝ)) ≤ 1+(4/7)*(79674/10000) := by
  have h := Real.exp_bound' (x := (4/7 : ℝ)) (n := 10) (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have he : Real.exp (4/7) ≤ 17708/10000 := by linarith only [h]
  refine ⟨by linarith only [he], ?_⟩
  rw [show 3*(4/7:ℝ) = (3:ℕ)*(4/7) by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le he 3).trans (by norm_num)

private theorem test_orbit_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset EdgeCode) (T : Finset (Finset EdgeCode)) (a : ℕ) (u k : ℝ)
    (hl : ∀ i, (∑ f ∈ T, (f ∩ M i).card) = a*(M i \ standardEight.toFinset).card)
    (ht : ∀ f ∈ T, (∑ i, w i*(1+u)^((f ∩ M i).card)) ≤
       1+k*(∑ i, w i*((f ∩ M i).card:ℝ))) :
    (∑ i, w i * ∑ f ∈ T, (1+u)^((f ∩ M i).card)) ≤
      T.card + k*a*∑ i, w i*((M i \ standardEight.toFinset).card:ℝ) := by
  classical
  have hh := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_comm (s:=T)] at hh
  simp only [← Finset.mul_sum] at hh
  have hh' (i : Ω) : (∑ f ∈ T, ((f ∩ M i).card:ℝ)) =
      (a:ℝ)*((M i \ standardEight.toFinset).card:ℝ) := by exact_mod_cast hl i
  simp_rw [hh', show ∀ i, w i*((a:ℝ)*((M i \ standardEight.toFinset).card:ℝ)) =
    (a:ℝ)*(w i*((M i \ standardEight.toFinset).card:ℝ)) by intro i; ring] at hh
  simpa only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, mul_assoc] using hh

/-- A law satisfying the two positive perfect-test activities 1 and 3 has
at most 652500/191419 expected edges off the standard perfect matching.
Vertex labels can be chosen so the distinguished perfect matching is standard. -/
theorem eight_capped_off_perfect_mass {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset EdgeCode) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hm : ∀ i, IsEightMatching (M i))
    (hcap : ∀ e ∈ eightEdges, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (ht : ∀ f ∈ eightOutcomes, ∀ u : ℝ, u = 1 ∨ u = 3 →
      (∑ i, w i*(1+u)^((f ∩ M i).card)) ≤ Real.exp (u*∑ i, w i*((f ∩ M i).card:ℝ))) :
    (∑ i, w i*((M i \ ([(0,1),(2,3),(4,5),(6,7)] : PairCode).toFinset).card:ℝ)) ≤ 652500/191419 := by
  classical
  have bound (f : Finset EdgeCode) (hf : f ∈ eightOutcomes) (u k : ℝ)
      (hu : u = 1 ∨ u = 3) (he : Real.exp (u*(4/7)) ≤ 1+(4/7)*k) :
      (∑ i, w i*(1+u)^((f ∩ M i).card)) ≤ 1+k*(∑ i,w i*((f ∩ M i).card:ℝ)) := by
    apply (ht f hf u hu).trans
    apply score_chord _ _ _ (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)) _ he
    calc
      _ = ∑ e ∈ f, ∑ i, if e ∈ M i then w i else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [←Finset.sum_filter]
        simp [Finset.filter_mem_eq_inter,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ _ ∈ f, (1/7:ℝ) := Finset.sum_le_sum fun e h => hcap e (show e ∈ eightOutcomes.biUnion id from Finset.mem_biUnion.mpr ⟨f,hf,h⟩)
      _ = _ := by norm_num [eight_sizes f hf]
  have long := test_orbit_bound w M longTests 8 1 (13489/10000)
    (fun i => orbit_linear longTests 8 (fun e h => (orbit_incidences e h).1) _ (hm i))
    (fun f h => bound f (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1 _ _ (Or.inl rfl) two_endpoints.1)
  have short := test_orbit_bound w M shortTests 2 3 (79674/10000)
    (fun i => orbit_linear shortTests 2 (fun e h => (orbit_incidences e h).2) _ (hm i))
    (fun f h => bound f (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1 _ _ (Or.inr rfl) two_endpoints.2)
  rw [orbit_sizes.1] at short
  rw [orbit_sizes.2] at long
  norm_num only [Nat.cast_ofNat,one_add_one_eq_two,show (1+3:ℝ)=4 by norm_num] at long short
  have row (i : Ω) : 525 + 537*((M i \ standardEight.toFinset).card:ℝ) ≤
      27*(∑ f ∈ longTests, (2:ℝ)^((f ∩ M i).card))+
        ∑ f ∈ shortTests, (4:ℝ)^((f ∩ M i).card) := by
    exact_mod_cast exterior_rows (M i) ((k8_partial_iff_matching _).mpr (hm i))
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (row i) (hw i)
  simp only [mul_add, Finset.sum_add_distrib, ←Finset.sum_mul, hn, one_mul] at h
  simp_rw [show ∀ i, w i*(537*((M i \ standardEight.toFinset).card:ℝ)) =
    537*(w i*((M i \ standardEight.toFinset).card:ℝ)) by intro i; ring,
    show ∀ i, w i*(27*(∑ f ∈ longTests,(2:ℝ)^((f ∩ M i).card))) =
      27*(w i*(∑ f ∈ longTests,(2:ℝ)^((f ∩ M i).card))) by intro i; ring, ←Finset.mul_sum] at h
  change (∑ i, w i*((M i \ standardEight.toFinset).card:ℝ)) ≤ 652500/191419
  linarith only [h,long,short]


end PoissonRoute
