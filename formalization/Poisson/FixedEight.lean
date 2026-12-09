/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.UniformEight
@[expose] public section
open scoped BigOperators
namespace PoissonRoute
set_option maxRecDepth 20000

/-- Powers of two encode the endpoints of an unordered edge. -/
private def edgeMask (e : EdgeCode) : ℕ := 2^e.1+2^e.2

set_option maxHeartbeats 1600000 in
private theorem row_mask : ∀ m ∈ eightOutcomes, (∑ e ∈ m, edgeMask e) = 255 := by decide

private def decodeMask (v : ℕ) : EdgeCode := ((v - 2^v.log2).log2, v.log2)

set_option maxHeartbeats 1600000 in
private theorem decode_edge_mask : ∀ e ∈ eightEdges, decodeMask (edgeMask e) = e := by decide

private theorem edge_mask_unique (e : EdgeCode) (he : e ∈ eightEdges)
    (f : EdgeCode) (hf : f ∈ eightEdges) (h : edgeMask e = edgeMask f) : e = f := by
  rw [← decode_edge_mask e he, ← decode_edge_mask f hf, h]

/-- Three common edges would leave two fourth edges with the same endpoint mask. -/
private theorem shared_three_impossible (f m : Finset EdgeCode)
    (hf : f ∈ eightOutcomes) (hm : m ∈ eightOutcomes) : (f ∩ m).card ≠ 3 := by
  intro hh
  let S := f ∩ m
  have sf : S ⊆ f := Finset.inter_subset_left
  have sm : S ⊆ m := Finset.inter_subset_right
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show (f \ S).card = 1 by
    rw [Finset.card_sdiff_of_subset sf, eight_sizes f hf, show S.card = 3 from hh])
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show (m \ S).card = 1 by
    rw [Finset.card_sdiff_of_subset sm, eight_sizes m hm, show S.card = 3 from hh])
  have hif : i ∈ f \ S := by simp [hi]
  have hjm : j ∈ m \ S := by simp [hj]
  have a := Finset.sum_sdiff sf (f := edgeMask)
  have b := Finset.sum_sdiff sm (f := edgeMask)
  simp only [hi,hj,row_mask _ hf,row_mask _ hm,Finset.sum_singleton] at a b
  have h := edge_mask_unique i (Finset.mem_biUnion.mpr ⟨f,hf,(Finset.mem_sdiff.mp hif).1⟩)
    j (Finset.mem_biUnion.mpr ⟨m,hm,(Finset.mem_sdiff.mp hjm).1⟩) (by omega)
  subst j
  exact (Finset.mem_sdiff.mp hif).2 (Finset.mem_inter.mpr
    ⟨(Finset.mem_sdiff.mp hif).1,(Finset.mem_sdiff.mp hjm).1⟩)

private theorem first_count (m : Finset EdgeCode) (hm : m ∈ eightOutcomes) :
    (∑ f ∈ eightOutcomes, (f ∩ m).card) = 60 := by
  calc
    _ = ∑ f ∈ eightOutcomes, ∑ e ∈ m, (if e ∈ f then 1 else 0) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter, Finset.inter_comm]
    _ = ∑ e ∈ m, (eightOutcomes.filter (fun f => e ∈ f)).card := by
      rw [Finset.sum_comm]
      simp
    _ = ∑ _e ∈ m, 15 := by
      exact Finset.sum_congr rfl fun e he =>
        eight_edge_rows e (Finset.mem_biUnion.mpr ⟨m,hm,he⟩)
    _ = 60 := by rw [Finset.sum_const, eight_sizes _ hm]; decide

private theorem eight_hit_polynomial (m : Finset EdgeCode) (hm : m ∈ eightOutcomes) (t : ℝ) :
    (∑ f ∈ eightOutcomes, t^((f ∩ m).card)) = 60+32*t+12*t^2+t^4 := by
  classical
  let u := t-1
  have formula (f) (hf : f ∈ eightOutcomes) :
      t^((f ∩ m).card) =
      1 + ↑((f ∩ m).card) * u + ↑(((f ∩ m).card).choose 2)*u^2 +
          (if f = m then 4*u^3+u^4 else 0) := by
    have hfm : (f ∩ m).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans (eight_sizes _ hf).le
    by_cases h : f = m
    · subst f
      simp [eight_sizes m hm, u, Nat.choose]
      ring
    · have hfour : (f ∩ m).card ≠ 4 := by
        intro hx
        have hfe := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (show f.card ≤ (f ∩ m).card by rw [eight_sizes f hf, hx])
        have hme := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (show m.card ≤ (f ∩ m).card by rw [eight_sizes m hm, hx])
        exact h (hfe.symm.trans hme)
      have hthree := shared_three_impossible f m hf hm
      generalize (f ∩ m).card = k at *
      have hk : k ≤ 2 := by omega
      interval_cases k <;> norm_num [h,Nat.choose,u]
      ring
  rw [Finset.sum_congr rfl formula]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', hm,
    ite_true, Finset.sum_const, nsmul_eq_mul, mul_one, eight_card]
  have hfir : (∑ f ∈ eightOutcomes, ((f ∩ m).card : ℝ)) = 60 := by exact_mod_cast first_count m hm
  have hsec : (∑ f ∈ eightOutcomes, (((f ∩ m).card).choose 2 : ℝ)) = 18 := by exact_mod_cast eight_second_rows m hm
  rw [hfir,hsec]
  dsimp [u]
  ring

/-- Exact minimax transform for all real bases t. The biased law and the test
matching may depend on t. The same uniform law attains equality at every test. -/
theorem k8_hit_transform_minimax (t : ℝ) :
    (∀ w : Finset EdgeCode → ℝ, (∀ m ∈ eightPartials, 0 ≤ w m) →
      (∑ m ∈ eightPartials, w m = 1) →
      (∑ m ∈ eightPartials, w m * (m.card:ℝ) = 4) →
      ∃ f ∈ eightOutcomes,
        (60+32*t+12*t^2+t^4)/105 ≤
          ∑ m ∈ eightPartials, w m * t^((f ∩ m).card)) ∧
      (∀ f ∈ eightOutcomes,
        (∑ m ∈ eightPartials, uniformEight m * t^((f ∩ m).card)) =
          (60+32*t+12*t^2+t^4)/105) := by
  classical
  let P := 60+32*t+12*t^2+t^4
  have hrow (m : Finset EdgeCode) (hm : m ∈ eightOutcomes) :
      (∑ f ∈ eightOutcomes, t ^ ((f ∩ m).card)) = P := eight_hit_polynomial m hm t
  constructor
  · intro w hw hn hm
    have reduce := mass_four_reduce w hw hn hm
    have hz := reduce (fun _ => 1)
    simp only [mul_one, hn] at hz
    let X := fun f : Finset EdgeCode => ∑ m ∈ eightPartials, w m * t^((f ∩ m).card)
    have hsum : ∑ f ∈ eightOutcomes, X f = P := by
      calc
        _ = ∑ f ∈ eightOutcomes, ∑ m ∈ eightOutcomes, w m * t^((f ∩ m).card) :=
          Finset.sum_congr rfl fun f _ => reduce (fun m => t^((f ∩ m).card))
        _ = ∑ m ∈ eightOutcomes, w m * ∑ f ∈ eightOutcomes, t^((f ∩ m).card) := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
        _ = ∑ m ∈ eightOutcomes, w m * P :=
          Finset.sum_congr rfl fun m hm' => by rw [hrow m hm']
        _ = _ := by rw [← Finset.sum_mul,← hz,one_mul]
    change ∃ f ∈ eightOutcomes, P/105 ≤ X f
    by_contra! h
    have hne : eightOutcomes.Nonempty := Finset.card_pos.mp (by rw [eight_card]; decide)
    obtain ⟨f, hf⟩ := hne
    have hlt := Finset.sum_lt_sum (fun m hm' => (h m hm').le) ⟨f,hf,h f hf⟩
    have hc : ∑ _m ∈ eightOutcomes, P/105 = P := by
      rw [Finset.sum_const, eight_card, nsmul_eq_mul]
      push_cast
      ring
    rw [hc,hsum] at hlt
    exact (lt_irrefl P) hlt
  · intro f hf
    obtain ⟨hw,hn,_,hm⟩ := uniformEight_attains
    rw [mass_four_reduce uniformEight hw hn hm (fun m => t^((f ∩ m).card))]
    calc
      _ = ∑ m ∈ eightOutcomes, (1/105 : ℝ)*t^((m ∩ f).card) :=
        Finset.sum_congr rfl fun m hm' => by rw [uniformEight, ite_eq_left hm', Finset.inter_comm]
      _ = _ := by rw [← Finset.mul_sum, hrow f hf]; dsimp [P]; ring

/-- The test activity u=1 has an exact minimax value and strictly exceeds
the Poisson benchmark exp(4/7) at uniform marginals. -/
theorem k8_doubling_minimax :
    Real.exp (4/7) < (188/105 : ℝ) ∧
    (∀ w : Finset EdgeCode → ℝ, (∀ m ∈ eightPartials, 0 ≤ w m) →
      (∑ m ∈ eightPartials, w m = 1) →
      (∑ m ∈ eightPartials, w m * (m.card:ℝ) = 4) →
      ∃ f ∈ eightOutcomes, (188/105 : ℝ) ≤
        ∑ m ∈ eightPartials, w m * 2^((f ∩ m).card)) ∧
    (∀ f ∈ eightOutcomes, (∑ m ∈ eightPartials, uniformEight m * 2^((f ∩ m).card)) =
      (188/105 : ℝ)) := by
  constructor
  · have he := Real.exp_bound' (x := 4/7) (by norm_num) (by norm_num) (n := 6) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    linarith
  · convert k8_hit_transform_minimax 2 using 1 <;> norm_num

end PoissonRoute
