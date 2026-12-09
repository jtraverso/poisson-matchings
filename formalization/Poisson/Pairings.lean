/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Mathlib

@[expose] public section
namespace PoissonRoute

/-- Ordered encodings with the least remaining vertex paired first. -/
def partners : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | b :: bs => (b, bs) :: (partners bs).map (fun t => (t.1, b :: t.2))

abbrev EdgeCode := ℕ × ℕ
abbrev PairCode := List EdgeCode

/-- At each step expose the partner of the first unused vertex.
    The fuel is the number of pairs still to expose. -/
def pairings : ℕ → List ℕ → List PairCode
  | 0, v => if v.isEmpty then [[]] else []
  | _ + 1, [] => []
  | k + 1, a :: v => (partners v).flatMap (fun t =>
      (pairings k t.2).map (fun tail => (a,t.1) :: tail))

def allEight : List PairCode := pairings 4 (List.range 8)
def hits (f m : PairCode) : ℕ := (f.filter (fun e => e ∈ m)).length
def factorialTwo (x : ℕ) : ℕ := x * (x-1)

/-- Check a representative row of the pair-intersection matrix in the kernel. -/
def standardEight : PairCode := [(0,1),(2,3),(4,5),(6,7)]

set_option maxRecDepth 16000 in
theorem card_pairings_eight : allEight.length = 105 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem standard_eight_second_total :
    ((allEight.map (fun f => factorialTwo (hits f standardEight))).sum) = 36 := by decide

theorem averaged_obstruction_eight {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hd : 4 / 245 ≤ ∑ i, d i) : ∃ i, 0 < d i := by
  by_contra! h
  have hsum : ∑ i, d i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
  linarith

theorem average_gap_eight : (12 / 35 : ℝ) - (4 / 7)^2 = 4 / 245 := by norm_num

end PoissonRoute
