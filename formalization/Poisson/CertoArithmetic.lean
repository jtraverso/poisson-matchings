/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

namespace PoissonRoute.CertoArithmetic

/-- Real-polynomial reconstruction of the nonlinear Farkas certificate 0e6323ef251fc5f1. -/
theorem profileSecant (s i b₀ b₁ bᵢ : ℝ) (hs : 0 ≤ s) (hi : 0 ≤ i)
    (hfirst : s * (b₀ - b₁) ≤ b₀) (hsecant : b₀ - bᵢ ≤ i * (b₀ - b₁)) :
    (s - i) * b₀ ≤ s * bᵢ := by
  have h₁ := mul_le_mul_of_nonneg_left hfirst hi
  have h₂ := mul_le_mul_of_nonneg_left hsecant hs
  nlinarith only [h₁, h₂]

/-- Real-polynomial reconstruction of the nonlinear Farkas certificate 2d5ee3bb46d4954d. -/
theorem threeClassFailure (n s : ℝ) (hn : 2 ≤ n) (hs : n + 1 ≤ 2 * s) :
    n - 1 ≤ 2 * ((s - 1) * n * n - s * (n - 1) * (n - 1)) := by
  have hp : 0 ≤ 2 * n - 1 := by linarith
  have h := mul_le_mul_of_nonneg_right hs hp
  nlinarith only [h]

/-- Statement and proof emitted by Certo 0.40.0, linear certificate 9c79ae46e7692426. -/
theorem certo_eight_obstruction (b : ℝ)
    (second_factorial_by_partition_count : 12 - 35 * b ≤ 0)
    : (-12/35 : ℚ) + b ≥ 0 := by
  linarith only [second_factorial_by_partition_count]

/-- The unnormalized gap has the exact form used for the K₈ obstruction. -/
theorem eightGap (b : ℝ) (h : 12 ≤ 35 * b) : (4 : ℝ) / 245 ≤ b - (4 / 7 : ℝ) ^ 2 := by
  have hb := certo_eight_obstruction b (by linarith)
  norm_num at hb ⊢
  linarith

/-- Certo 0.40.0 linear certificate 390a0cd67622a239. -/
theorem certo_eight_deficit_margin (D Q : ℝ)
    (deficit_cap : (-99/200 : ℚ) + D ≤ 0)
    (square_chord : (-99/200 : ℚ) * D + Q ≤ 0)
    : (59451954507/941192000000 : ℚ) + (-4240863/47059600 : ℚ) * D + (-254601/3361400 : ℚ) * Q ≥ 0 := by
  linarith only [deficit_cap, square_chord]

/-- The margin is attained at D = 99/200 and Q = D². -/
theorem eightDeficitMargin (D Q : ℝ) (hD : D ≤ 99/200) (hQ : Q ≤ 99/200 * D) :
    (38945493/941192000000 : ℝ) ≤
      (271/112 - 309*D/560) - 28289/12005 * (1-3*D/14 + 9/280*(Q+4*D/7)) := by
  have h := certo_eight_deficit_margin D Q (by norm_num; linarith) (by norm_num; linarith)
  norm_num at h
  linarith only [h]

/-- Certo 0.40.0 linear certificate 3940f138ec151d75. -/
theorem certo_eight_edge_chord (D Q R : ℝ)
    (deficit_cap : (-66/125 : ℚ) + D ≤ 0)
    (square_chord : (-39948244017/25000000000 : ℚ) * D + Q ≤ 0)
    (fourth_chord : (-52663452601378617777537/39062500000000000000000 : ℚ) * D + R ≤ 0)
    : (82026112195399749563817779038451/546875000000000000000000000000000 : ℚ) + (-2417417053/10500000000 : ℚ) * D + (-33597/1000000 : ℚ) * Q + (-3733/32000000 : ℚ) * R ≥ 0 := by
  linarith only [deficit_cap, square_chord, fourth_chord]

/-- The positive endpoint margin for the quadratic and quartic deficit chords. -/
theorem eightEdgeChordMargin (D Q R : ℝ) (hD : D ≤ 66/125)
    (hQ : Q ≤ ((34793/20000)*(66/125))*((34793/20000)*D))
    (hR : R ≤ ((34793/20000)*(66/125))^3*((34793/20000)*D)) :
    (2012804600250436182220961549/546875000000000000000000000000000 : ℝ) ≤
      (23/7-(106/105)*D) - (78393/25000)*(1-((34793/20000)*D)/7+3*Q/280+R/26880) := by
  have h := certo_eight_edge_chord D Q R (by norm_num; linarith only [hD])
    (by norm_num at hQ ⊢; linarith only [hQ]) (by norm_num at hR ⊢; linarith only [hR])
  norm_num at h
  linarith only [h]

end PoissonRoute.CertoArithmetic
