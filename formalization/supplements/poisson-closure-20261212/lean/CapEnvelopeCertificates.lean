module
public import CapEnvelopeModels

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UnifiedPSD.PoissonNumericalAuxiliary
open UnifiedPSD.PoissonNumerical

theorem cap_exp_0 :
    (53410071021097297383849 / 50000000000000000000000 : ℝ) ≤ Real.exp (4433608613732281 / 67200000000000000 : ℝ) ∧ Real.exp (4433608613732281 / 67200000000000000 : ℝ) ≤ (1068201420421945947676981 / 1000000000000000000000000 : ℝ) := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem cap_exp_1 :
    (1068201420421946170218943 / 1000000000000000000000000 : ℝ) ≤ Real.exp (295573907582153 / 4480000000000000 : ℝ) ∧ Real.exp (295573907582153 / 4480000000000000 : ℝ) ≤ (16690647194092908909671 / 15625000000000000000000 : ℝ) := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem cap_exp_2 :
    (1068203508920978706243659 / 1000000000000000000000000 : ℝ) ≤ Real.exp (221687 / 3360000 : ℝ) ∧ Real.exp (221687 / 3360000 : ℝ) ≤ (53410175446048935312183 / 50000000000000000000000 : ℝ) := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem cap_exp_3 :
    (72538506815540628042727 / 40000000000000000000000 : ℝ) ≤ Real.exp (25 / 42 : ℝ) ∧ Real.exp (25 / 42 : ℝ) ≤ (113341416899282231316761 / 62500000000000000000000 : ℝ) := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem cap_exp_4 :
    (193714340039118764860723 / 100000000000000000000000 : ℝ) ≤ Real.exp (44433608613732281 / 67200000000000000 : ℝ) ∧ Real.exp (44433608613732281 / 67200000000000000 : ℝ) ≤ (1937143400391187648607231 / 1000000000000000000000000 : ℝ) := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem cap_exp_5 :
    (484285850097797013044693 / 250000000000000000000000 : ℝ) ≤ Real.exp (8886721722746459 / 13440000000000000 : ℝ) ∧ Real.exp (8886721722746459 / 13440000000000000 : ℝ) ≤ (1937143400391188052178773 / 1000000000000000000000000 : ℝ) := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem cap_exp_6 :
    (1937147187806220698789691 / 1000000000000000000000000 : ℝ) ≤ Real.exp (2221687 / 3360000 : ℝ) ∧ Real.exp (2221687 / 3360000 : ℝ) ≤ (484286796951555174697423 / 250000000000000000000000 : ℝ) := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem cap_exp_7 :
    (2442097113356743083292281 / 1000000000000000000000000 : ℝ) ≤ Real.exp (25 / 28 : ℝ) ∧ Real.exp (25 / 28 : ℝ) ≤ (1221048556678371541646141 / 500000000000000000000000 : ℝ) := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem cap_exp_8 :
    (1304325802648003454481261 / 500000000000000000000000 : ℝ) ≤ Real.exp (9204801230533183 / 9600000000000000 : ℝ) ∧ Real.exp (9204801230533183 / 9600000000000000 : ℝ) ≤ (2608651605296006908962523 / 1000000000000000000000000 : ℝ) := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem cap_exp_9 :
    (1304325802648003726215803 / 500000000000000000000000 : ℝ) ≤ Real.exp (613653415368879 / 640000000000000 : ℝ) ∧ Real.exp (613653415368879 / 640000000000000 : ℝ) ≤ (2608651605296007452431607 / 1000000000000000000000000 : ℝ) := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem cap_exp_10 :
    (2608656705613466057008219 / 1000000000000000000000000 : ℝ) ≤ Real.exp (460241 / 480000 : ℝ) ∧ Real.exp (460241 / 480000 : ℝ) ≤ (130432835280673302850411 / 50000000000000000000000 : ℝ) := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem cap_exp_11 :
    (131545874275705853653719 / 40000000000000000000000 : ℝ) ≤ Real.exp (25 / 21 : ℝ) ∧ Real.exp (25 / 21 : ℝ) ≤ (12846276784736899770871 / 3906250000000000000000 : ℝ) := by
  apply exp_square_enclosure (n := 26) (by norm_num) (by norm_num) (by decide)
  · norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  · norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]

theorem cap_lower_certificate : capGap capRootLower < 0 := by
  have h0 := cap_exp_0
  have h4 := cap_exp_4
  have h8 := cap_exp_8
  have h3 := cap_exp_3
  have h7 := cap_exp_7
  have h11 := cap_exp_11
  norm_num [capGap,capAffine,capEnvelope,capRootLower,capRootUpper] at ⊢
  linarith only [h0.1,h4.1,h8.1,h3.1,h7.1,h11.1]

theorem cap_upper_certificate : 0 < capGap capRootUpper := by
  have h1 := cap_exp_1
  have h5 := cap_exp_5
  have h9 := cap_exp_9
  have h3 := cap_exp_3
  have h7 := cap_exp_7
  have h11 := cap_exp_11
  norm_num [capGap,capAffine,capEnvelope,capRootLower,capRootUpper] at ⊢
  linarith only [h1.2,h5.2,h9.2,h3.2,h7.2,h11.2]

theorem cap_margin_certificate : (4/10^7 : ℝ) < capGap (3460241/10^6) := by
  have h2 := cap_exp_2
  have h6 := cap_exp_6
  have h10 := cap_exp_10
  have h3 := cap_exp_3
  have h7 := cap_exp_7
  have h11 := cap_exp_11
  norm_num [capGap,capAffine,capEnvelope,capRootLower,capRootUpper] at ⊢
  linarith only [h2.2,h6.2,h10.2,h3.2,h7.2,h11.2]

theorem cap_exponential_coarse_bound : Real.exp (25/21 : ℝ) ≤ 10/3 := by
  linarith only [cap_exp_11.2]

end UnifiedPSD.PoissonNumericalAuxiliary
