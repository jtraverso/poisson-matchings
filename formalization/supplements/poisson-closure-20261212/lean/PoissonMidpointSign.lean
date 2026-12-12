module
import all Mathlib.Basic.Real.Basic
public import DyadicSignSeparation
public import Poisson.NoteBranch
public import Poisson.FinalConstruction

@[expose] public section

namespace UnifiedPSD.PoissonSignPrecision
open PoissonRoute Set

noncomputable def midpointMass (n : ℕ) : ℚ :=
  ((eightMassBracket n).1+(eightMassBracket n).2)/2

theorem rational_stationary_finite_precision (m : ℚ) {t : ℝ}
    (hm : 3 < (m:ℝ)) (ht : 0 < t) (hq : eightStationaryCubic m t = 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a b : ℚ,
      |eightLayerRay m t-(a:ℝ)| ≤ (dyadicRadius n:ℝ) →
      |Real.exp ((m:ℝ)*t/7)-(b:ℝ)| ≤ (dyadicRadius n:ℝ) →
      (enclosureDecision n a b = some true ↔ eightLayerRay m t < Real.exp ((m:ℝ)*t/7)) ∧
      (enclosureDecision n a b = some false ↔ Real.exp ((m:ℝ)*t/7) < eightLayerRay m t) ∧
      enclosureDecision n a b ≠ none :=
  finite_precision_decision (eight_rational_stationary_separation m hm ht hq)

theorem rational_stationary_separating_enclosures (m : ℚ) {t : ℝ}
    (hm : 3 < (m:ℝ)) (ht : 0 < t) (hq : eightStationaryCubic m t = 0) :
    ∃ n : ℕ, ∃ a b : ℚ,
      |eightLayerRay m t-(a:ℝ)| ≤ (dyadicRadius n:ℝ) ∧
      |Real.exp ((m:ℝ)*t/7)-(b:ℝ)| ≤ (dyadicRadius n:ℝ) ∧
      (a+dyadicRadius n < b-dyadicRadius n ∨ b+dyadicRadius n < a-dyadicRadius n) :=
  exists_rational_separating_enclosures (eight_rational_stationary_separation m hm ht hq)

theorem eightMassBracket_initial_bounds (n : ℕ) :
    (3256263243110/10^12:ℚ) ≤ (eightMassBracket n).1 ∧
      (eightMassBracket n).1 ≤ (eightMassBracket n).2 ∧
      (eightMassBracket n).2 ≤ (3256263243111/10^12:ℚ) := by
  induction n with
  | zero => norm_num [eightMassBracket]
  | succ n ih =>
    have hl : (eightMassBracket n).1 ≤ ((eightMassBracket n).1+(eightMassBracket n).2)/2 := by
      linarith only [ih.2.1]
    have hu : ((eightMassBracket n).1+(eightMassBracket n).2)/2 ≤ (eightMassBracket n).2 := by
      linarith only [ih.2.1]
    by_cases test : eightOuterTest (((eightMassBracket n).1+(eightMassBracket n).2)/2:ℚ)
    · have he : eightMassBracket (n+1) =
          (((eightMassBracket n).1+(eightMassBracket n).2)/2,(eightMassBracket n).2) := by
        simp only [eightMassBracket,test,ite_true]
      rw [he]
      exact ⟨ih.1.trans hl,hu,ih.2.2⟩
    · have he : eightMassBracket (n+1) =
          ((eightMassBracket n).1,((eightMassBracket n).1+(eightMassBracket n).2)/2) := by
        simp only [eightMassBracket,test,ite_false]
      rw [he]
      exact ⟨ih.1,hl,hu.trans ih.2.2⟩

theorem midpointMass_mem_interval (n : ℕ) :
    (midpointMass n : ℝ) ∈ Icc (3256263243110/10^12:ℝ) (3256263243111/10^12) := by
  have h := eightMassBracket_initial_bounds n
  have hl : (3256263243110/10^12:ℚ) ≤ midpointMass n := by
    unfold midpointMass
    linarith only [h.1,h.2.1]
  have hu : midpointMass n ≤ (3256263243111/10^12:ℚ) := by
    unfold midpointMass
    linarith only [h.2.1,h.2.2]
  constructor
  · have hh := Rat.cast_mono (K := ℝ) hl
    norm_num at hh ⊢
    exact hh
  · have hh := Rat.cast_mono (K := ℝ) hu
    norm_num at hh ⊢
    exact hh

/-- Every rational midpoint used in the manuscript bisection has a finite
precision at which all valid rational approximations certify the correct
branch. The decision uses only rational arithmetic; the approximation program
itself is not assumed or verified by this theorem. -/
theorem eight_midpoint_finite_sign_decision (k : ℕ) :
    ∃ t : ℝ, t ∈ Icc (1581109654113/10^12:ℝ) (1581109654177/10^12) ∧
      eightStationaryCubic (midpointMass k) t = 0 ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a b : ℚ,
        |eightLayerRay (midpointMass k) t-(a:ℝ)| ≤ (dyadicRadius n:ℝ) →
        |Real.exp ((midpointMass k:ℝ)*t/7)-(b:ℝ)| ≤ (dyadicRadius n:ℝ) →
        (enclosureDecision n a b = some true ↔ eightOuterTest (midpointMass k)) ∧
        (enclosureDecision n a b = some false ↔ ¬eightOuterTest (midpointMass k)) ∧
        enclosureDecision n a b ≠ none := by
  have hm := midpointMass_mem_interval k
  have hm3 : 3 < (midpointMass k:ℝ) := by linarith only [hm.1]
  obtain ⟨t,ht,unique⟩ := eight_outer_root_unique hm
  have ht0 : 0 < t := by linarith only [ht.1.1]
  have hne := eight_rational_stationary_separation (midpointMass k) hm3 ht0 ht.2
  have test : eightOuterTest (midpointMass k) ↔
      eightLayerRay (midpointMass k) t < Real.exp ((midpointMass k:ℝ)*t/7) := by
    constructor
    · intro h
      exact (lt_or_eq_of_le (h t ht.1 ht.2)).resolve_right hne
    · intro h u hu hq
      rw [unique u ⟨hu,hq⟩]
      exact h.le
  have not_test : ¬eightOuterTest (midpointMass k) ↔
      Real.exp ((midpointMass k:ℝ)*t/7) < eightLayerRay (midpointMass k) t := by
    rw [test,not_lt]
    constructor
    · intro h
      exact (lt_or_eq_of_le h).resolve_right hne.symm
    · exact fun h => h.le
  obtain ⟨N,hN⟩ := rational_stationary_finite_precision (midpointMass k) hm3 ht0 ht.2
  refine ⟨t,ht.1,ht.2,N,?_⟩
  intro n hn a b ha hb
  have hh := hN n hn a b ha hb
  exact ⟨hh.1.trans test.symm,hh.2.1.trans not_test.symm,hh.2.2⟩

end UnifiedPSD.PoissonSignPrecision
