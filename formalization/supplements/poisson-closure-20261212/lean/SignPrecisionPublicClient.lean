module
public import PoissonMidpointSign

open PoissonRoute UnifiedPSD.PoissonSignPrecision

#check UnifiedPSD.PoissonSignPrecision.dyadicRadius
#check UnifiedPSD.PoissonSignPrecision.enclosureDecision
#check UnifiedPSD.PoissonSignPrecision.dyadicRadius_cast
#check UnifiedPSD.PoissonSignPrecision.dyadicRadius_positive
#check UnifiedPSD.PoissonSignPrecision.dyadicRadius_antitone
#check UnifiedPSD.PoissonSignPrecision.exists_dyadic_gap
#check UnifiedPSD.PoissonSignPrecision.rational_enclosure_sign_sound
#check UnifiedPSD.PoissonSignPrecision.rational_enclosure_sign_complete
#check UnifiedPSD.PoissonSignPrecision.enclosureDecision_complete
#check UnifiedPSD.PoissonSignPrecision.exists_rational_dyadic_approximation
#check UnifiedPSD.PoissonSignPrecision.exists_rational_separating_enclosures
#check UnifiedPSD.PoissonSignPrecision.finite_precision_decision
#check UnifiedPSD.PoissonSignPrecision.midpointMass
#check UnifiedPSD.PoissonSignPrecision.rational_stationary_finite_precision
#check UnifiedPSD.PoissonSignPrecision.rational_stationary_separating_enclosures
#check UnifiedPSD.PoissonSignPrecision.eightMassBracket_initial_bounds
#check UnifiedPSD.PoissonSignPrecision.midpointMass_mem_interval
#check UnifiedPSD.PoissonSignPrecision.eight_midpoint_finite_sign_decision

#print axioms UnifiedPSD.PoissonSignPrecision.dyadicRadius
#print axioms UnifiedPSD.PoissonSignPrecision.enclosureDecision
#print axioms UnifiedPSD.PoissonSignPrecision.dyadicRadius_cast
#print axioms UnifiedPSD.PoissonSignPrecision.dyadicRadius_positive
#print axioms UnifiedPSD.PoissonSignPrecision.dyadicRadius_antitone
#print axioms UnifiedPSD.PoissonSignPrecision.exists_dyadic_gap
#print axioms UnifiedPSD.PoissonSignPrecision.rational_enclosure_sign_sound
#print axioms UnifiedPSD.PoissonSignPrecision.rational_enclosure_sign_complete
#print axioms UnifiedPSD.PoissonSignPrecision.enclosureDecision_complete
#print axioms UnifiedPSD.PoissonSignPrecision.exists_rational_dyadic_approximation
#print axioms UnifiedPSD.PoissonSignPrecision.exists_rational_separating_enclosures
#print axioms UnifiedPSD.PoissonSignPrecision.finite_precision_decision
#print axioms UnifiedPSD.PoissonSignPrecision.midpointMass
#print axioms UnifiedPSD.PoissonSignPrecision.rational_stationary_finite_precision
#print axioms UnifiedPSD.PoissonSignPrecision.rational_stationary_separating_enclosures
#print axioms UnifiedPSD.PoissonSignPrecision.eightMassBracket_initial_bounds
#print axioms UnifiedPSD.PoissonSignPrecision.midpointMass_mem_interval
#print axioms UnifiedPSD.PoissonSignPrecision.eight_midpoint_finite_sign_decision

example {x y : ℝ} (hne : x ≠ y) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a b : ℚ,
      |x-(a:ℝ)| ≤ (dyadicRadius n:ℝ) → |y-(b:ℝ)| ≤ (dyadicRadius n:ℝ) →
      (enclosureDecision n a b = some true ↔ x < y) ∧
      (enclosureDecision n a b = some false ↔ y < x) ∧
      enclosureDecision n a b ≠ none := finite_precision_decision hne

example (m : ℚ) {t : ℝ} (hm : 3 < (m:ℝ)) (ht : 0 < t)
    (hq : eightStationaryCubic m t = 0) :
    ∃ n : ℕ, ∃ a b : ℚ,
      |eightLayerRay m t-(a:ℝ)| ≤ (dyadicRadius n:ℝ) ∧
      |Real.exp ((m:ℝ)*t/7)-(b:ℝ)| ≤ (dyadicRadius n:ℝ) ∧
      (a+dyadicRadius n < b-dyadicRadius n ∨ b+dyadicRadius n < a-dyadicRadius n) :=
  rational_stationary_separating_enclosures m hm ht hq

example (k : ℕ) :
    ∃ t : ℝ, t ∈ Set.Icc (1581109654113/10^12:ℝ) (1581109654177/10^12) ∧
      eightStationaryCubic (midpointMass k) t = 0 ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a b : ℚ,
        |eightLayerRay (midpointMass k) t-(a:ℝ)| ≤ (dyadicRadius n:ℝ) →
        |Real.exp ((midpointMass k:ℝ)*t/7)-(b:ℝ)| ≤ (dyadicRadius n:ℝ) →
        (enclosureDecision n a b = some true ↔ eightOuterTest (midpointMass k)) ∧
        (enclosureDecision n a b = some false ↔ ¬eightOuterTest (midpointMass k)) ∧
        enclosureDecision n a b ≠ none := eight_midpoint_finite_sign_decision k
