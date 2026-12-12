module
import all Mathlib.Basic.Real.Basic
public import Mathlib

@[expose] public section

namespace UnifiedPSD.PoissonSignPrecision

def dyadicRadius (n : ℕ) : ℚ := (1/2)^n

def enclosureDecision (n : ℕ) (a b : ℚ) : Option Bool :=
  if a+dyadicRadius n < b-dyadicRadius n then some true
  else if b+dyadicRadius n < a-dyadicRadius n then some false
  else none

@[simp] theorem dyadicRadius_cast (n : ℕ) : (dyadicRadius n : ℝ) = (1/2:ℝ)^n := by
  simp [dyadicRadius]

theorem dyadicRadius_positive (n : ℕ) : (0:ℝ) < dyadicRadius n := by
  rw [dyadicRadius_cast]
  positivity

theorem dyadicRadius_antitone {n N : ℕ} (hn : N ≤ n) :
    (dyadicRadius n : ℝ) ≤ dyadicRadius N := by
  simp only [dyadicRadius_cast]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn

theorem exists_dyadic_gap {x y : ℝ} (hne : x ≠ y) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4*(dyadicRadius n:ℝ) < |x-y| := by
  have hgap : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (show 0 < |x-y|/4 by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨N,fun n hn => ?_⟩
  have hh := dyadicRadius_antitone hn
  rw [dyadicRadius_cast] at hh ⊢
  rw [dyadicRadius_cast] at hh
  linarith only [hN,hh]

theorem rational_enclosure_sign_sound {x y : ℝ} {n : ℕ} {a b : ℚ}
    (ha : |x-(a:ℝ)| ≤ (dyadicRadius n:ℝ))
    (hb : |y-(b:ℝ)| ≤ (dyadicRadius n:ℝ)) :
    (a+dyadicRadius n < b-dyadicRadius n → x < y) ∧
    (b+dyadicRadius n < a-dyadicRadius n → y < x) := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  constructor
  · intro h
    have hr : (a:ℝ)+(dyadicRadius n:ℝ) < (b:ℝ)-(dyadicRadius n:ℝ) := by exact_mod_cast h
    linarith only [ha'.1,ha'.2,hb'.1,hb'.2,hr]
  · intro h
    have hr : (b:ℝ)+(dyadicRadius n:ℝ) < (a:ℝ)-(dyadicRadius n:ℝ) := by exact_mod_cast h
    linarith only [ha'.1,ha'.2,hb'.1,hb'.2,hr]

theorem rational_enclosure_sign_complete {x y : ℝ} {n : ℕ} {a b : ℚ}
    (hgap : 4*(dyadicRadius n:ℝ) < |x-y|)
    (ha : |x-(a:ℝ)| ≤ (dyadicRadius n:ℝ))
    (hb : |y-(b:ℝ)| ≤ (dyadicRadius n:ℝ)) :
    (a+dyadicRadius n < b-dyadicRadius n ↔ x < y) ∧
    (b+dyadicRadius n < a-dyadicRadius n ↔ y < x) := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have sound := rational_enclosure_sign_sound ha hb
  constructor
  · refine ⟨sound.1,fun hxy => ?_⟩
    rw [abs_of_neg (sub_neg.mpr hxy)] at hgap
    have hr : (a:ℝ)+(dyadicRadius n:ℝ) < (b:ℝ)-(dyadicRadius n:ℝ) := by
      linarith only [ha'.1,ha'.2,hb'.1,hb'.2,hgap]
    exact_mod_cast hr
  · refine ⟨sound.2,fun hyx => ?_⟩
    rw [abs_of_pos (sub_pos.mpr hyx)] at hgap
    have hr : (b:ℝ)+(dyadicRadius n:ℝ) < (a:ℝ)-(dyadicRadius n:ℝ) := by
      linarith only [ha'.1,ha'.2,hb'.1,hb'.2,hgap]
    exact_mod_cast hr

theorem enclosureDecision_complete {x y : ℝ} {n : ℕ} {a b : ℚ}
    (hne : x ≠ y) (hgap : 4*(dyadicRadius n:ℝ) < |x-y|)
    (ha : |x-(a:ℝ)| ≤ (dyadicRadius n:ℝ))
    (hb : |y-(b:ℝ)| ≤ (dyadicRadius n:ℝ)) :
    (enclosureDecision n a b = some true ↔ x < y) ∧
    (enclosureDecision n a b = some false ↔ y < x) ∧
    enclosureDecision n a b ≠ none := by
  have hs := rational_enclosure_sign_complete hgap ha hb
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hab := hs.1.mpr hxy
    simp [enclosureDecision,hab,hxy,not_lt_of_gt hxy]
  · have hba := hs.2.mpr hyx
    have hab : ¬a+dyadicRadius n < b-dyadicRadius n := fun h => (not_lt_of_gt hyx) (hs.1.mp h)
    simp [enclosureDecision,hab,hba,hyx,not_lt_of_gt hyx]

theorem exists_rational_dyadic_approximation (x : ℝ) (n : ℕ) :
    ∃ a : ℚ, |x-(a:ℝ)| ≤ (dyadicRadius n:ℝ) := by
  have hr := dyadicRadius_positive n
  obtain ⟨a,ha,hb⟩ := exists_rat_btwn (show x-(dyadicRadius n:ℝ) < x+(dyadicRadius n:ℝ) by linarith)
  refine ⟨a,(abs_lt.mpr ?_).le⟩
  constructor <;> linarith only [ha,hb]

theorem exists_rational_separating_enclosures {x y : ℝ} (hne : x ≠ y) :
    ∃ n : ℕ, ∃ a b : ℚ,
      |x-(a:ℝ)| ≤ (dyadicRadius n:ℝ) ∧ |y-(b:ℝ)| ≤ (dyadicRadius n:ℝ) ∧
      (a+dyadicRadius n < b-dyadicRadius n ∨ b+dyadicRadius n < a-dyadicRadius n) := by
  obtain ⟨n,hn⟩ := exists_dyadic_gap hne
  obtain ⟨a,ha⟩ := exists_rational_dyadic_approximation x n
  obtain ⟨b,hb⟩ := exists_rational_dyadic_approximation y n
  have hs := rational_enclosure_sign_complete (hn n le_rfl) ha hb
  refine ⟨n,a,b,ha,hb,?_⟩
  exact (lt_or_gt_of_ne hne).imp hs.1.mpr hs.2.mpr

theorem finite_precision_decision {x y : ℝ} (hne : x ≠ y) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a b : ℚ,
      |x-(a:ℝ)| ≤ (dyadicRadius n:ℝ) → |y-(b:ℝ)| ≤ (dyadicRadius n:ℝ) →
      (enclosureDecision n a b = some true ↔ x < y) ∧
      (enclosureDecision n a b = some false ↔ y < x) ∧
      enclosureDecision n a b ≠ none := by
  obtain ⟨N,hN⟩ := exists_dyadic_gap hne
  exact ⟨N,fun n hn a b ha hb => enclosureDecision_complete hne (hN n hn) ha hb⟩

end UnifiedPSD.PoissonSignPrecision
