/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.Contact
public import Poisson.LindemannBasic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Localization.Integral
@[expose] public section
namespace PoissonRoute
open Polynomial
private noncomputable abbrev QAlg := algebraicClosure ℚ ℝ

/-- A genuine cubic equation with real algebraic coefficients has only algebraic roots. -/
private lemma algebraic_of_cubic {x : ℝ} (a b c d : QAlg) (ha : a ≠ 0)
    (h : (a:ℝ)*x^3+(b:ℝ)*x^2+(c:ℝ)*x+(d:ℝ)=0) : IsAlgebraic ℚ x := by
  have hx : IsAlgebraic QAlg x := by
    refine ⟨C a*X^3+C b*X^2+C c*X+C d, ?_, ?_⟩
    · intro he
      have hc := congrArg (fun p : Polynomial QAlg ↦ p.coeff 3) he
      simp [coeff_add, coeff_C_mul, coeff_X_pow] at hc
      exact ha hc
    · simpa using h
  exact (isIntegral_trans (R := ℚ) x hx.isIntegral).isAlgebraic

private lemma algebraic_partner {m t : ℝ} (hm : 3 < m) (ht : 0 < t)
    (h : (t^3+3*t^2+9*t+15)*m^2-3*(t^3+12*t^2+27*t+42)*m+84*(t^2+2*t+3)=0) :
    IsAlgebraic ℚ m ↔ IsAlgebraic ℚ t := by
  constructor
  · intro hma
    let z : QAlg := ⟨m, mem_algebraicClosure_iff.mpr hma⟩
    apply algebraic_of_cubic (z^2-3*z) (3*z^2-36*z+84)
      (9*z^2-81*z+168) (15*z^2-126*z+252)
    · intro hz
      have hz' := congrArg (fun a : QAlg ↦ (a:ℝ)) hz
      change m^2-3*m = 0 at hz'
      nlinarith [mul_pos (show 0 < m by linarith) (sub_pos.mpr hm)]
    · change (m^2-3*m)*t^3+(3*m^2-36*m+84)*t^2+(9*m^2-81*m+168)*t+(15*m^2-126*m+252)=0
      linear_combination h
  · intro hta
    let z : QAlg := ⟨t, mem_algebraicClosure_iff.mpr hta⟩
    apply algebraic_of_cubic (z^3+3*z^2+9*z+15) (-(3*(z^3+12*z^2+27*z+42)))
      (84*(z^2+2*z+3)) 0
    · intro hz
      have hz' := congrArg (fun a : QAlg ↦ (a:ℝ)) hz
      change t^3+3*t^2+9*t+15=0 at hz'
      exact (show 0 < t^3+3*t^2+9*t+15 by positivity).ne' hz'
    · change (t^3+3*t^2+9*t+15)*m^3 + (-(3*(t^3+12*t^2+27*t+42)))*m^2
          + (84*(t^2+2*t+3))*m+0=0
      linear_combination m * h

private lemma real_exp_transcendental {x : ℝ} (hx : x ≠ 0) (ha : IsAlgebraic ℚ x) :
    Transcendental ℚ (Real.exp x) := by
  intro he
  have toComplex {y : ℝ} (hy : IsAlgebraic ℚ y) : IsAlgebraic ℤ (y : ℂ) := by
    have hy' := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hy
    simpa only [Complex.coe_algebraMap] using hy'.algebraMap (A := ℂ)
  exact Complex.transcendental_exp (Complex.ofReal_ne_zero.mpr hx) (toComplex ha)
    (by simpa only [Complex.ofReal_exp] using toComplex he)

private lemma contact_incompatible {m t : ℝ}
    (hm : 3 < m) (ht : 0 < t)
    (hv : 1+m*t/7+(3*m-6)*t^2/35+(3*m-8)*t^3/105+(m-3)*t^4/105 = Real.exp (m*t/7))
    (hma : IsAlgebraic ℚ m) (hta : IsAlgebraic ℚ t) : False := by
  let a : QAlg := ⟨m, mem_algebraicClosure_iff.mpr hma⟩
  let b : QAlg := ⟨t, mem_algebraicClosure_iff.mpr hta⟩
  have hma' : 0 < m := by linarith
  apply real_exp_transcendental (x := m*t/7) (by positivity)
    (mem_algebraicClosure_iff.mp (a*b/7 : QAlg).property)
  rw [← hv]
  exact mem_algebraicClosure_iff.mp
    (1+a*b/7+(3*a-6)*b^2/35+(3*a-8)*b^3/105+(a-3)*b^4/105 : QAlg).property

/-- Each coordinate of a positive tangency of the eight-vertex comparison is transcendental
over the rationals whenever its mass exceeds three. -/
theorem eight_positive_tangency_transcendental {m t : ℝ} (hm : 3 < m) (ht : 0 < t)
    (hv : 1+m*t/7+(3*m-6)*t^2/35+(3*m-8)*t^3/105+(m-3)*t^4/105 = Real.exp (m*t/7))
    (hs : m/7+2*((3*m-6)/35)*t+3*((3*m-8)/105)*t^2+4*((m-3)/105)*t^3 =
      (m/7)*Real.exp (m*t/7)) :
    Transcendental ℚ m ∧ Transcendental ℚ t := by
  rw [← hv] at hs
  have h : t*((t^3+3*t^2+9*t+15)*m^2-3*(t^3+12*t^2+27*t+42)*m+84*(t^2+2*t+3)) = 0 := by
    linear_combination -735 * hs
  have hp := algebraic_partner hm ht ((mul_eq_zero.mp h).resolve_left ht.ne')
  exact ⟨fun hm' => contact_incompatible hm ht hv hm' (hp.mp hm'),
         fun ht' => contact_incompatible hm ht hv (hp.mpr ht') ht'⟩

/-- The scalar classification and its unique positive tangency have transcendental parameters. -/
theorem eight_threshold_contact_transcendental :
    ∃ θ t : ℝ, Transcendental ℚ θ ∧ Transcendental ℚ t ∧ 3 < θ ∧ θ ≤ 4 ∧ 0 < t ∧
      (∀ m : ℝ, 3 ≤ m → m ≤ 4 →
        ((∀ u : ℝ, 0 ≤ u →
          1+m*u/7+(3*m-6)*u^2/35+(3*m-8)*u^3/105+(m-3)*u^4/105 ≤ Real.exp (m*u/7))
          ↔ m ≤ θ)) ∧
      (∀ u : ℝ, 0 < u →
        (1+θ*u/7+(3*θ-6)*u^2/35+(3*θ-8)*u^3/105+(θ-3)*u^4/105 = Real.exp (θ*u/7) ↔ u=t)) := by
  obtain ⟨θ,⟨_,h4,hθ⟩,_⟩ := eight_uniform_feasible_mass_threshold
  have hlo := (hθ _ (by norm_num) (by norm_num)).mp eight_precision_feasible
  have h3 : 3 < θ := (by norm_num : (3:ℝ) < 3256263243110/10^12).trans_le hlo
  obtain ⟨t,lo,_,hc,hs⟩ := eight_threshold_unique_contact hθ
  have ht : 0 < t := (by norm_num : (0:ℝ) < 1581109654113/10^12).trans_le lo
  obtain ⟨hm', ht'⟩ := eight_positive_tangency_transcendental h3 ht ((hc t ht).mpr rfl) hs
  exact ⟨θ,t,hm',ht',h3,h4,ht,hθ,hc⟩

end PoissonRoute
