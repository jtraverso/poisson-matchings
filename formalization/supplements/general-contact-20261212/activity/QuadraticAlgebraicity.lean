import ExpPolynomialTangency

namespace UnifiedPSD.GeneralMassActivityAlgebra

/-- A real root of a quadratic with algebraic coefficients and nonzero leading
coefficient is algebraic over the rationals. -/
theorem isAlgebraic_of_quadratic {a b c x : ℝ}
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c)
    (ha0 : a ≠ 0) (h : a * x ^ 2 + b * x + c = 0) :
    IsAlgebraic ℚ x := by
  have hdisc : (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
    linear_combination 4 * a * h
  have hsquare : IsAlgebraic ℚ ((2 * a * x + b) ^ 2) := by
    rw [hdisc]
    exact (hb.pow 2).sub (((isAlgebraic_natCast 4).mul ha).mul hc)
  have hlinear : IsAlgebraic ℚ (2 * a * x + b) :=
    IsAlgebraic.of_pow (n := 2) (by decide) hsquare
  have hquot : IsAlgebraic ℚ (((2 * a * x + b) - b) / (2 * a)) := by
    rw [div_eq_mul_inv]
    exact (hlinear.sub hb).mul (((isAlgebraic_natCast 2).mul ha).inv)
  convert hquot using 1
  field_simp [ha0]
  ring

end UnifiedPSD.GeneralMassActivityAlgebra

#print axioms UnifiedPSD.GeneralMassActivityAlgebra.isAlgebraic_of_quadratic
