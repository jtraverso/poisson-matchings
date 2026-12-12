module
public import NumericalArithmetic

@[expose] public section


namespace UnifiedPSD.PoissonNumericalAuxiliary

open Set

theorem affine_interval {x l u a b lo hi : ℝ} (hx : l ≤ x ∧ x ≤ u)
    (hl : lo ≤ a*l+b ∧ a*l+b ≤ hi) (hu : lo ≤ a*u+b ∧ a*u+b ≤ hi) :
    lo ≤ a*x+b ∧ a*x+b ≤ hi := by
  by_cases ha : 0 ≤ a
  · have h1 := mul_le_mul_of_nonneg_left hx.1 ha
    have h2 := mul_le_mul_of_nonneg_left hx.2 ha
    constructor <;> linarith only [hl.1,hu.2,h1,h2]
  · have ha' : a ≤ 0 := le_of_not_ge ha
    have h1 := mul_le_mul_of_nonpos_left hx.1 ha'
    have h2 := mul_le_mul_of_nonpos_left hx.2 ha'
    constructor <;> linarith only [hu.1,hl.2,h1,h2]

theorem interval_mul {x y lx ux ly uy lo hi : ℝ}
    (hx : lx ≤ x ∧ x ≤ ux) (hy : ly ≤ y ∧ y ≤ uy)
    (hll : lo ≤ lx*ly ∧ lx*ly ≤ hi) (hul : lo ≤ ux*ly ∧ ux*ly ≤ hi)
    (hlu : lo ≤ lx*uy ∧ lx*uy ≤ hi) (huu : lo ≤ ux*uy ∧ ux*uy ≤ hi) :
    lo ≤ x*y ∧ x*y ≤ hi := by
  have hlo : lo ≤ ly*x+0 ∧ ly*x+0 ≤ hi := affine_interval (a := ly) (b := 0) hx
    (by simpa only [mul_comm,add_zero] using hll)
    (by simpa only [mul_comm,add_zero] using hul)
  have hhi : lo ≤ uy*x+0 ∧ uy*x+0 ≤ hi := affine_interval (a := uy) (b := 0) hx
    (by simpa only [mul_comm,add_zero] using hlu)
    (by simpa only [mul_comm,add_zero] using huu)
  simpa only [add_zero] using affine_interval (a := x) (b := 0) hy
    (by simpa only [mul_comm,add_zero] using hlo)
    (by simpa only [mul_comm,add_zero] using hhi)

theorem interval_abs_le {x lo hi c : ℝ} (hx : lo ≤ x ∧ x ≤ hi)
    (hl : -c ≤ lo) (hu : hi ≤ c) : |x| ≤ c :=
  abs_le.mpr ⟨hl.trans hx.1,hx.2.trans hu⟩

theorem exp_double (x : ℝ) : Real.exp x = (Real.exp (x/2))^2 := by
  rw [pow_two,←Real.exp_add]
  congr 1
  ring

end UnifiedPSD.PoissonNumericalAuxiliary
