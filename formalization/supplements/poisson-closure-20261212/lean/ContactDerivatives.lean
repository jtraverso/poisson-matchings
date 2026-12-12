module
import all Mathlib.Basic.Real.Basic
public import ContactModels

@[expose] public section


set_option maxHeartbeats 0

namespace UnifiedPSD.PoissonNumericalAuxiliary
open UnifiedPSD.PoissonNumerical

noncomputable def row (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem row_apply (a b : ℝ) (x : ℝ × ℝ) : row a b x = a*x.1+b*x.2 := by
  simp [row]

theorem hasFDerivAt_P (x : ℝ × ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ => P y.1 y.2) (row (Pm x.1 x.2) (Pt x.1 x.2)) x := by
  have hm := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have ht := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have h2 := (((ht.pow 3).add ((ht.pow 2).const_mul 3)).add (ht.const_mul 9)).add_const 15
  have h1 := ((((ht.pow 3).add ((ht.pow 2).const_mul 12)).add (ht.const_mul 27)).add_const 42).const_mul 3
  have h0 := (((ht.pow 2).add (ht.const_mul 2)).add_const 3).const_mul 84
  have hp := ((h2.mul (hm.pow 2)).sub (h1.mul hm)).add h0
  convert hp using 1
  · funext y
    simp [P,C2,C1,C0]
  · apply ContinuousLinearMap.ext
    intro y
    simp [row,Pm,Pt,C2,C1,C2t,C1t,C0t]
    ring

theorem hasFDerivAt_H (x : ℝ × ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ => H y.1 y.2) (row (Hm x.2) (Ht x.1 x.2)) x := by
  have hm := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have ht := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have h1 := (hm.mul ht).const_mul (1/7 : ℝ)
  have h2 := (((hm.const_mul 3).sub_const 6).mul (ht.pow 2)).const_mul (1/35 : ℝ)
  have h3 := (((hm.const_mul 3).sub_const 8).mul (ht.pow 3)).const_mul (1/105 : ℝ)
  have h4 := ((hm.sub_const 3).mul (ht.pow 4)).const_mul (1/105 : ℝ)
  have hh := (((h1.const_add 1).add h2).add h3).add h4
  convert hh using 1
  · funext y
    simp only [H,profile8,Pi.add_apply,Pi.mul_apply]
    ring
  · apply ContinuousLinearMap.ext
    intro y
    simp [row,Hm,Ht]
    ring

theorem hasFDerivAt_contact_exp (x : ℝ × ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ => Real.exp (y.1*y.2/7))
      (row (x.2*Real.exp (x.1*x.2/7)/7) (x.1*Real.exp (x.1*x.2/7)/7)) x := by
  have hm := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have ht := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have hh := ((hm.mul ht).const_mul (1/7 : ℝ)).exp
  convert hh using 1
  · funext y
    congr 1
    simp only [Pi.mul_apply]
    ring
  · apply ContinuousLinearMap.ext
    intro y
    simp [row]
    rw [show (7:ℝ)⁻¹*(x.1*x.2)=x.1*x.2/7 by ring]
    ring

theorem hasDerivAt_P_mass (m t : ℝ) : HasDerivAt (fun z => P z t) (Pm m t) m := by
  have hh := (hasFDerivAt_P (m,t)).comp_hasDerivAt m
    ((hasDerivAt_id m).prodMk (hasDerivAt_const m t))
  simpa [Function.comp_def,row_apply] using hh

theorem hasDerivAt_P_activity (m t : ℝ) : HasDerivAt (fun z => P m z) (Pt m t) t := by
  have hh := (hasFDerivAt_P (m,t)).comp_hasDerivAt t
    ((hasDerivAt_const t m).prodMk (hasDerivAt_id t))
  simpa [Function.comp_def,row_apply] using hh

end UnifiedPSD.PoissonNumericalAuxiliary
