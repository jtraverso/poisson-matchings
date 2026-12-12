module
import all Mathlib.Basic.Real.Basic
public import ContactDerivatives
public import ContactExponential

@[expose] public section

set_option maxHeartbeats 0

namespace UnifiedPSD.PoissonNumericalAuxiliary

noncomputable def matrix2 (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (row a b).prod (row c d)
noncomputable def newtonJ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := matrix2 7 0 443 (-506)
noncomputable def contactF (x : ℝ × ℝ) : ℝ × ℝ :=
  (H x.1 x.2-Real.exp (x.1*x.2/7),-P x.1 x.2/735)
noncomputable def residualMap (x : ℝ × ℝ) : ℝ × ℝ := x-newtonJ (contactF x)
noncomputable def contactDF (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  matrix2 (Hm x.2-x.2*Real.exp (x.1*x.2/7)/7)
    (Ht x.1 x.2-x.1*Real.exp (x.1*x.2/7)/7) (-Pm x.1 x.2/735) (-Pt x.1 x.2/735)
noncomputable def remainderDF (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  matrix2 (A00 x.1 x.2 (Real.exp (x.1*x.2/7)))
    (A01 x.1 x.2 (Real.exp (x.1*x.2/7)))
    (A10 x.1 x.2 (Real.exp (x.1*x.2/7)))
    (A11 x.1 x.2 (Real.exp (x.1*x.2/7)))

theorem hasFDerivAt_contactF (x : ℝ × ℝ) : HasFDerivAt contactF (contactDF x) x := by
  have hf := ((hasFDerivAt_H x).sub (hasFDerivAt_contact_exp x)).prodMk
    ((hasFDerivAt_P x).const_mul (-1/735 : ℝ))
  convert hf using 1
  · funext y
    apply Prod.ext
    · rfl
    · dsimp [contactF]
      ring
  · apply ContinuousLinearMap.ext
    intro y
    apply Prod.ext <;> simp [contactDF,matrix2,row] <;> ring

theorem remainderDF_identity (x : ℝ × ℝ) :
    ContinuousLinearMap.id ℝ (ℝ × ℝ)-newtonJ.comp (fderiv ℝ contactF x) = remainderDF x := by
  rw [(hasFDerivAt_contactF x).fderiv]
  apply ContinuousLinearMap.ext
  intro y
  apply Prod.ext <;> simp [remainderDF,contactDF,newtonJ,matrix2,row,A00,A01,A10,A11] <;> ring

theorem hasFDerivAt_residualMap (x : ℝ × ℝ) : HasFDerivAt residualMap (remainderDF x) x := by
  have hh := (hasFDerivAt_id x).sub
    (newtonJ.hasFDerivAt.comp x (hasFDerivAt_contactF x))
  rw [←remainderDF_identity x,(hasFDerivAt_contactF x).fderiv]
  exact hh

theorem row_norm_bound {a b : ℝ} (ha : |a| ≤ 1/25) (hb : |b| ≤ 1/25) :
    ‖row a b‖ ≤ (2/25 : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  have h1 : |y.1| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le y
  have h2 : |y.2| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le y
  rw [Real.norm_eq_abs,row_apply]
  calc
    |a*y.1+b*y.2| ≤ |a| * |y.1| + |b| * |y.2| := by simpa only [abs_mul] using abs_add_le (a*y.1) (b*y.2)
    _ ≤ (1/25)*‖y‖+(1/25)*‖y‖ := add_le_add
      (mul_le_mul ha h1 (abs_nonneg _) (by norm_num))
      (mul_le_mul hb h2 (abs_nonneg _) (by norm_num))
    _ = (2/25)*‖y‖ := by ring

theorem matrix2_norm_bound {a b c d : ℝ}
    (ha : |a| ≤ 1/25) (hb : |b| ≤ 1/25) (hc : |c| ≤ 1/25) (hd : |d| ≤ 1/25) :
    ‖matrix2 a b c d‖ ≤ (2/25 : ℝ) := by
  rw [matrix2,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  exact max_le (row_norm_bound ha hb) (row_norm_bound hc hd)

theorem remainderDF_norm_bound {x : ℝ × ℝ} (hx : x ∈ contactBox) :
    ‖remainderDF x‖ ≤ (2/25 : ℝ) := by
  have h := contact_jacobian_entries hx
  exact matrix2_norm_bound h.1 h.2.1 h.2.2.1 h.2.2.2

theorem printed_jacobian_bound {x : ℝ × ℝ} (hx : x ∈ contactBox) :
    ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)-newtonJ.comp (fderiv ℝ contactF x)‖ < (1/10 : ℝ) := by
  rw [remainderDF_identity]
  exact (remainderDF_norm_bound hx).trans_lt (by norm_num)

theorem printed_jacobian_sup_bound :
    sSup ((fun x : ℝ × ℝ =>
      ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)-newtonJ.comp (fderiv ℝ contactF x)‖) '' contactBox) <
        (1/10 : ℝ) := by
  have hne : contactBox.Nonempty := by
    refine ⟨(3256263243110/10^12,1581109654113/10^12),?_⟩
    norm_num [contactBox]
  apply lt_of_le_of_lt (csSup_le (hne.image _) ?_) (by norm_num : (2/25 : ℝ) < 1/10)
  rintro y ⟨x,hx,rfl⟩
  change ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)-newtonJ.comp (fderiv ℝ contactF x)‖ ≤ 2/25
  rw [remainderDF_identity]
  exact remainderDF_norm_bound hx

theorem contact_residual_error_bound {x x₀ : ℝ × ℝ}
    (hx : x ∈ contactBox) (hx₀ : x₀ ∈ contactBox) (hzero : contactF x = 0) :
    ‖x-x₀‖ ≤ (10/9 : ℝ)*‖newtonJ (contactF x₀)‖ := by
  have hc : Convex ℝ contactBox := (convex_Icc _ _).prod (convex_Icc _ _)
  have hm := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hasFDerivAt_residualMap y).hasFDerivWithinAt)
    (fun y hy => (remainderDF_norm_bound hy).trans (by norm_num : (2/25 : ℝ) ≤ 1/10)) hx₀ hx
  have hg : residualMap x = x := by simp [residualMap,hzero]
  have heq : x-x₀ = (residualMap x-residualMap x₀)-newtonJ (contactF x₀) := by
    rw [hg]
    unfold residualMap
    abel
  have htri := norm_sub_le (residualMap x-residualMap x₀) (newtonJ (contactF x₀))
  rw [←heq] at htri
  linarith only [hm,htri]

end UnifiedPSD.PoissonNumericalAuxiliary
