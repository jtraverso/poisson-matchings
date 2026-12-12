module
public import IntervalCertificates

@[expose] public section


namespace UnifiedPSD.PoissonNumericalAuxiliary

open UnifiedPSD.PoissonNumerical

noncomputable def C2 (t : ℝ) : ℝ := t^3+3*t^2+9*t+15
noncomputable def C1 (t : ℝ) : ℝ := 3*(t^3+12*t^2+27*t+42)
noncomputable def C0 (t : ℝ) : ℝ := 84*(t^2+2*t+3)
noncomputable def C2t (t : ℝ) : ℝ := 3*t^2+6*t+9
noncomputable def C1t (t : ℝ) : ℝ := 3*(3*t^2+24*t+27)
noncomputable def C0t (t : ℝ) : ℝ := 168*(t+1)
noncomputable def P (m t : ℝ) : ℝ := C2 t*m^2-C1 t*m+C0 t
noncomputable def Pm (m t : ℝ) : ℝ := 2*C2 t*m-C1 t
noncomputable def Pt (m t : ℝ) : ℝ := C2t t*m^2-C1t t*m+C0t t
noncomputable def H (m t : ℝ) : ℝ := profile8 m t
noncomputable def Hm (t : ℝ) : ℝ := t/7+3*t^2/35+3*t^3/105+t^4/105
noncomputable def Ht (m t : ℝ) : ℝ :=
  m/7+2*(3*m-6)*t/35+3*(3*m-8)*t^2/105+4*(m-3)*t^3/105
noncomputable def A00 (_m t e : ℝ) : ℝ := 1-7*(Hm t-t*e/7)
noncomputable def A01 (m t e : ℝ) : ℝ := -7*(Ht m t-m*e/7)
noncomputable def A10 (m t e : ℝ) : ℝ := -443*(Hm t-t*e/7)-506*Pm m t/735
noncomputable def A11 (m t e : ℝ) : ℝ := 1-443*(Ht m t-m*e/7)-506*Pt m t/735

def newtonBox : Set (ℝ × ℝ) :=
  Set.Icc (3256/1000 : ℝ) (3257/1000) ×ˢ Set.Icc (1581/1000 : ℝ) (1582/1000)
def contactBox : Set (ℝ × ℝ) :=
  Set.Icc (3256263243110/10^12 : ℝ) (3256263243111/10^12) ×ˢ
    Set.Icc (1581109654113/10^12 : ℝ) (1581109654177/10^12)

theorem Hm_identity (t : ℝ) : Hm t = t*C2 t/105 := by unfold Hm C2; ring
theorem stationary_identity (m t : ℝ) : stationary8 m t = -P m t/735 := by
  unfold stationary8 P C2 C1 C0
  ring
theorem stationary_derivative_identity (m t : ℝ) :
    Ht m t - (m/7)*H m t = -t*P m t/735 := by
  unfold Ht H profile8 P C2 C1 C0
  ring

end UnifiedPSD.PoissonNumericalAuxiliary
