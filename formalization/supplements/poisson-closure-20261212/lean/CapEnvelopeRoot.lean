module
import all Mathlib.Basic.Real.Basic
public import CapEnvelopeCertificates

@[expose] public section

namespace UnifiedPSD.PoissonNumericalAuxiliary

noncomputable def capEnvelopeSlope (m : ℝ) : ℝ :=
  (25/1260)*(Real.exp ((25/12)*(m-24/7))+
    6*Real.exp ((25/12)*(m-22/7))+8*Real.exp ((25/12)*(m-3)))

theorem hasDerivAt_capEnvelope (m : ℝ) : HasDerivAt capEnvelope (capEnvelopeSlope m) m := by
  have h1 := (((hasDerivAt_id m).sub_const (24/7)).const_mul (25/12)).exp
  have h3 := (((hasDerivAt_id m).sub_const (22/7)).const_mul (25/12)).exp
  have h5 := (((hasDerivAt_id m).sub_const 3).const_mul (25/12)).exp
  have hp := (((((h1.add_const (6*Real.exp (25/42))).add (h3.const_mul 6)).add_const
    (24*Real.exp (25/28))).add (h5.const_mul 8)).add_const
      (60*Real.exp (25/21))).div_const 105
  convert hp using 1
  · ext z
    rfl
  · unfold capEnvelopeSlope
    simp only [id_eq]
    ring

theorem hasDerivAt_capGap (m : ℝ) :
    HasDerivAt capGap (482225/435456-capEnvelopeSlope m) m := by
  have ha := (((((hasDerivAt_id m).const_sub 4).const_mul 482225).const_sub 1505981).div_const 435456)
  have hh := ha.sub (hasDerivAt_capEnvelope m)
  convert hh using 1
  · ext z
    rfl
  · ring

theorem capEnvelopeSlope_bound {m : ℝ} (hm : m ≤ 25/7) : capEnvelopeSlope m ≤ 125/126 := by
  have h1 : Real.exp ((25/12)*(m-24/7)) ≤ 10/3 :=
    (Real.exp_le_exp.mpr (by linarith only [hm])).trans cap_exponential_coarse_bound
  have h3 : Real.exp ((25/12)*(m-22/7)) ≤ 10/3 :=
    (Real.exp_le_exp.mpr (by linarith only [hm])).trans cap_exponential_coarse_bound
  have h5 : Real.exp ((25/12)*(m-3)) ≤ 10/3 :=
    (Real.exp_le_exp.mpr (by linarith only [hm])).trans cap_exponential_coarse_bound
  unfold capEnvelopeSlope
  linarith only [h1,h3,h5]

theorem capGap_strictMono : StrictMonoOn capGap (Set.Icc (24/7 : ℝ) (25/7)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x _ => (hasDerivAt_capGap x).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Set.Icc (24/7 : ℝ) (25/7) := interior_subset hx
    rw [(hasDerivAt_capGap x).deriv]
    have h := capEnvelopeSlope_bound hx'.2
    linarith only [h]

theorem cap_envelope_unique_root :
    ∃! m : ℝ, m ∈ Set.Icc (24/7 : ℝ) (25/7) ∧ capEnvelopeOriginal m = capAffine m := by
  have hl : capRootLower < capRootUpper := by norm_num [capRootLower,capRootUpper]
  have hc : ContinuousOn capGap (Set.Icc capRootLower capRootUpper) :=
    fun x _ => (hasDerivAt_capGap x).continuousAt.continuousWithinAt
  obtain ⟨m,hm,hzero⟩ := intermediate_value_Icc hl.le hc
    (show (0:ℝ) ∈ Set.Icc (capGap capRootLower) (capGap capRootUpper) from
      ⟨cap_lower_certificate.le,cap_upper_certificate.le⟩)
  have hmb : m ∈ Set.Icc (24/7 : ℝ) (25/7) := by
    constructor <;> norm_num [capRootLower,capRootUpper] at hm ⊢ <;> linarith only [hm.1,hm.2]
  have hEq : capEnvelopeOriginal m = capAffine m := by
    rw [capEnvelope_identity]
    unfold capGap at hzero
    linarith only [hzero]
  refine ⟨m,⟨hmb,hEq⟩,?_⟩
  intro y hy
  apply capGap_strictMono.injOn hy.1 hmb
  have hy0 : capGap y = 0 := by
    rw [capEnvelope_identity] at hy
    unfold capGap
    linarith only [hy.2]
  exact hy0.trans hzero.symm

theorem cap_root_printed_precision {m : ℝ}
    (hm : m ∈ Set.Icc (24/7 : ℝ) (25/7))
    (heq : capEnvelopeOriginal m = capAffine m) :
    capRootLower < m ∧ m < capRootUpper ∧
      |m-capRootRounded| < (1/(2*10^16) : ℝ) := by
  have hz : capGap m = 0 := by
    rw [capEnvelope_identity] at heq
    unfold capGap
    linarith only [heq]
  have hLb : capRootLower ∈ Set.Icc (24/7 : ℝ) (25/7) := by norm_num [capRootLower]
  have hUb : capRootUpper ∈ Set.Icc (24/7 : ℝ) (25/7) := by norm_num [capRootUpper]
  have hl : capRootLower < m := by
    by_contra! h
    have hh := capGap_strictMono.monotoneOn hm hLb h
    linarith only [hz,hh,cap_lower_certificate]
  have hu : m < capRootUpper := by
    by_contra! h
    have hh := capGap_strictMono.monotoneOn hUb hm h
    linarith only [hz,hh,cap_upper_certificate]
  refine ⟨hl,hu,?_⟩
  rw [abs_lt]
  constructor <;> norm_num [capRootLower,capRootUpper,capRootRounded] at hl hu ⊢ <;>
    linarith only [hl,hu]

theorem cap_rational_printed_margin :
    (4/10^7 : ℝ) < capAffine (3460241/10^6)-capEnvelopeOriginal (3460241/10^6) := by
  rw [capEnvelope_identity]
  exact cap_margin_certificate

end UnifiedPSD.PoissonNumericalAuxiliary
