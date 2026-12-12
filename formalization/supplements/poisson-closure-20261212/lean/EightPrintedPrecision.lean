module
public import SixPrintedPrecision
public import Poisson.ContactTranscendence
import all Poisson.Contact

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped BigOperators
open Set PoissonRoute

namespace UnifiedPSD.PoissonNumerical

theorem profile8_mono {m n u v : ℝ} (hm : 3 ≤ m) (hn : m ≤ n)
    (hu : 0 ≤ u) (hv : u ≤ v) : profile8 m u ≤ profile8 n v := by
  have : 0 ≤ m := by linarith
  have : 0 ≤ 3*m-6 := by linarith
  have : 0 ≤ 3*m-8 := by linarith
  have : 0 ≤ m-3 := by linarith
  unfold profile8
  gcongr <;> linarith

theorem eight_lower_feasible :
    ∀ t : ℝ, 0 ≤ t → profile8 mass_lo4 t ≤ Real.exp ((mass_lo4/7)*t) := by
  change ∀ t : ℝ, 0 ≤ t → contactPoly mass_lo4 t ≤ Real.exp ((mass_lo4/7)*t)
  apply (compare_stationary (by norm_num [mass_lo4] : (0:ℝ) < mass_lo4)).mpr
  have hm : mass_lo4 ∈ Icc ml mr := by norm_num [mass_lo4, ml, mr]
  obtain ⟨y,hy,z,hz,roots⟩ := critical_points hm
  have hcont : Continuous (contactCubic mass_lo4) := by unfold contactCubic; fun_prop
  obtain ⟨b,hb,hbe⟩ := intermediate_value_Icc'
    (by norm_num [root_lo4,root_hi4] : root_lo4 ≤ root_hi4) hcont.continuousOn
    (show (0:ℝ) ∈ Icc (contactCubic mass_lo4 root_hi4) (contactCubic mass_lo4 root_lo4) by
      norm_num [contactCubic,mass_lo4,root_hi4,root_lo4])
  have hbpos : 0 < b := (by norm_num [root_lo4] : (0:ℝ) < root_lo4).trans_le hb.1
  have hbz : b = z := (roots b hbpos hbe).resolve_left (by
    intro he
    have hgap : xb < root_lo4 := by norm_num [xb,root_lo4]
    rw [he] at hb
    linarith [hy.2,hb.1])
  rw [hbz] at hb
  intro t ht he
  rcases roots t ht he with rfl | rfl
  · exact (small_strict hm hy).le
  · have hpoly : contactPoly mass_lo4 t ≤ contactPoly mass_lo4 root_hi4 :=
      profile8_mono (by norm_num [mass_lo4]) le_rfl ht.le hb.2
    apply hpoly.trans (eight_peak_lower_certificate.le.trans
      ((taylorLower_le_exp (by norm_num [exp_lo4]) 80).trans ?_))
    apply Real.exp_le_exp.mpr
    exact (show exp_lo4 ≤ (mass_lo4/7)*root_lo4 by norm_num [exp_lo4,mass_lo4,root_lo4]).trans
      (mul_le_mul_of_nonneg_left hb.1 (by norm_num [mass_lo4]))

theorem eight_upper_infeasible :
    ¬ ∀ t : ℝ, 0 ≤ t → profile8 mass_hi4 t ≤ Real.exp ((mass_hi4/7)*t) := by
  intro h
  have he := exp_le_taylorUpper (by norm_num [exp_hi4] : (0:ℝ) ≤ exp_hi4)
    (by norm_num [exp_hi4] : exp_hi4 ≤ 1) (by decide : 0 < 80)
  have harg : (mass_hi4/7)*obstruction_time4 ≤ exp_hi4 := by
    norm_num [mass_hi4,obstruction_time4,exp_hi4]
  have hactual := (h obstruction_time4 (by norm_num [obstruction_time4])).trans
    ((Real.exp_le_exp.mpr harg).trans he)
  exact (not_lt_of_ge hactual) eight_obstruction_upper_certificate

theorem eight_contact_printed_bounds {m t : ℝ}
    (hm : m ∈ Icc mass_lo4 mass_hi4)
    (ht : t ∈ Icc (1581109654113/10^12 : ℝ) (1581109654177/10^12))
    (hs : stationary8 m t = 0) : time_lo4 < t ∧ t < time_hi4 := by
  have hmold : m ∈ Icc ml mr := ⟨
    (by norm_num [ml,mass_lo4] : ml ≤ mass_lo4).trans hm.1,
    hm.2.trans (by norm_num [mass_hi4,mr])⟩
  obtain ⟨y,hy,z,hz,roots⟩ := critical_points hmold
  have sg : 0 < contactCubic m time_lo4 ∧ contactCubic m time_hi4 < 0 := by
    refine ⟨?_,neg_pos.mp ?_⟩
    all_goals
      apply quadratic_positive_on hm (f := fun u => _)
      all_goals first
        | norm_num [contactCubic,mass_lo4,mass_hi4,time_lo4,time_hi4] <;> done
        | dsimp [contactCubic]; ring
  have hcont : Continuous (contactCubic m) := by unfold contactCubic; fun_prop
  obtain ⟨b,hb,hbe⟩ := intermediate_value_Icc'
    (by norm_num [time_lo4,time_hi4] : time_lo4 ≤ time_hi4) hcont.continuousOn
    (show (0:ℝ) ∈ Icc (contactCubic m time_hi4) (contactCubic m time_lo4) from ⟨sg.2.le,sg.1.le⟩)
  have hbpos : 0 < b := (by norm_num [time_lo4] : (0:ℝ) < time_lo4).trans_le hb.1
  have hbz : b = z := (roots b hbpos hbe).resolve_left (by
    intro he
    have hgap : xb < time_lo4 := by norm_num [xb,time_lo4]
    rw [he] at hb
    linarith [hy.2,hb.1])
  have htpos : 0 < t := (by norm_num : (0:ℝ) < 1581109654113/10^12).trans_le ht.1
  have htz : t = z := (roots t htpos hs).resolve_left (by
    have hgap : xb < (1581109654113/10^12 : ℝ) := by norm_num [xb]
    exact ne_of_gt ((hy.2.trans_lt hgap).trans_le ht.1))
  have htb : t = b := htz.trans hbz.symm
  rw [← htb] at hb hbe
  have hlo : time_lo4 ≠ t := by
    intro he
    rw [← he] at hbe
    exact (ne_of_gt sg.1) hbe
  have hhi : t ≠ time_hi4 := by
    intro he
    rw [he] at hbe
    exact (ne_of_lt sg.2) hbe
  exact ⟨lt_of_le_of_ne hb.1 hlo,lt_of_le_of_ne hb.2 hhi⟩

/-- The two width-10^-105 rational cells certified for the K8 contact. -/
theorem eight_printed_precision :
    ∃ θ t : ℝ, mass_printed_lo4 < θ ∧ θ < mass_printed_hi4 ∧
      time_lo4 < t ∧ t < time_hi4 ∧
      Transcendental ℚ θ ∧ Transcendental ℚ t ∧
      (∀ m : ℝ, 3 ≤ m → m ≤ 4 →
        ((∀ u : ℝ, 0 ≤ u → profile8 m u ≤ Real.exp ((m/7)*u)) ↔ m ≤ θ)) ∧
      (∀ u : ℝ, 0 < u → (profile8 θ u = Real.exp ((θ/7)*u) ↔ u=t)) ∧
      stationary8 θ t = 0 := by
  obtain ⟨θ,t,hθ,ht,h3,h4,ht0,cls,unique⟩ := eight_threshold_contact_transcendental
  have classify (m : ℝ) (hm : 3 ≤ m) (hm' : m ≤ 4) :
      (∀ u : ℝ, 0 ≤ u → profile8 m u ≤ Real.exp ((m/7)*u)) ↔ m ≤ θ := by
    simpa only [profile8,div_mul_eq_mul_div] using cls m hm hm'
  have unique' (u : ℝ) (hu : 0 < u) : profile8 θ u = Real.exp ((θ/7)*u) ↔ u=t := by
    simpa only [profile8,div_mul_eq_mul_div] using unique u hu
  have hlo : mass_lo4 ≤ θ :=
    (classify mass_lo4 (by norm_num [mass_lo4]) (by norm_num [mass_lo4])).mp eight_lower_feasible
  have hhi : θ < mass_hi4 := by
    by_contra! hh
    exact eight_upper_infeasible
      ((classify mass_hi4 (by norm_num [mass_hi4]) (by norm_num [mass_hi4])).mpr hh)
  obtain ⟨u,hul,huu,hunique,_⟩ := eight_threshold_unique_contact cls
  have hu0 : 0 < u := (by norm_num : (0:ℝ) < 1581109654113/10^12).trans_le hul
  have hut : u = t := (unique u hu0).mp ((hunique u hu0).mpr rfl)
  rw [hut] at hul huu
  have hg := (classify θ h3.le h4).mpr le_rfl
  have he := (unique' t ht0).mpr rfl
  have hs : stationary8 θ t = 0 := contact_stationary ht0 hg he
  have htimes := eight_contact_printed_bounds ⟨hlo,hhi.le⟩ ⟨hul,huu⟩ hs
  have hprintedlo : mass_printed_lo4 < θ :=
    (by norm_num [mass_printed_lo4,mass_lo4] : mass_printed_lo4 < mass_lo4).trans_le hlo
  have hprintedhi : θ < mass_printed_hi4 :=
    hhi.trans (by norm_num [mass_hi4,mass_printed_hi4])
  exact ⟨θ,t,hprintedlo,hprintedhi,htimes.1,htimes.2,hθ,ht,classify,unique',hs⟩

end UnifiedPSD.PoissonNumerical
