module
public import NumericalArithmetic
public import Poisson.SixContact
import all Poisson.SixContact

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped BigOperators
open Set PoissonRoute

namespace UnifiedPSD.PoissonNumerical

theorem quadratic_positive_on {lo hi m : ℝ} (hm : m ∈ Icc lo hi)
    (f : ℝ → ℝ) (h0 : 0 < f lo)
    (h1 : 0 ≤ 4*f ((lo+hi)/2)-f lo-f hi) (h2 : 0 < f hi)
    (hid : (hi-lo)^2*f m = f lo*(hi-m)^2 +
      (4*f ((lo+hi)/2)-f lo-f hi)*(hi-m)*(m-lo)+f hi*(m-lo)^2) : 0 < f m := by
  rcases hm.1.eq_or_lt with he | he
  · simpa [← he] using h0
  have hp := sub_pos.mpr he
  have hq := sub_nonneg.mpr hm.2
  apply pos_of_mul_pos_right (a := (hi-lo)^2) _ (sq_nonneg _)
  rw [hid]
  positivity

theorem six_lower_feasible :
    ∀ t : ℝ, 0 ≤ t → sixLayerRay mass_lo3 t ≤ Real.exp ((mass_lo3/5)*t) := by
  apply (six_reduce (by norm_num [mass_lo3] : (0:ℝ) < mass_lo3)).mpr
  intro t ht hq
  obtain ⟨y, hy, z, hz, roots⟩ := six_locate (m := mass_lo3)
    (l := root_lo3) (r := root_hi3) (by norm_num [mass_lo3])
    (by norm_num [x₂, root_lo3]) (by norm_num [root_lo3, root_hi3])
    (by norm_num [sixStationary, mass_lo3, x₁, x₂, root_lo3, root_hi3])
  rcases roots t hq with rfl | rfl
  · exact (six_small (by norm_num [mass_lo3, lo, hi]) hy).le
  · apply (six_mono (by norm_num [mass_lo3]) le_rfl ht.le hz.2).trans
    have hpoly : sixLayerRay mass_lo3 root_hi3 < taylorLower 42 exp_lo3 := by
      change profile6 mass_lo3 root_hi3 < _
      have hc := six_peak_lower_certificate
      linarith [show (0 : ℝ) < 1/10^40 by positivity]
    apply hpoly.le.trans ((taylorLower_le_exp (by norm_num [exp_lo3]) 42).trans ?_)
    apply Real.exp_le_exp.mpr
    exact (show exp_lo3 ≤ (mass_lo3/5)*root_lo3 by norm_num [exp_lo3, mass_lo3, root_lo3]).trans
      (mul_le_mul_of_nonneg_left hz.1 (by norm_num [mass_lo3]))

theorem six_upper_infeasible :
    ¬ ∀ t : ℝ, 0 ≤ t → sixLayerRay mass_hi3 t ≤ Real.exp ((mass_hi3/5)*t) := by
  intro h
  have he := exp_le_taylorUpper (by norm_num [exp_hi3] : (0:ℝ) ≤ exp_hi3)
    (by norm_num [exp_hi3] : exp_hi3 ≤ 1) (by decide : 0 < 42)
  have harg : (mass_hi3/5)*obstruction_time3 ≤ exp_hi3 := by
    norm_num [mass_hi3, obstruction_time3, exp_hi3]
  have hactual := (h obstruction_time3 (by norm_num [obstruction_time3])).trans
    ((Real.exp_le_exp.mpr harg).trans he)
  change profile6 mass_hi3 obstruction_time3 ≤ _ at hactual
  have hc := six_obstruction_upper_certificate
  linarith [show (0 : ℝ) < 1/10^40 by positivity]

theorem six_contact_printed_bounds {m t : ℝ}
    (hm : m ∈ Icc mass_lo3 mass_hi3)
    (ht : t ∈ Icc (56707828983602291775653076853799/10^32 : ℝ)
      (56707828983602291775653076853862/10^32)) (hs : sixStationary m t = 0) :
    time_lo3 < t ∧ t < time_hi3 := by
  change t ∈ Icc x₃ x₄ at ht
  have sg : sixStationary m x₁ < 0 ∧ 0 < sixStationary m x₂ ∧
      0 < sixStationary m time_lo3 ∧ sixStationary m time_hi3 < 0 := by
    refine ⟨neg_pos.mp ?_, ?_, ?_, neg_pos.mp ?_⟩
    all_goals
      apply quadratic_positive_on hm (f := fun u => _)
      all_goals first
        | norm_num [sixStationary, mass_lo3, mass_hi3, x₁, x₂, time_lo3, time_hi3] <;> done
        | dsimp [sixStationary]; ring
  obtain ⟨y, hy, z, hz, roots⟩ := six_locate
    (show 2 < m from (by norm_num [mass_lo3] : (2:ℝ) < mass_lo3).trans_le hm.1)
    (l := time_lo3) (r := time_hi3) (by norm_num [x₂, time_lo3])
    (by norm_num [time_lo3, time_hi3]) sg
  have ht_z : t = z := (roots t hs).resolve_left (by
    intro he
    have hgap : x₂ < x₃ := by norm_num [x₂, x₃]
    rw [he] at ht
    linarith [hy.2, ht.1])
  rw [ht_z] at hs ⊢
  have hlo : time_lo3 ≠ z := by
    intro he
    rw [← he] at hs
    exact (ne_of_gt sg.2.2.1) hs
  have hhi : z ≠ time_hi3 := by
    intro he
    rw [he] at hs
    exact (ne_of_lt sg.2.2.2) hs
  exact ⟨lt_of_le_of_ne hz.1 hlo, lt_of_le_of_ne hz.2 hhi⟩

/-- The two strict rational enclosures actually printed for K6 in Section 4. -/
theorem six_printed_precision :
    ∃ θ t : ℝ, mass_lo3 < θ ∧ θ < mass_hi3 ∧
      time_lo3 < t ∧ t < time_hi3 ∧
      Transcendental ℚ θ ∧ Transcendental ℚ t ∧
      (∀ m : ℝ, 2 ≤ m → m ≤ 3 →
        ((∀ u : ℝ, 0 ≤ u → sixLayerRay m u ≤ Real.exp ((m/5)*u)) ↔ m ≤ θ)) ∧
      (∀ u : ℝ, 0 < u → (sixLayerRay θ u = Real.exp ((θ/5)*u) ↔ u=t)) ∧
      sixStationary θ t = 0 := by
  obtain ⟨θ,t,θl,θu,tl,tu,hθ,ht,cls,eq,st⟩ := six_threshold_contact_precision
  have hlo : mass_lo3 ≤ θ :=
    (cls mass_lo3 (by norm_num [mass_lo3]) (by norm_num [mass_lo3])).mp six_lower_feasible
  have hhi : θ < mass_hi3 := by
    by_contra! hh
    exact six_upper_infeasible
      ((cls mass_hi3 (by norm_num [mass_hi3]) (by norm_num [mass_hi3])).mpr hh)
  have hlo_ne : mass_lo3 ≠ θ := by
    intro he
    apply hθ
    rw [← he]
    convert isAlgebraic_ratCast ℚ
      (2264506882751159879826397660778600671 / 10^36 : ℚ) using 1
    norm_num [mass_lo3]
  have htimes := six_contact_printed_bounds ⟨hlo,hhi.le⟩
    (show t ∈ Icc x₃ x₄ from ⟨tl.le,tu.le⟩) st
  exact ⟨θ,t,lt_of_le_of_ne hlo hlo_ne,hhi,htimes.1,htimes.2,hθ,ht,cls,eq,st⟩

end UnifiedPSD.PoissonNumerical
