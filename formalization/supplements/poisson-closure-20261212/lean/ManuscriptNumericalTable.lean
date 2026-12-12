import NumericalOptima
import Poisson.FourMass
import Poisson.GeneralMassProfile

set_option maxHeartbeats 0
set_option maxRecDepth 100000
open PoissonRoute UnifiedPSD.GraphEvenClique UnifiedPSD.PoissonNumerical
namespace UnifiedPSD.PoissonManuscriptInterfaces

noncomputable def manuscriptQuadraticBound (r : ℕ) : ℝ :=
  (r:ℝ)-1+1/(2+Real.sqrt (2+1/((r:ℝ)-1)))

theorem manuscript_quadratic_bound_identity {r : ℕ} (hr : 2 ≤ r) :
    manuscriptQuadraticBound r =
      r-(Real.sqrt (((r:ℝ)-1)*(2*r-1))-1)/(2*r-3) := by
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hk : 0 < (r:ℝ)-1 := by linarith
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ (2+1/((r:ℝ)-1) : ℝ))
  have hs : ((r:ℝ)-1)*(Real.sqrt (2+1/((r:ℝ)-1)))^2 = 2*((r:ℝ)-1)+1 := by
    rw [hsq]
    field_simp [hk.ne']
  have hroot : Real.sqrt (((r:ℝ)-1)*(2*r-1)) =
      ((r:ℝ)-1)*Real.sqrt (2+1/((r:ℝ)-1)) := by
    have he : ((r:ℝ)-1)*(2*r-1) = ((r:ℝ)-1)^2*(2+1/((r:ℝ)-1)) := by
      field_simp [hk.ne']
      ring
    rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos hk]
  unfold manuscriptQuadraticBound
  rw [hroot]
  have hd : (2*(r:ℝ)-3) ≠ 0 := by linarith
  generalize ha : Real.sqrt (2+1/((r:ℝ)-1)) = a at hs ⊢
  have he : 2+a ≠ 0 := by rw [←ha]; positivity
  have hd2 : (r:ℝ)*2-3 ≠ 0 := by linarith
  field_simp [hd,hd2,he]
  all_goals nlinarith only [hs]

theorem optimal_mass_lt_manuscript_quadratic_bound {r : ℕ} (hr : 3 ≤ r) :
    theta r (by omega) < manuscriptQuadraticBound r := by
  have htheta := theta_spec r (by omega : 2 ≤ r)
  have hpass := (general_common_mean_mass_iff (by omega : 2 ≤ r)
    htheta.1.1.le htheta.1.2.le).mp htheta.2.1
  rw [manuscript_quadratic_bound_identity (by omega : 2 ≤ r)]
  exact general_pass_lt_quadratic_bound hr htheta.1.1.le htheta.1.2.le hpass

theorem general_ray_two (m t : ℝ) :
    generalLayerRay 2 m t = 1+m*t/3+(m-1)*t^2/3 := by
  norm_num [generalLayerRay,blockProfile,Finset.sum_range_succ,
    Finset.prod_range_succ,Nat.choose]
  ring

theorem actual_four_vertex_optimum :
    theta 2 (by decide) = 3-Real.sqrt 3 ∧
      ∀ t : ℝ, 0 < t → generalLayerRay 2 (theta 2 (by decide)) t <
        Real.exp (theta 2 (by decide)*t/3) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs0 := Real.sqrt_nonneg (3:ℝ)
  have hlo : (1:ℝ) ≤ 3-Real.sqrt 3 := by nlinarith
  have hhi : 3-Real.sqrt 3 ≤ (2:ℝ) := by nlinarith
  have hident : 3-Real.sqrt 3 = theta 2 (by decide) :=
    classification_eq_theta 2 (by decide) (by norm_num; linarith only [hlo]) hhi (by
      intro z hzlo hzhi
      have hzlo' : (1:ℝ) ≤ z := by norm_num at hzlo; linarith only [hzlo]
      have h := (four_layer_optimal_mass hzlo' hzhi).1
      simpa only [general_ray_two,Nat.cast_ofNat,
        show (2*(2:ℝ)-1)=3 by norm_num] using h)
  refine ⟨hident.symm,?_⟩
  intro t ht
  rw [←hident,general_ray_two]
  exact (four_layer_optimal_mass hlo hhi).2 le_rfl t ht

theorem quadratic_bound_two :
    manuscriptQuadraticBound 2 = 3-Real.sqrt 3 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  norm_num [manuscriptQuadraticBound]
  have hd : (2+Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  field_simp [hd]
  nlinarith only [hs]

theorem decimal_rounding_of_enclosure {x l u c ε : ℝ}
    (hl : l < x) (hu : x < u) (hcl : c-ε < l) (hcu : u < c+ε) :
    |x-c| < ε := by
  rw [abs_lt]
  constructor <;> linarith only [hl,hu,hcl,hcu]

theorem six_and_eight_mass_contact_rounding :
    ∃ t₃ t₄ : ℝ, 0 < t₃ ∧ 0 < t₄ ∧
      generalLayerRay 3 (theta 3 (by decide)) t₃ = Real.exp (theta 3 (by decide)/5*t₃) ∧
      generalLayerRay 4 (theta 4 (by decide)) t₄ = Real.exp (theta 4 (by decide)/7*t₄) ∧
      |theta 3 (by decide)-(2264507/10^6 : ℝ)| < (1/(2*10^6) : ℝ) ∧
      |t₃-(567078/10^6 : ℝ)| < (1/(2*10^6) : ℝ) ∧
      |theta 4 (by decide)-(3256263/10^6 : ℝ)| < (1/(2*10^6) : ℝ) ∧
      |t₄-(1581110/10^6 : ℝ)| < (1/(2*10^6) : ℝ) := by
  obtain ⟨t₃,m₃l,m₃u,t₃l,t₃u,h₃,_,_⟩ := actual_k6_printed_precision
  obtain ⟨t₄,m₄l,m₄u,t₄l,t₄u,h₄,_,_⟩ := actual_k8_printed_precision
  refine ⟨t₃,t₄,
    (by norm_num [time_lo3] : (0:ℝ) < time_lo3).trans t₃l,
    (by norm_num [time_lo4] : (0:ℝ) < time_lo4).trans t₄l,h₃,h₄,?_,?_,?_,?_⟩
  · exact decimal_rounding_of_enclosure m₃l m₃u
      (by norm_num [mass_lo3]) (by norm_num [mass_hi3])
  · exact decimal_rounding_of_enclosure t₃l t₃u
      (by norm_num [time_lo3]) (by norm_num [time_hi3])
  · exact decimal_rounding_of_enclosure m₄l m₄u
      (by norm_num [mass_printed_lo4]) (by norm_num [mass_printed_hi4])
  · exact decimal_rounding_of_enclosure t₄l t₄u
      (by norm_num [time_lo4]) (by norm_num [time_hi4])

theorem quadratic_bound_table_rounding :
    |manuscriptQuadraticBound 3-(2279241/10^6 : ℝ)| < (1/(2*10^6) : ℝ) ∧
    |manuscriptQuadraticBound 4-(3283485/10^6 : ℝ)| < (1/(2*10^6) : ℝ) := by
  constructor
  · have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/2)
    have hs0 := Real.sqrt_nonneg (5/2 : ℝ)
    have hl : (158113883/10^8:ℝ) < Real.sqrt (5/2) := by nlinarith
    have hu : Real.sqrt (5/2) < (158113884/10^8:ℝ) := by nlinarith
    have hd : (0:ℝ) < 2+Real.sqrt (5/2) := by positivity
    have hL : (2279241/10^6:ℝ)-2-1/(2*10^6) < 1/(2+Real.sqrt (5/2)) :=
      (lt_div_iff₀ hd).mpr (by nlinarith only [hu])
    have hU : 1/(2+Real.sqrt (5/2)) < (2279241/10^6:ℝ)-2+1/(2*10^6) :=
      (div_lt_iff₀ hd).mpr (by nlinarith only [hl])
    norm_num [manuscriptQuadraticBound]
    norm_num at hL hU
    rw [abs_lt]
    constructor <;> linarith only [hL,hU]
  · have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7/3)
    have hs0 := Real.sqrt_nonneg (7/3 : ℝ)
    have hl : (152752523/10^8:ℝ) < Real.sqrt (7/3) := by nlinarith
    have hu : Real.sqrt (7/3) < (152752524/10^8:ℝ) := by nlinarith
    have hd : (0:ℝ) < 2+Real.sqrt (7/3) := by positivity
    have hL : (3283485/10^6:ℝ)-3-1/(2*10^6) < 1/(2+Real.sqrt (7/3)) :=
      (lt_div_iff₀ hd).mpr (by nlinarith only [hu])
    have hU : 1/(2+Real.sqrt (7/3)) < (3283485/10^6:ℝ)-3+1/(2*10^6) :=
      (div_lt_iff₀ hd).mpr (by nlinarith only [hl])
    norm_num [manuscriptQuadraticBound]
    norm_num at hL hU
    rw [abs_lt]
    constructor <;> linarith only [hL,hU]

end UnifiedPSD.PoissonManuscriptInterfaces
