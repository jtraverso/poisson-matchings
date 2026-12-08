module
public import Poisson.NoteTheorems
import all Poisson.Contact
import all Poisson.FinalConstruction

@[expose] public section
open Set Filter
open scoped Topology
namespace PoissonRoute

/-- The stationary cubic obtained by removing the zero at the origin from
the derivative of the exponentially normalized hitting polynomial. -/
noncomputable def eightStationaryCubic (m t : ℝ) : ℝ :=
  let k := m/((7 : ℕ) : ℝ)
  let a := (((3 : ℕ) : ℝ)*m-((6 : ℕ) : ℝ))/((35 : ℕ) : ℝ)
  let b := (((3 : ℕ) : ℝ)*m-((8 : ℕ) : ℝ))/((105 : ℕ) : ℝ)
  let c := (m-((3 : ℕ) : ℝ))/((105 : ℕ) : ℝ)
  (((2 : ℕ) : ℝ)*a-k^(2 : ℕ))+(((3 : ℕ) : ℝ)*b-k*a)*t+(((4 : ℕ) : ℝ)*c-k*b)*t^(2 : ℕ)+(-k*c)*t^(3 : ℕ)

/-- Test at the isolated outer stationary point. The interval is fixed
throughout the bisection and contains exactly one root of the cubic. -/
def eightOuterTest (m : ℝ) : Prop :=
  ∀ t ∈ Icc (((1581109654113 : ℕ) : ℝ)/((10 : ℕ) : ℝ)^(12 : ℕ)) (((1581109654177 : ℕ) : ℝ)/((10 : ℕ) : ℝ)^(12 : ℕ)),
    eightStationaryCubic m t = 0 → eightLayerRay m t ≤ Real.exp (m*t/((7 : ℕ) : ℝ))

theorem eight_outer_root_unique {m : ℝ}
    (hm : m ∈ Icc (3256263243110/10^12 : ℝ) (3256263243111/10^12)) :
    ∃! t : ℝ, t ∈ Icc (1581109654113/10^12 : ℝ) (1581109654177/10^12) ∧
      eightStationaryCubic m t = 0 := by
  have sign : 0 < contactCubic m xc ∧ 0 < -contactCubic m xd := by
    constructor <;> apply quad_pos hm (f := fun u => _)
    all_goals first | norm_num [contactCubic,ml,mr,xc,xd] <;> done
                    | dsimp [contactCubic]; ring
  have hc : Continuous (contactCubic m) := by unfold contactCubic; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num [xc,xd] : xc ≤ xd)
    hc.continuousOn (show 0 ∈ Icc _ _ from ⟨(neg_pos.mp sign.2).le,sign.1.le⟩)
  obtain ⟨y,hy,z,_,tests⟩ := critical_points hm
  have eq_z {u : ℝ} (hu : u ∈ Icc xc xd) (hz : contactCubic m u = 0) : u = z :=
    (tests u ((by norm_num [xc] : (0:ℝ)<xc).trans_le hu.1) hz).resolve_left
      (ne_of_gt (hy.2.trans_lt ((by norm_num [xb,xc] : xb<xc).trans_le hu.1)))
  exact ⟨t,⟨ht,he⟩,fun u hu => (eq_z hu.1 hu.2).trans (eq_z ht he).symm⟩

theorem eight_outer_test_iff {m : ℝ}
    (hm : m ∈ Icc (3256263243110/10^12 : ℝ) (3256263243111/10^12)) :
    eightOuterTest m ↔ ∀ t : ℝ, 0 ≤ t → eightLayerRay m t ≤ Real.exp (m*t/7) := by
  have hm' : m ∈ Icc ml mr := hm
  have rel (u : ℝ) : eightLayerRay m u = contactPoly m u := by
    unfold eightLayerRay contactPoly
    ring
  constructor
  · intro h
    simp_rw [rel, ← div_mul_eq_mul_div]
    apply (compare_stationary ((by norm_num [ml] : (0:ℝ) < ml).trans_le hm'.1)).mpr
    obtain ⟨y,hy,z,hz,tests⟩ := critical_points hm'
    intro t ht he
    rcases tests t ht he with rfl | rfl
    · exact (small_strict hm' hy).le
    · have htest := h t hz he
      norm_num at htest
      first | simpa only [rel,div_mul_eq_mul_div] using htest | simpa [rel,div_mul_eq_mul_div] using htest
  · intro h t ht _
    exact h t ((by norm_num [xc] : (0:ℝ) ≤ xc).trans ht.1)

/-- The endpoints are rational. At the midpoint the scalar comparison at
the outer root decides which half contains the optimal mass. -/
noncomputable def eightMassBracket : ℕ → ℚ × ℚ
  | 0 => (3256263243110/10^12, 3256263243111/10^12)
  | n+1 => by
    classical
    let p := eightMassBracket n
    let q := (p.1+p.2)/2
    exact if eightOuterTest q then (q,p.2) else (p.1,q)

/-- An exact limit formula for the unique mass threshold. The two rational
endpoints have width 10⁻¹² 2⁻ⁿ after n steps and converge to that threshold. -/
theorem eight_common_mean_bisection :
    ∃ θ : ℝ,
      (∀ m : ℝ, 3 ≤ m → m ≤ 4 → 
        ((∀ u : ℝ, 0 ≤ u → eightLayerRay m u ≤ Real.exp (m*u/7)) ↔ m ≤ θ)) ∧
      (∀ n : ℕ, ((eightMassBracket n).1 : ℝ) ≤ θ ∧ θ ≤ (eightMassBracket n).2 ∧
        ((eightMassBracket n).2 : ℝ) - (eightMassBracket n).1 = (1/10^12 : ℝ)*(1/2)^n) ∧
      Tendsto (fun n => ((eightMassBracket n).1 : ℝ)) atTop (𝓝 θ) ∧
      Tendsto (fun n => ((eightMassBracket n).2 : ℝ)) atTop (𝓝 θ) := by
  obtain ⟨θ,⟨lo,hi,law⟩,_⟩ := eight_uniform_law_threshold
  have scalar (m : ℝ) (hm : 3 ≤ m) (hm' : m ≤ 4) :
      (∀ u : ℝ, 0 ≤ u → eightLayerRay m u ≤ Real.exp (m*u/7)) ↔ m ≤ θ :=
    (eight_uniform_mass_criterion m hm hm').symm.trans (law m hm hm')
  let l (n : ℕ) := ((eightMassBracket n).1 : ℝ)
  let r (n : ℕ) := ((eightMassBracket n).2 : ℝ)
  have inv (n : ℕ) : ml ≤ l n ∧ l n ≤ θ ∧ θ ≤ r n ∧ r n ≤ mr ∧
      r n - l n = (1/10^12 : ℝ)*(1/2)^n := by
    induction n with
    | zero => norm_num [l,r,eightMassBracket,ml,mr] at lo hi ⊢; exact ⟨lo,hi.le⟩
    | succ n ih =>
      let q := ((eightMassBracket n).1+(eightMassBracket n).2)/2
      have eq : (q : ℝ) = (l n + r n)/2 := by simp [q,l,r]
      obtain ⟨ha,hb,hc,hd,he⟩ := ih
      have center : l n ≤ (q:ℝ) ∧ (q:ℝ) ≤ r n := by rw [eq]; constructor <;> linarith
      have hq : (q:ℝ) ∈ Icc ml mr := ⟨ha.trans center.1,center.2.trans hd⟩
      have test := (eight_outer_test_iff hq).trans (scalar q
        ((by norm_num [ml] : (3:ℝ) ≤ ml).trans hq.1) (hq.2.trans (by norm_num [mr])))
      have hwL : (q:ℝ) - l n = (1/10^12 : ℝ)*(1/2)^(n+1) := by rw [eq,pow_succ (1/2 : ℝ) n]; linarith only [he]
      have hwR : r n - (q:ℝ) = (1/10^12 : ℝ)*(1/2)^(n+1) := by rw [eq,pow_succ (1/2 : ℝ) n]; linarith only [he]
      by_cases good : eightOuterTest q
      · have hp : eightMassBracket (n+1) = (q,(eightMassBracket n).2) := ite_eq_left good
        simpa only [l,r,hp] using And.intro hq.1 ⟨test.mp good,hc,hd,hwR⟩
      · have hp : eightMassBracket (n+1) = ((eightMassBracket n).1,q) := ite_eq_right good
        simpa only [l,r,hp] using And.intro ha ⟨hb,(lt_of_not_ge (test.not.mp good)).le,hq.2,hwL⟩
  have bounds (n : ℕ) := (inv n).2
  have width : Tendsto (fun n : ℕ => (1/10^12 : ℝ)*(1/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul (1/10^12 : ℝ)
  have left : Tendsto l atTop (𝓝 θ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using (tendsto_const_nhds (x := θ)).sub width)
      tendsto_const_nhds (fun n => by change θ - _ ≤ l n; linarith only [(bounds n).2.1,(bounds n).2.2.2])
      (fun n => (bounds n).1)
  have right : Tendsto r atTop (𝓝 θ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_const_nhds (x := θ)).add width)
      (fun n => (bounds n).2.1)
      (fun n => by change r n ≤ θ + _; linarith only [(bounds n).1,(bounds n).2.2.2])
  exact ⟨θ,scalar,fun n => ⟨(bounds n).1,(bounds n).2.1,(bounds n).2.2.2⟩,left,right⟩

end PoissonRoute
