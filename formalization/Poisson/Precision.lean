/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.Stationary

@[expose] public section
namespace PoissonRoute

private noncomputable abbrev L : ℝ := 3256263243110 / 10^12
private noncomputable abbrev k : ℝ := L/7
private noncomputable abbrev a : ℝ := (3*L-6)/35
private noncomputable abbrev b : ℝ := (3*L-8)/105
private noncomputable abbrev c : ℝ := (L-3)/105

private noncomputable abbrev cubic (A B C D x : ℝ) := A+B*x+C*x^2+D*x^3
private noncomputable abbrev slope (B C D x : ℝ) := B+2*C*x+3*D*x^2

private theorem positive_between {A B C D l r t : ℝ} (hlr : l < r) (hl : l ≤ t) (hr : t ≤ r)
    (h0 : 0 < cubic A B C D l) (h1 : 0 ≤ 3*cubic A B C D l+(r-l)*slope B C D l)
    (h2 : 0 ≤ 3*cubic A B C D r-(r-l)*slope B C D r) (h3 : 0 < cubic A B C D r) :
    0 < cubic A B C D t := by
  have hx : 0 ≤ t-l := sub_nonneg.mpr hl
  have hy : 0 ≤ r-t := sub_nonneg.mpr hr
  have id : (r-l)^3*cubic A B C D t =
      cubic A B C D l*(r-t)^3 + (3*cubic A B C D l+(r-l)*slope B C D l)*(t-l)*(r-t)^2 +
      (3*cubic A B C D r-(r-l)*slope B C D r)*(t-l)^2*(r-t) + cubic A B C D r*(t-l)^3 := by
    unfold cubic slope; ring
  have hp : 0 < (r-l)^3*cubic A B C D t := by
    rw [id]
    by_cases he : t = l
    · subst t; simp [sub_pos.mpr hlr, h0]
    · have ht : 0 < t-l := sub_pos.mpr (lt_of_le_of_ne hl (Ne.symm he))
      positivity
  exact pos_of_mul_pos_right hp (pow_nonneg (sub_nonneg.mpr hlr.le) 3)

private noncomputable abbrev A := 2*a-k^2
private noncomputable abbrev B := 3*b-k*a
private noncomputable abbrev C := 4*c-k*b
private noncomputable abbrev D := -k*c
private noncomputable abbrev l₁ : ℝ := 81868/100000
private noncomputable abbrev r₁ : ℝ := 81869/100000
private noncomputable abbrev l₂ : ℝ := 15811096541134210/10^16
private noncomputable abbrev r₂ : ℝ := 15811096541134211/10^16

private theorem isolate_roots {t : ℝ} (ht : 0 ≤ t) (h : cubic A B C D t = 0) :
    (l₁ ≤ t ∧ t ≤ r₁) ∨ (l₂ ≤ t ∧ t ≤ r₂) := by
  have neg : cubic (-A) (-B) (-C) (-D) t = 0 := by
    unfold cubic at *; linarith only [h]
  by_cases ha : t < l₁
  · have he := positive_between (A := -A) (B := -B) (C := -C) (D := -D)
        (l := 0) (r := l₁) (by norm_num [l₁]) ht ha.le (by norm_num [cubic,A,B,C,D,a,b,c,k,L])
        (by norm_num [cubic,slope,A,B,C,D,a,b,c,k,L,l₁])
        (by norm_num [cubic,slope,A,B,C,D,a,b,c,k,L,l₁])
        (by norm_num [cubic,A,B,C,D,a,b,c,k,L,l₁])
    exact (he.ne' neg).elim
  by_cases hb : t ≤ r₁
  · exact Or.inl ⟨le_of_not_gt ha,hb⟩
  by_cases hc : t < l₂
  · have he := positive_between (A := A) (B := B) (C := C) (D := D)
        (l := r₁) (r := l₂) (by norm_num [r₁,l₂]) (le_of_not_ge hb) hc.le
        (by norm_num [cubic,A,B,C,D,a,b,c,k,L,r₁])
        (by norm_num [cubic,slope,A,B,C,D,a,b,c,k,L,r₁,l₂])
        (by norm_num [cubic,slope,A,B,C,D,a,b,c,k,L,r₁,l₂])
        (by norm_num [cubic,A,B,C,D,a,b,c,k,L,l₂])
    exact (he.ne' h).elim
  right; refine ⟨le_of_not_gt hc, ?_⟩
  by_contra! hd
  have hid : cubic A B C D t = cubic A B C D r₂+slope B C D r₂*(t-r₂)+
      (C+3*D*r₂)*(t-r₂)^2+D*(t-r₂)^3 := by unfold cubic slope; ring
  have h₀ : cubic A B C D r₂ < 0 := by norm_num [cubic,A,B,C,D,a,b,c,k,L,r₂]
  have h₁ : slope B C D r₂ ≤ 0 := by norm_num [slope,B,C,D,a,b,c,k,L,r₂]
  have h₂ : C+3*D*r₂ ≤ 0 := by norm_num [C,D,a,b,c,k,L,r₂]
  have h₃ : D ≤ 0 := by norm_num [D,c,k,L]
  have hn := sub_nonneg.mpr hd.le
  linarith only [h,hid,h₀,mul_nonpos_of_nonpos_of_nonneg h₁ hn,
    mul_nonpos_of_nonpos_of_nonneg h₂ (sq_nonneg (t-r₂)),mul_nonpos_of_nonpos_of_nonneg h₃ (pow_nonneg hn 3)]

private theorem interval_check (l r : ℝ) (hs : (l=l₁ ∧ r=r₁) ∨ (l=l₂ ∧ r=r₂)) :
    1+k*r+a*r^2+b*r^3+c*r^4 ≤ Real.exp (k*l) := by
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    apply le_trans _ (Real.sum_le_exp_of_nonneg (n:=18) (show 0 ≤ _ by norm_num [k,L,l₁,l₂]))
    norm_num [Finset.sum_range_succ,Nat.factorial,a,b,c,k,L,l₁,r₁,l₂,r₂]

/-- The canonical three/four-edge law is feasible at the lower endpoint. -/
theorem eight_precision_feasible (t : ℝ) (ht : 0 ≤ t) :
    let μ : ℝ := 3256263243110/10^12
    1+μ*t/7+(3*μ-6)*t^2/35+(3*μ-8)*t^3/105+(μ-3)*t^4/105 ≤ Real.exp (μ*t/7) := by
  change eightLayerRay (3256263243110/10^12) t ≤ Real.exp ((3256263243110/10^12)*t/7)
  have h := (quartic_exp_iff_stationary k a b c (by norm_num [k,L])).mpr (by
    intro s hs hq
    have hroot : cubic A B C D s = 0 := by
      dsimp only [cubic,A,B,C,D]; linear_combination hq
    obtain hh | hh := isolate_roots hs.le hroot
    all_goals
      first
      | apply le_trans _ ((interval_check l₁ r₁ (Or.inl ⟨rfl,rfl⟩)).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh.1 (by norm_num [k,L]))))
      | apply le_trans _ ((interval_check l₂ r₂ (Or.inr ⟨rfl,rfl⟩)).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh.1 (by norm_num [k,L]))))
      gcongr <;> exact hh.2)
  convert h t ht using 1
  · dsimp [eightLayerRay,k,a,b,c,L]; ring
  · congr 1; dsimp [k,L]; ring

/-- The upper endpoint fails at a single rational activity. -/
theorem eight_precision_obstruction {μ : ℝ} (hm : μ ≤ 4) (hu : (3256263243111/10^12:ℝ) ≤ μ) :
    let t : ℝ := 1581109654/10^9
    Real.exp (μ*t/7) < 1+μ*t/7+(3*μ-6)*t^2/35+(3*μ-8)*t^3/105+(μ-3)*t^4/105 := by
  change Real.exp (μ * (1581109654/10^9) / 7) < eightLayerRay μ (1581109654/10^9)
  apply eight_layer_interval_obstruction (by norm_num : (3256263243111/10^12:ℝ)<4) hu hm
  all_goals
    apply lt_of_le_of_lt (Real.exp_bound' (n:=20) (by norm_num) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ,Nat.factorial,eightLayerRay]

end PoissonRoute
