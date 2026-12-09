/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
import all Poisson.ActivityOptimization
public import Poisson.ActivityOptimization

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

/-- Average the positive tests before bounding the Laplace transform of their deficits. -/
theorem eight_law_deficit_laplace {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (u : ℝ) (hu : 0 ≤ u)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i*(1+u)^((M i ∩ F).card)) ≤ Real.exp (u*∑ i, w i*((M i ∩ F).card : ℝ))) :
    let D := 4-∑ i, w i*((M i).card:ℝ)
    let d := fun e : Block 4 2 => 1/7-∑ i, if e ∈ M i then w i else 0
    (∑ e, d e) = D ∧ (∀ e, 0 ≤ d e ∧ d e ≤ 1/7) ∧
      (1+4*u/7+6*u^2/35+4*u^3/105+u^4/105) -
        (u/7+3*u^2/35+3*u^3/105+u^4/105)*D ≤
      Real.exp (u*(4/7))*(∑ σ : EightTestPerm, rowWeight σ*Real.exp (-u*∑ e ∈ rowSample σ,d e)) := by
  classical
  let μ := ∑ i, w i*((M i).card:ℝ)
  let p := fun e : EightBlock => ∑ i, if e ∈ M i then w i else 0
  let d := fun e : EightBlock => 1/7-p e
  have hds (e) : 0 ≤ d e ∧ d e ≤ 1/7 :=
    ⟨sub_nonneg.mpr (hcap e), sub_le_self _ (Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hw])⟩
  have hd : (∑ e, d e) = 4-μ := by
    have hp : (∑ e, p e) = μ := by
      simpa only [μ,Finset.inter_univ] using (eight_hit_sum_by_edges w M Finset.univ).symm
    simp only [d,Finset.sum_sub_distrib,hp]
    rw [Finset.sum_const, Finset.card_univ, eight_card_edges]
    norm_num
  refine ⟨hd,hds,?_⟩
  have lay := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (activity_row u hu _ (hM i)) (hw i)
  rw [← eight_exchange_sums] at lay
  have hlin : (∑ i, w i*(intercept u-decrement u*(4-((M i).card:ℝ)))) =
      intercept u-decrement u*(4-μ) := by
    simp_rw [show ∀ i, w i*(intercept u-decrement u*(4-((M i).card:ℝ))) =
      (intercept u-4*decrement u)*w i+decrement u*(w i*((M i).card:ℝ)) by intro i; ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn]
    dsimp [μ]; ring
  rw [hlin] at lay
  have per (σ : EightTestPerm) :
      (∑ i, w i*(1+u)^((M i ∩ rowSample σ).card)) ≤
      Real.exp (u*(4/7))*Real.exp (-u*∑ e ∈ rowSample σ,d e) := by
    have hmean := eight_hit_sum_by_edges w M (rowSample σ)
    have hcard := unorderedPartition_card (by decide : 0 < 2) (rowSample_partition σ)
    have hD : (∑ e ∈ rowSample σ,d e) = 4/7-∑ i, w i*((M i ∩ rowSample σ).card:ℝ) := by
      simp only [d, Finset.sum_sub_distrib, hmean, Finset.sum_const, hcard]
      norm_num [p]
    rw [← Real.exp_add, hD, show u*(4/7)+ -u*(4/7-∑ i, w i*((M i ∩ rowSample σ).card:ℝ)) =
      u*∑ i, w i*((M i ∩ rowSample σ).card:ℝ) by ring]
    exact htest _ (rowSample_partition σ)
  have htest' := Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
    mul_le_mul_of_nonneg_left (per σ) (show 0 ≤ rowWeight σ by unfold rowWeight; positivity)
  simp_rw [show ∀ σ : EightTestPerm, rowWeight σ*(Real.exp (u*(4/7))*Real.exp (-u*∑ e ∈ rowSample σ,d e))
    = Real.exp (u*(4/7))*(rowWeight σ*Real.exp (-u*∑ e ∈ rowSample σ,d e)) by intro σ; ring,
    ← Finset.mul_sum] at htest'
  exact lay.trans htest'

/-- The deficit profile keeps the exact sum of individual Laplace activities. -/
theorem eight_exact_deficit_profile {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (u : ℝ) (hu : 0 ≤ u)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i*(1+u)^((M i ∩ F).card)) ≤ Real.exp (u*∑ i, w i*((M i ∩ F).card : ℝ))) :
    let D := 4-∑ i, w i*((M i).card:ℝ)
    let d := fun e : Block 4 2 => 1/7-∑ i, if e ∈ M i then w i else 0
    let z := ∑ e, (1-Real.exp (-u*d e))
    (∑ e, d e) = D ∧ (∀ e, 0 ≤ d e ∧ d e ≤ 1/7) ∧
      (1+4*u/7+6*u^2/35+4*u^3/105+u^4/105) -
        (u/7+3*u^2/35+3*u^3/105+u^4/105)*D ≤
      Real.exp (u*(4/7))*(1-z/7+3*z^2/280-z^3/1680+z^4/26880) := by
  obtain ⟨hs,hd,h⟩ := eight_law_deficit_laplace w M hw hn hM hcap u hu htest
  exact ⟨hs,hd,h.trans (mul_le_mul_of_nonneg_left
    (eight_weighted_laplace_upper _ (fun e => (hd e).1) u hu) (Real.exp_pos _).le)⟩

/-- Two secants improve a single box secant whenever the total is separated
from an integral multiple of the cap. The split counts coordinates above r. -/
theorem box_two_secant_budget {E : Type*} [Fintype E] (d : E → ℝ)
    (f : ℝ → ℝ) (c r b l h : ℝ) (k : ℕ)
    (hc : 0 ≤ c) (hl : 0 ≤ l) (hh : 0 ≤ h) (hd : ∀ e, 0 ≤ d e ∧ d e ≤ c)
    (hlo : ∀ x, 0 ≤ x → x ≤ r → (b+l)*x ≤ f x)
    (hhi : ∀ x, r ≤ x → x ≤ c → b*x+h*(c-x) ≤ f x) :
    let D := ∑ e, d e
    b*D + min (l*(D-k*c)) (h*((k+1)*c-D)) ≤ ∑ e, f (d e) := by
  classical
  let S := Finset.univ.filter fun e => r < d e
  let y := fun e => if r < d e then c else 0
  have hy : ∑ e, y e = (S.card:ℝ)*c := by simp [y,S,←Finset.sum_filter]
  have each (e) : b*d e+l*(d e-y e) ≤ f (d e) ∧ b*d e+h*(y e-d e) ≤ f (d e) := by
    by_cases hp : r < d e
    · have H := hhi _ hp.le (hd e).2
      have H' := mul_nonneg hh (sub_nonneg.mpr (hd e).2)
      have H'' := mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr (hd e).2)
      simp only [y,ite_eq_left hp]
      exact ⟨by linarith only [H,H',H''], H⟩
    · have H := hlo _ (hd e).1 (le_of_not_gt hp)
      have H' := mul_nonneg hl (hd e).1
      have H'' := mul_nonneg hh (hd e).1
      simp only [y,ite_eq_right hp,sub_zero,zero_sub,mul_neg]
      exact ⟨by linarith only [H], by linarith only [H,H',H'']⟩
  dsimp only
  by_cases hk : S.card ≤ k
  · have hb := Finset.sum_le_sum (s := Finset.univ) fun e _ => (each e).1
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib,hy] at hb
    apply le_trans (add_le_add_right (min_le_left _ _) _) _
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hl) _) hb
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hc
  · have hb := Finset.sum_le_sum (s := Finset.univ) fun e _ => (each e).2
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib,hy] at hb
    apply le_trans (add_le_add_right (min_le_right _ _) _) _
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hh) _) hb
    apply mul_le_mul_of_nonneg_right _ hc
    exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hk)

private theorem chord_affine (u l r A B t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : A*l+B ≤ 1-Real.exp (-u*l)) (hr : A*r+B ≤ 1-Real.exp (-u*r)) :
    A*((1-t)*l+t*r)+B ≤ 1-Real.exp (-u*((1-t)*l+t*r)) := by
  have hs := convexOn_exp.2 (Set.mem_univ (-u*l)) (Set.mem_univ (-u*r))
    (sub_nonneg.mpr ht') ht (show 1-t+t=1 by ring)
  simp only [smul_eq_mul] at hs
  rw [show (1-t)*(-u*l)+t*(-u*r) = -u*((1-t)*l+t*r) by ring] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hr ht]

private noncomputable abbrev b : ℝ := 1814272/1000000
private noncomputable abbrev low : ℝ := 587/10000
private noncomputable abbrev high : ℝ := 2054/10000

private theorem kink_lower : (b+low)*(1/9) ≤ 1-Real.exp (-(21/10:ℝ)*(1/9)) := by
  rw [show (-(21/10):ℝ)*(1/9) = -(7/30) by norm_num,Real.exp_neg]
  have hp := Real.sum_le_exp_of_nonneg (show 0 ≤ (7/30:ℝ) by norm_num) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at hp
  have he : 1 ≤ (1-(b+low)*(1/9))*Real.exp (7/30) := by
    dsimp [b,low]; linarith only [hp]
  have he' := (div_le_iff₀ (Real.exp_pos _)).mpr he
  rw [← one_div] 
  linarith only [he']

private theorem first_secant (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/9) :
    (b+low)*x ≤ 1-Real.exp (-(21/10)*x) := by
  have h := chord_affine (21/10) 0 (1/9) (b+low) 0 (9*x)
    (by positivity) (by linarith) (by norm_num) (by simpa using kink_lower)
  simpa only [mul_zero,zero_add,add_zero,show 9*x*(1/9)=x by ring] using h

private theorem second_secant (x : ℝ) (hx : 1/9 ≤ x) (hx' : x ≤ 1/7) :
    b*x+high*(1/7-x) ≤ 1-Real.exp (-(21/10)*x) := by
  have hr : (b-high)*(1/7)+high/7 ≤ 1-Real.exp (-(21/10)*(1/7)) := by
    have he := tuned_endpoints.1
    change Real.exp (-(21/10:ℝ)/7) ≤ 1-b/7 at he
    rw [show (-(21/10):ℝ)*(1/7) = -(21/10)/7 by ring]
    linarith only [he]
  have hl : (b-high)*(1/9)+high/7 ≤ 1-Real.exp (-(21/10)*(1/9)) :=
    le_trans (by norm_num [b,high,low] : (b-high)*(1/9)+high/7 ≤ (b+low)*(1/9)) kink_lower
  have h := chord_affine (21/10) (1/9) (1/7) (b-high) (high/7) ((63/2)*(x-1/9))
    (by linarith) (by linarith) hl hr
  rw [show (1-63/2*(x-1/9))*(1/9)+(63/2)*(x-1/9)*(1/7)=x by ring] at h
  linarith only [h]

private noncomputable abbrev P (s : ℝ) : ℝ := 1-s/7+3*s^2/280-s^3/1680+s^4/26880

private theorem profile_decreases {s z : ℝ} (hs : 0 ≤ s) (hsz : s ≤ z) (hz : z ≤ 2) :
    P z ≤ P s := by
  have h0 := hs.trans hsz
  have h2 := hsz.trans hz
  have cub (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (ha' : a ≤ 2) (hb' : b ≤ 2) (hc' : c ≤ 2) : a*b*c ≤ 8 := by
    calc
      a*b*c ≤ 2*2*2 := by gcongr
      _ = 8 := by norm_num
  have slope : 0 ≤ 1/7-3*(z+s)/280+(z^2+z*s+s^2)/1680 -
      (z*z*z+z*z*s+z*s*s+s*s*s)/26880 := by
    linarith only [hz,h2,sq_nonneg z,sq_nonneg s,mul_nonneg h0 hs,
      cub z z z h0 h0 h0 hz hz hz, cub z z s h0 h0 hs hz hz h2,
      cub z s s h0 hs hs hz h2 h2, cub s s s hs hs hs h2 h2 h2]
  have H := mul_nonneg (sub_nonneg.mpr hsz) slope
  dsimp [P]; linarith only [H]

private theorem sharp_profile_affine_bound {D s S : ℝ} (hs : 0 ≤ s) (hsS : s ≤ S)
    (hpoly : (174701/50000:ℝ)-(56391/50000)*D ≤ (3320117/1000000)*P s) :
    (174701/50000:ℝ)-(56391/50000)*D ≤ (3320117/1000000)*
      (1-s/7+3*(S*s)/280-(3*S^2*s-2*S^3)/1680+(S^3*s)/26880) := by
  obtain ⟨h₂,h₃,h₄⟩ := quartic_interval_bounds hs hsS
  dsimp [P] at hpoly
  linarith only [hpoly,h₂,h₃,h₄]

namespace CertoArithmetic

/-- Certo-Math 0.40.0 exact low-branch endpoint margin b818e95705eebd6c. -/
theorem certo_eight_two_secant_low (D : ℝ)
    (deficit_cap : (-1079/2000 : ℚ) + D ≤ 0)
    : (30523741604724035837214681595564007402279786337/192080000000000000000000000000000000000000000000 : ℚ) + (-28288917149883258421885710468548663023428903/96040000000000000000000000000000000000000000 : ℚ) * D ≥ 0 := by
  linarith only [deficit_cap]

/-- Certo-Math 0.40.0 exact high-branch endpoint margin 2e0c0d2583e5e8c4. -/
theorem certo_eight_two_secant_high (D : ℝ)
    (deficit_cap : (-1079/2000 : ℚ) + D ≤ 0)
    : (8006184326120932990329954165614848511811368371/36015000000000000000000000000000000000000000000 : ℚ) + (-7420004009379919360824795334212093152744549/18007500000000000000000000000000000000000000 : ℚ) * D ≥ 0 := by
  linarith only [deficit_cap]

end CertoArithmetic

/-- One positive activity on the 105 perfect supports; the two-secant
deficit estimate is strict enough to improve the universal mass bound. -/
theorem eight_capped_mass_two_secants {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i*(31/10:ℝ)^((M i ∩ F).card)) ≤ Real.exp ((21/10)*∑ i, w i*((M i ∩ F).card : ℝ))) :
    (∑ i, w i*((M i).card : ℝ)) < 6921/2000 := by
  classical
  let μ := ∑ i, w i*((M i).card : ℝ)
  let D := 4-μ
  let d := fun e : Block 4 2 => 1/7-∑ i, if e ∈ M i then w i else 0
  let z := ∑ e, (1-Real.exp (-(21/10)*d e))
  have pre := eight_exact_deficit_profile w M hw hn hM hcap (21/10) (by norm_num)
    (by norm_num only [show (1+21/10:ℝ)=31/10 by norm_num]; exact htest)
  obtain ⟨hD,hd,hP⟩ := pre
  change (∑ e,d e) = D at hD
  change ∀ e, 0 ≤ d e ∧ d e ≤ 1/7 at hd
  change _ - _*D ≤ Real.exp ((21/10)*(4/7))*P z at hP
  norm_num1 at hP
  change (174701/50000:ℝ)-(56391/50000)*D ≤ Real.exp (6/5)*P z at hP
  have hh := eight_capped_poisson_mass_activity_twenty_one_tenths w M hw hn hM hcap htest
  change μ < 346741/100000 at hh
  change μ < 6921/2000
  by_contra! hbad
  have h₀ : 53259/100000 < D := by dsimp [D]; linarith only [hh]
  have h₁ : D ≤ 1079/2000 := by dsimp [D]; linarith only [hbad]
  have hz₂ : z ≤ 2 := by
    have hz := Finset.sum_le_sum (s := Finset.univ) fun e _ => 
      (show 1-Real.exp (-(21/10)*d e) ≤ (21/10)*d e by
        linarith only [Real.add_one_le_exp (-(21/10)*d e)])
    rw [← Finset.mul_sum,hD] at hz
    change (∑ e, (1-Real.exp (-(21/10)*d e))) ≤ 2
    linarith only [hz,h₁]
  have hPpos : 0 ≤ P z := by
    have ht := eight_weighted_laplace_upper d (fun e => (hd e).1) (21/10) (by norm_num)
    apply le_trans _ ht
    exact Finset.sum_nonneg fun σ _ => mul_nonneg (by unfold rowWeight; positivity) (Real.exp_pos _).le
  have hcap' := tuned_endpoints.2
  change Real.exp ((21/10:ℝ)*(4/7)) ≤ 3320117/1000000 at hcap'
  norm_num1 at hcap'
  have hp := hP.trans (mul_le_mul_of_nonneg_right hcap' hPpos)
  have hs := box_two_secant_budget d (fun x => 1-Real.exp (-(21/10)*x))
    (1/7) (1/9) b low high 3 (by norm_num) (by norm_num [low]) (by norm_num [high]) hd
    first_secant second_secant
  dsimp only at hs
  rw [hD] at hs
  change b*D+min (low*(D-3*(1/7))) (high*((3+1)*(1/7)-D)) ≤ z at hs
  let gain₁ := fun t : ℝ => b*t+low*(t-3*(1/7))
  let gain₂ := fun t : ℝ => b*t+high*((3+1)*(1/7)-t)
  have finish (s S) (hs0 : 0 ≤ s) (hsz : s ≤ z) (hsS : s ≤ S) :=
    sharp_profile_affine_bound hs0 hsS (hp.trans (mul_le_mul_of_nonneg_left (profile_decreases hs0 hsz hz₂)
      (by norm_num : 0 ≤ (3320117/1000000:ℝ))))
  by_cases H : low*(D-3*(1/7)) ≤ high*((3+1)*(1/7)-D)
  · rw [min_eq_left H] at hs
    have h := finish (gain₁ D) (gain₁ (1079/2000))
      (by dsimp [gain₁,b,low]; linarith only [h₀]) hs
      (by dsimp [gain₁,b,low]; linarith only [h₁])
    have cert := CertoArithmetic.certo_eight_two_secant_low D (by norm_num; linarith only [h₁])
    norm_num at cert
    dsimp [gain₁,b,low] at h
    linarith only [h,cert]
  · rw [min_eq_right (le_of_not_ge H)] at hs
    have h := finish (gain₂ D) (gain₂ (1079/2000))
      (by dsimp [gain₂,b,high]; linarith only [h₀]) hs
      (by dsimp [gain₂,b,high]; linarith only [h₁])
    have cert := CertoArithmetic.certo_eight_two_secant_high D (by norm_num; linarith only [h₁])
    norm_num at cert
    dsimp [gain₂,b,high] at h
    linarith only [h,cert]

end PoissonRoute
