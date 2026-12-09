/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
public import Poisson.FinalConstruction

@[expose] public section
open scoped Topology
open Filter Set
namespace PoissonRoute

/-- Compare a quartic with an exponential on the entire positive ray. Their
values and first derivatives already agree at zero. Only the positive roots
of the displayed cubic can be interior maxima of the exponential ratio. -/
theorem quartic_exp_iff_stationary (k a b c : ℝ) (hk : 0 < k) :
    (∀ t : ℝ, 0 ≤ t → 1+k*t+a*t^2+b*t^3+c*t^4 ≤ Real.exp (k*t)) ↔
    (∀ t : ℝ, 0 < t →
      (2*a-k^2)+(3*b-k*a)*t+(4*c-k*b)*t^2-k*c*t^3=0 →
        1+k*t+a*t^2+b*t^3+c*t^4 ≤ Real.exp (k*t)) := by
  constructor
  · exact fun h t ht _ => h t ht.le
  intro h
  let P := fun t : ℝ => 1+k*t+a*t^2+b*t^3+c*t^4
  let Q := fun t : ℝ => (2*a-k^2)+(3*b-k*a)*t+(4*c-k*b)*t^2-k*c*t^3
  let f := fun t : ℝ => P t * Real.exp (-(k*t))
  have hf (t : ℝ) : f t ≤ 1 ↔ P t ≤ Real.exp (k*t) := by
    simp [f, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have hlim : Tendsto f atTop (𝓝 0) := by
    have term (j : ℕ) : Tendsto (fun t : ℝ => t^j * Real.exp (-(k*t))) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast,neg_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j:ℝ) k hk
    have he := ((((term 0).add ((term 1).const_mul k)).add ((term 2).const_mul a)).add
      ((term 3).const_mul b)).add ((term 4).const_mul c)
    simpa only [f,P,add_mul,mul_assoc,pow_zero,one_mul,pow_one,mul_zero,add_zero] using he
  have hder (t : ℝ) : HasDerivAt f (t * Q t * Real.exp (-(k*t))) t := by
    have t' := hasDerivAt_id' t
    have hA := ((hasDerivAt_const t (1:ℝ)).add (t'.const_mul k)).add ((t'.pow 2).const_mul a)
    have hP := (hA.add ((t'.pow 3).const_mul b)).add ((t'.pow 4).const_mul c)
    convert hP.mul ((t'.const_mul k).neg.exp) using 1
    dsimp [f,P,Q]
    ring
  intro t ht
  apply (hf t).mp
  by_contra! hbad
  obtain ⟨v,hv⟩ := eventually_atTop.mp (hlim.eventually_lt_const (by norm_num : (0:ℝ)<1))
  let B := max t v
  have hB : 0 ≤ B := ht.trans (le_max_left _ _)
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hB)
    (f := f) (by dsimp [f,P]; fun_prop)
  have ht' : 1 < f s := hbad.trans_le (isMaxOn_iff.mp hm t ⟨ht,le_max_left _ _⟩)
  have hlo : 0 < s := lt_of_le_of_ne hs.1 (by
    rintro rfl; simp [f,P] at ht')
  have hhi : s < B := lt_of_le_of_ne hs.2 (by
    rintro rfl; exact (hv _ (le_max_right t v)).not_ge ht'.le)
  have hd := (hm.isLocalMax (Icc_mem_nhds hlo hhi)).deriv_eq_zero
  rw [(hder s).deriv] at hd
  have hq : Q s = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right
    (Real.exp_pos _).ne')).resolve_left hlo.ne'
  exact ht'.not_ge ((hf s).2 (h s hlo hq))

end PoissonRoute
