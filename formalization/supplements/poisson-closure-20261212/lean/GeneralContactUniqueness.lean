import GeneralMassContact
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

open scoped BigOperators

namespace UnifiedPSD.GeneralContactUniqueness

open Polynomial PoissonRoute GraphEvenClique GeneralMassContact Set

lemma signVariations_cons_nonpos (a : ℝ) (l : List ℝ) (ha : a ≤ 0)
    (hl : ∀ x ∈ l, x ≤ 0) : List.signVariations (a :: l) = 0 := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    have hb : b ≤ 0 := hl b (by simp)
    have htail : ∀ x ∈ l, x ≤ 0 := fun x hx => hl x (by simp [hx])
    by_cases ha0 : a = 0
    · subst a
      simpa using ih b hb htail
    by_cases hb0 : b = 0
    · subst b
      simpa using ih a ha htail
    rw [List.signVariations_cons_cons_of_ne_zero l ha0 hb0, ih b hb htail]
    have hasa : SignType.sign a = -1 := sign_eq_neg_one_iff.mpr (lt_of_le_of_ne ha ha0)
    have hasb : SignType.sign b = -1 := sign_eq_neg_one_iff.mpr (lt_of_le_of_ne hb hb0)
    simp [hasa, hasb]

lemma signVariations_nonpos (l : List ℝ) (hl : ∀ x ∈ l, x ≤ 0) :
    l.signVariations = 0 := by
  cases l with
  | nil => simp
  | cons a l =>
    exact signVariations_cons_nonpos a l (hl a (by simp))
      (fun x hx => hl x (by simp [hx]))

lemma signVariations_cons_le_one (a : ℝ) (l : List ℝ)
    (h : (a :: l).Pairwise (fun x y => x < 0 → y ≤ 0)) :
    (a :: l).signVariations ≤ 1 := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    have hhead := (List.pairwise_cons.mp h).1
    have htail := (List.pairwise_cons.mp h).2
    by_cases ha0 : a = 0
    · subst a
      simpa using ih b htail
    by_cases hb0 : b = 0
    · subst b
      rw [List.signVariations_cons_zero_cons]
      exact ih a (List.pairwise_cons.mpr
        ⟨fun x hx => hhead x (by simp [hx]), (List.pairwise_cons.mp htail).2⟩)
    by_cases ha : a < 0
    · rw [signVariations_cons_nonpos a (b :: l) ha.le (fun x hx => hhead x hx ha)]
      omega
    by_cases hb : b < 0
    · have hz : (b :: l).signVariations = 0 :=
        signVariations_cons_nonpos b l hb.le
          (fun x hx => (List.pairwise_cons.mp htail).1 x hx hb)
      rw [List.signVariations_cons_cons_of_ne_zero l ha0 hb0, hz]
      split_ifs <;> omega
    · have hasa : SignType.sign a = 1 := sign_eq_one_iff.mpr (lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm ha0))
      have hasb : SignType.sign b = 1 := sign_eq_one_iff.mpr (lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm hb0))
      simpa [List.signVariations_cons_cons_of_ne_zero l ha0 hb0, hasa, hasb] using ih b htail

lemma signVariations_le_one (l : List ℝ)
    (h : l.Pairwise (fun x y => x < 0 → y ≤ 0)) : l.signVariations ≤ 1 := by
  cases l with
  | nil => simp
  | cons a l => exact signVariations_cons_le_one a l h

lemma polynomial_signVariations_le_one (P : ℝ[X])
    (h : ∀ i j : ℕ, i < j → P.coeff j < 0 → P.coeff i ≤ 0) :
    P.signVariations ≤ 1 := by
  apply signVariations_le_one
  unfold coeffList
  rw [List.pairwise_map, List.pairwise_reverse]
  exact (List.pairwise_lt_range (n := P.degree.succ)).imp (fun hij => h _ _ hij)

noncomputable def profilePolynomial (r : ℕ) (d : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (r + 1), monomial j (layerMoment r d j / (j.factorial : ℝ))

noncomputable def contactPolynomial (r : ℕ) (d : ℝ) : ℝ[X] :=
  (profilePolynomial r d).derivative -
    C (((r : ℝ) - d) / (2 * r - 1)) * profilePolynomial r d

theorem profilePolynomial_coeff (r j : ℕ) (d : ℝ) :
    (profilePolynomial r d).coeff j =
      if j ≤ r then layerMoment r d j / (j.factorial : ℝ) else 0 := by
  classical
  simp [profilePolynomial, coeff_monomial, Finset.sum_ite_eq']

theorem profilePolynomial_eval (r : ℕ) (d t : ℝ) :
    (profilePolynomial r d).eval t = layerProfile r d t := by
  classical
  simp only [profilePolynomial, eval_finsetSum, eval_monomial, layerProfile]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem contactPolynomial_coeff_lt {r j : ℕ} (hj : j < r) (d : ℝ) :
    (contactPolynomial r d).coeff j =
      (layerMoment r d (j + 1) - (((r : ℝ) - d) / (2 * r - 1)) *
        layerMoment r d j) / (j.factorial : ℝ) := by
  rw [contactPolynomial, coeff_sub, coeff_derivative, coeff_C_mul,
    profilePolynomial_coeff, profilePolynomial_coeff]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.factorial_succ, Nat.cast_mul]
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  have hj0 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem contactPolynomial_coeff_top (r : ℕ) (d : ℝ) :
    (contactPolynomial r d).coeff r =
      -((((r : ℝ) - d) / (2 * r - 1)) * layerMoment r d r / (r.factorial : ℝ)) := by
  simp [contactPolynomial, coeff_derivative, profilePolynomial_coeff]
  ring

theorem contactPolynomial_degree_le (r : ℕ) (d : ℝ) :
    (contactPolynomial r d).natDegree ≤ r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [contactPolynomial, coeff_derivative, profilePolynomial_coeff, not_le.mpr hj,
    show ¬ j + 1 ≤ r by omega]

theorem layerBase_positive {r j : ℕ} (hj : j ≤ r) : 0 < layerBase r j := by
  unfold layerBase
  apply Finset.prod_pos
  intro i hi
  have hiR : (i : ℝ) + 1 ≤ r := by
    have hiN : i + 1 ≤ r := by have := Finset.mem_range.mp hi; omega
    exact_mod_cast hiN
  exact div_pos (by linarith) (by linarith)

theorem layerMoment_positive {r j : ℕ} (hr : 0 < r) (hj : j ≤ r)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < layerMoment r d j := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hjR : (j : ℝ) ≤ r := by exact_mod_cast hj
  apply mul_pos (layerBase_positive hj)
  apply sub_pos.mpr
  rw [div_lt_one hrR]
  calc
    (j : ℝ) * d ≤ r * d := mul_le_mul_of_nonneg_right hjR hd0
    _ < r := by nlinarith

theorem contactPolynomial_top_negative {r : ℕ} (hr : 2 ≤ r)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    (contactPolynomial r d).coeff r < 0 := by
  rw [contactPolynomial_coeff_top]
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hm := layerMoment_positive (show 0 < r by omega) (le_refl r) hd0 hd1
  exact neg_neg_of_pos (div_pos (mul_pos (div_pos (by linarith) (by linarith)) hm)
    (by positivity))

theorem contactPolynomial_natDegree {r : ℕ} (hr : 2 ≤ r)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    (contactPolynomial r d).natDegree = r := by
  apply le_antisymm (contactPolynomial_degree_le r d)
  exact le_natDegree_of_ne_zero (ne_of_lt (contactPolynomial_top_negative hr hd0 hd1))

theorem contactPolynomial_coeff_zero {r : ℕ} (hr : 2 ≤ r) (d : ℝ) :
    (contactPolynomial r d).coeff 0 = 0 := by
  rw [contactPolynomial_coeff_lt (by omega : 0 < r), first_moment r hr]
  simp [layerMoment, layerBase]

theorem contactPolynomial_coeff_neg_iff {r j : ℕ} (hj0 : 0 < j) (hjr : j < r)
    (d : ℝ) :
    (contactPolynomial r d).coeff j < 0 ↔ layerSign r d j < 0 := by
  have hjR : (j : ℝ) + 1 ≤ r := by exact_mod_cast hjr
  have hjR0 : (0 : ℝ) < j := by exact_mod_cast hj0
  have hscale : 0 < (r : ℝ) * (2 * r - 1) * (2 * r - 1 - 2 * j) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hbase : 0 < layerBase r j * j := mul_pos (layerBase_positive hjr.le) hjR0
  have hid := layer_moment_difference hjr d
  rw [contactPolynomial_coeff_lt hjr]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < j.factorial), zero_mul]
  constructor
  · intro hn
    have hh := mul_neg_of_pos_of_neg hscale hn
    rw [hid] at hh
    exact neg_of_mul_neg_right hh hbase.le
  · intro hn
    have hh := mul_neg_of_pos_of_neg hbase hn
    rw [← hid] at hh
    exact neg_of_mul_neg_right hh hscale.le

theorem contactPolynomial_signVariations_le_two {r : ℕ} (hr : 2 ≤ r)
    {d : ℝ} (hdhalf : 1 / 2 < d) (hd1 : d < 1) :
    (contactPolynomial r d).signVariations ≤ 2 := by
  have hd0 : 0 ≤ d := by linarith
  have hdeg := contactPolynomial_natDegree hr hd0 hd1
  have hone : (contactPolynomial r d).eraseLead.signVariations ≤ 1 := by
    apply polynomial_signVariations_le_one
    intro i j hij hjneg
    have hjr : j < r := by
      by_contra! hjge
      rcases eq_or_lt_of_le hjge with hj | hj
      · subst j
        rw [eraseLead_coeff, hdeg, ite_eq_left rfl] at hjneg
        linarith
      · rw [eraseLead_coeff_of_ne _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)] at hjneg
        linarith
    have hjsign : layerSign r d j < 0 := by
      rw [eraseLead_coeff_of_ne _ (by omega)] at hjneg
      exact (contactPolynomial_coeff_neg_iff (by omega) hjr d).mp hjneg
    rw [eraseLead_coeff_of_ne _ (by omega)]
    by_cases hi0 : i = 0
    · subst i
      rw [contactPolynomial_coeff_zero hr]
    · have hmono := layer_sign_strictMono (r := (r : ℝ)) hdhalf
        (show (i : ℝ) < j by exact_mod_cast hij)
      exact ((contactPolynomial_coeff_neg_iff (by omega) (by omega) d).mpr
        (hmono.trans hjsign)).le
  exact (signVariations_le_eraseLead_succ _).trans (by omega)

theorem no_three_positive_roots {P : ℝ[X]} (hP : P ≠ 0)
    (hcount : P.roots.countP (0 < ·) ≤ 2)
    {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hxe : P.eval x = 0) (hye : P.eval y = 0) (hze : P.eval z = 0) : False := by
  classical
  have hm : (x ::ₘ y ::ₘ z ::ₘ (0 : Multiset ℝ)) ≤ P.roots := by
    apply (Multiset.le_iff_subset (by simp [hxy.ne, hyz.ne, (hxy.trans hyz).ne])).mpr
    intro t ht
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (mem_roots hP).mpr hxe
    · exact (mem_roots hP).mpr hye
    · exact (mem_roots hP).mpr hze
  have hc := Multiset.countP_le_of_le (p := fun t : ℝ => 0 < t) hm
  have hy : 0 < y := hx.trans hxy
  have hz : 0 < z := hy.trans hyz
  rw [Multiset.countP_cons_of_pos _ hx, Multiset.countP_cons_of_pos _ hy,
    Multiset.countP_cons_of_pos _ hz, Multiset.countP_zero] at hc
  omega

noncomputable def normalizedProfile (P : ℝ[X]) (a x : ℝ) : ℝ :=
  Real.exp (-a * x) * P.eval x

theorem normalizedProfile_hasDerivAt (P : ℝ[X]) (a x : ℝ) :
    HasDerivAt (normalizedProfile P a)
      (Real.exp (-a * x) * (P.derivative - C a * P).eval x) x := by
  convert (((hasDerivAt_id x).const_mul (-a)).exp).mul (P.hasDerivAt x) using 1
  · rfl
  · simp only [eval_sub, eval_mul, eval_C, mul_one, id_eq]
    ring

theorem normalizedProfile_contact {P : ℝ[X]} {a x : ℝ}
    (h : P.eval x = Real.exp (a * x)) : normalizedProfile P a x = 1 := by
  simp [normalizedProfile, h, neg_mul, Real.exp_neg]

theorem no_two_positive_contacts {P : ℝ[X]} {a : ℝ}
    (hzero : P.eval 0 = 1)
    (hpass : ∀ x : ℝ, 0 < x → P.eval x ≤ Real.exp (a * x))
    (hQ : P.derivative - C a * P ≠ 0)
    (hcount : (P.derivative - C a * P).roots.countP (0 < ·) ≤ 2)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hxe : P.eval x = Real.exp (a * x))
    (hye : P.eval y = Real.exp (a * y)) : False := by
  have hbound : ∀ t : ℝ, 0 < t → normalizedProfile P a t ≤ 1 := by
    intro t ht
    have hh := mul_le_mul_of_nonneg_left (hpass t ht) (Real.exp_pos (-a*t)).le
    simpa [normalizedProfile, neg_mul, Real.exp_neg] using hh
  have hroot : ∀ t : ℝ, 0 < t → P.eval t = Real.exp (a * t) →
      (P.derivative - C a * P).eval t = 0 := by
    intro t ht hte
    have hmax : IsLocalMax (normalizedProfile P a) t := by
      filter_upwards [eventually_gt_nhds ht] with u hu
      change normalizedProfile P a u ≤ normalizedProfile P a t
      rw [normalizedProfile_contact hte]
      exact hbound u hu
    have hh := hmax.hasDerivAt_eq_zero (normalizedProfile_hasDerivAt P a t)
    exact (mul_eq_zero.mp hh).resolve_left (Real.exp_ne_zero _)
  have hcont : Continuous (normalizedProfile P a) := by
    unfold normalizedProfile
    fun_prop
  have hends : normalizedProfile P a 0 = normalizedProfile P a x := by
    rw [normalizedProfile_contact hxe]
    simp [normalizedProfile, hzero]
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_zero hx hcont.continuousOn hends
    (fun t _ => normalizedProfile_hasDerivAt P a t)
  have hcroot : (P.derivative - C a * P).eval c = 0 :=
    (mul_eq_zero.mp hce).resolve_left (Real.exp_ne_zero _)
  exact no_three_positive_roots hQ hcount hc.1 hc.2 hxy hcroot
    (hroot x hx hxe) (hroot y (hx.trans hxy) hye)

/-- A feasible deletion profile has at most one positive equality with its
Poisson exponential, at every rank at least three. -/
theorem layerProfile_contact_unique {r : ℕ} (hr : 3 ≤ r) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hpass : ∀ t : ℝ, 0 < t → layerProfile r d t ≤
      Real.exp ((((r : ℝ) - d) / (2 * r - 1)) * t))
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hue : layerProfile r d u = Real.exp ((((r : ℝ) - d) / (2 * r - 1)) * u))
    (hve : layerProfile r d v = Real.exp ((((r : ℝ) - d) / (2 * r - 1)) * v)) :
    u = v := by
  have hs := layer_strict_quadratic_necessary hr hd0 hd1.le hpass
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hdhalf : 1 / 2 < d := by
    by_contra! hd
    have hsq : 0 ≤ (1/2-d)*(1/2+d) := mul_nonneg (by linarith) (by linarith)
    have hp := mul_nonneg (show 0 ≤ 2*(r:ℝ)-3 by linarith) hsq
    unfold layerSign at hs
    nlinarith
  have hQ : contactPolynomial r d ≠ 0 := by
    intro hz
    have hh := contactPolynomial_top_negative (by omega : 2 ≤ r) hd0 hd1
    rw [hz, coeff_zero] at hh
    exact (lt_irrefl 0) hh
  have hcount : (contactPolynomial r d).roots.countP (0 < ·) ≤ 2 :=
    (roots_countP_pos_le_signVariations _).trans
      (contactPolynomial_signVariations_le_two (by omega) hdhalf hd1)
  have hzero : (profilePolynomial r d).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, profilePolynomial_coeff]
    simp [layerMoment, layerBase]
  have hpass' : ∀ t : ℝ, 0 < t → (profilePolynomial r d).eval t ≤
      Real.exp ((((r : ℝ) - d) / (2 * r - 1)) * t) := by
    simpa only [profilePolynomial_eval] using hpass
  have hue' : (profilePolynomial r d).eval u =
      Real.exp ((((r : ℝ) - d) / (2 * r - 1)) * u) := by
    simpa only [profilePolynomial_eval] using hue
  have hve' : (profilePolynomial r d).eval v =
      Real.exp ((((r : ℝ) - d) / (2 * r - 1)) * v) := by
    simpa only [profilePolynomial_eval] using hve
  rcases lt_trichotomy u v with huv | huv | hvu
  · exact (no_two_positive_contacts hzero hpass' hQ hcount hu huv hue' hve').elim
  · exact huv
  · exact (no_two_positive_contacts hzero hpass' hQ hcount hv hvu hve' hue').elim

end UnifiedPSD.GeneralContactUniqueness
