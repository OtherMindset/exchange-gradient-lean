import LongTable.P_my9kugkb_f4911i

/-!
Exchange gradient, sum rule for `T = TA + TB` (requests E5-0, E5-3 of E5): the sum of `TB`, and with
the sum of `TA` from the imported file, `∫₀^{(2+k)²} T(y) dy = -2 f²`. The formulas are E5's
(my9k0svd-rbq8mb), transcribed by the author of these files. That this `T` is the density of the
many-body integral is a paper derivation and is not machine-checked.
-/

open intervalIntegral MeasureTheory Set Real

noncomputable section

set_option maxHeartbeats 800000

namespace R5.E5L.Sum

/-! ### The sum of `TB` (E5-3) -/

lemma R_bounds {k x : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (x0 : -(k / 2) ≤ x) (x1 : x ≤ k / 2) :
    9 / 10 ≤ R k x ∧ R k x ≤ 1 := by
  have a : x ^ 2 ≤ (k / 2) ^ 2 := by nlinarith
  refine ⟨le_sqrt_of_sq_le ?_, ?_⟩
  · have : (k / 2) ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith [sq_nonneg x]
  · unfold R
    rw [sqrt_le_left zero_le_one]
    linarith

lemma kap_meas (k : ℝ) : Measurable fun p : ℝ × ℝ × ℝ => kap k p.1 p.2.1 p.2.2 := by
  unfold kap R; fun_prop

lemma kap_nonneg (k x x' Q : ℝ) : 0 ≤ kap k x x' Q :=
  div_nonneg (le_max_left _ _) (by positivity)

lemma kap_le (k x x' Q : ℝ) : kap k x x' Q ≤ 1 := by
  unfold kap
  rcases eq_or_ne x x' with h | h
  · subst h; simp
  have p : 0 < 2 * |x - x'| := mul_pos two_pos (abs_pos.2 (sub_ne_zero.2 h))
  rw [div_le_one p]
  refine max_le p.le ?_
  have a := min_le_left (R k x + |x - x'|) (R k x' + Q)
  have b := le_max_left (R k x - |x - x'|) |R k x' - Q|
  linarith

/-- The moment of the length of an intersection. -/
lemma overlap {r R' d B : ℝ} (d0 : 0 ≤ d) (rd : d ≤ r) (R0 : 0 ≤ R') (B0 : R' + (r + d) ≤ B) :
    (∫ Q in (0 : ℝ)..B, 2 * Q * max 0 (min (r + d) (R' + Q) - max (r - d) |R' - Q|))
      = 8 * R' * r * d := by
  have Bn : 0 ≤ B := by linarith
  have rdd : r - d ≤ r + d := by linarith
  -- the length is the integral of an indicator
  set S : ℝ → Set ℝ := fun Q => Icc |R' - Q| (R' + Q) with hS
  have len : ∀ Q ∈ uIoc (0 : ℝ) B, max 0 (min (r + d) (R' + Q) - max (r - d) |R' - Q|)
      = ∫ p in (r - d)..(r + d), (S Q).indicator (fun _ => (1 : ℝ)) p := by
    intro Q _
    rw [intervalIntegral.integral_of_le rdd, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, Icc_inter_Icc, setIntegral_const, smul_eq_mul,
      mul_one, Real.volume_real_Icc, max_comm]
  have m : Measurable (Function.uncurry fun Q p : ℝ =>
      2 * Q * (S Q).indicator (fun _ => (1 : ℝ)) p) := by
    have set_ : MeasurableSet {z : ℝ × ℝ | |R' - z.1| ≤ z.2 ∧ z.2 ≤ R' + z.1} :=
      (measurableSet_le (by fun_prop) measurable_snd).inter
        (measurableSet_le measurable_snd (by fun_prop))
    have e : (Function.uncurry fun Q p : ℝ => 2 * Q * (S Q).indicator (fun _ => (1 : ℝ)) p)
        = fun z : ℝ × ℝ => 2 * z.1 *
          ({z : ℝ × ℝ | |R' - z.1| ≤ z.2 ∧ z.2 ≤ R' + z.1}).indicator (fun _ => (1 : ℝ)) z := by
      funext z
      simp only [Function.uncurry, hS, indicator, mem_Icc, mem_ofPred_eq]
    rw [e]
    exact (measurable_fst.const_mul 2).mul (measurable_const.indicator set_)
  have bd : ∀ Q ∈ uIoc (0 : ℝ) B, ∀ p ∈ uIoc (r - d) (r + d),
      |2 * Q * (S Q).indicator (fun _ => (1 : ℝ)) p| ≤ 2 * B := by
    intro Q hQ p _
    rw [uIoc_of_le Bn] at hQ
    have Q0 := hQ.1
    have i0 : 0 ≤ (S Q).indicator (fun _ => (1 : ℝ)) p := indicator_nonneg (fun _ _ => zero_le_one) _
    have i1 : (S Q).indicator (fun _ => (1 : ℝ)) p ≤ 1 :=
      indicator_le_self' (fun _ _ => zero_le_one) p
    rw [abs_of_nonneg (mul_nonneg (by linarith) i0)]
    have := mul_le_mul (show 2 * Q ≤ 2 * B by linarith [hQ.2]) i1 i0 (by linarith)
    linarith
  have e1 : (∫ Q in (0 : ℝ)..B, 2 * Q * max 0 (min (r + d) (R' + Q) - max (r - d) |R' - Q|))
      = ∫ Q in (0 : ℝ)..B, ∫ p in (r - d)..(r + d),
        2 * Q * (S Q).indicator (fun _ => (1 : ℝ)) p := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun Q hQ => ?_)
    rw [len Q hQ, intervalIntegral.integral_const_mul]
  have e2 : (∫ p in (r - d)..(r + d), ∫ Q in (0 : ℝ)..B,
        2 * Q * (S Q).indicator (fun _ => (1 : ℝ)) p)
      = ∫ p in (r - d)..(r + d), 4 * R' * p := by
    refine intervalIntegral.integral_congr fun p hp => ?_
    rw [uIcc_of_le rdd] at hp
    have p0 : 0 ≤ p := by linarith [hp.1]
    set a := |R' - p| with ha
    set b := R' + p with hb
    have a0 : 0 ≤ a := abs_nonneg _
    have ab : a ≤ b := abs_le.2 ⟨by linarith, by linarith⟩
    have bB : b ≤ B := by linarith [hp.2]
    have e : (fun Q => 2 * Q * (S Q).indicator (fun _ => (1 : ℝ)) p)
        = (Icc a b).indicator (fun Q => 2 * Q) := by
      funext Q
      have iff_ : p ∈ S Q ↔ Q ∈ Icc a b := by
        simp only [hS, mem_Icc, ha, hb, abs_le]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      by_cases h : p ∈ S Q
      · rw [indicator_of_mem h, indicator_of_mem (iff_.1 h), mul_one]
      · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (iff_.2 h')), mul_zero]
    have cut : (∫ Q in (0 : ℝ)..B, (Icc a b).indicator (fun Q => 2 * Q) Q) = ∫ Q in a..b, 2 * Q := by
      rw [intervalIntegral.integral_of_le Bn, ← integral_Icc_eq_integral_Ioc,
        setIntegral_indicator measurableSet_Icc, Icc_inter_Icc, max_eq_right a0, min_eq_right bB,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ab]
    simp only [e, cut]
    rw [intervalIntegral.integral_const_mul, integral_id, ha, hb, sq_abs]
    ring
  rw [e1, swap_bdd m bd, e2, intervalIntegral.integral_const_mul, integral_id]
  ring

lemma kap_moment {k x x' : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (h : x ∈ Icc (-(k / 2)) (k / 2))
    (h' : x' ∈ Icc (-(k / 2)) (k / 2)) (ne : x' ≠ x) :
    (∫ Q in (0 : ℝ)..(2 + k), 2 * Q * kap k x x' Q) = 4 * R k x * R k x' := by
  obtain ⟨a, b⟩ := R_bounds k0 k1 h.1 h.2
  obtain ⟨a', b'⟩ := R_bounds k0 k1 h'.1 h'.2
  have d0 : 0 < |x - x'| := abs_pos.2 (sub_ne_zero.2 ne.symm)
  have dk : |x - x'| ≤ k := abs_le.2 ⟨by linarith [h.1, h'.2], by linarith [h.2, h'.1]⟩
  have e : (fun Q => 2 * Q * kap k x x' Q) = fun Q => (2 * Q * max 0
      (min (R k x + |x - x'|) (R k x' + Q) - max (R k x - |x - x'|) |R k x' - Q|))
      / (2 * |x - x'|) := by
    funext Q; unfold kap; ring
  rw [e, intervalIntegral.integral_div, overlap d0.le (by linarith) (by linarith) (by linarith)]
  have := d0.ne'
  field_simp
  ring

lemma int_R {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    (∫ x in (-(k / 2))..(k / 2), R k x) = k * R3.E3L.SmallK.f (k / 2) := by
  set c := k / 2 with hc
  have g0 : 0 < 1 - c ^ 2 := by rw [hc]; nlinarith
  have der : ∀ x : ℝ, HasDerivAt
      (fun x => (x * √(1 - c ^ 2 + x ^ 2) + (1 - c ^ 2) * log (x + √(1 - c ^ 2 + x ^ 2))) / 2)
      (R k x) x := by
    intro x
    have p : 0 < 1 - c ^ 2 + x ^ 2 := by positivity
    have s0 : 0 < √(1 - c ^ 2 + x ^ 2) := sqrt_pos.2 p
    have s2 : √(1 - c ^ 2 + x ^ 2) ^ 2 = 1 - c ^ 2 + x ^ 2 := sq_sqrt p.le
    have xs : 0 < x + √(1 - c ^ 2 + x ^ 2) := by
      have : |x| < √(1 - c ^ 2 + x ^ 2) := by
        rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      linarith [neg_abs_le x]
    have ds : HasDerivAt (fun x => √(1 - c ^ 2 + x ^ 2)) (x / √(1 - c ^ 2 + x ^ 2)) x := by
      refine (((hasDerivAt_pow 2 x).const_add (1 - c ^ 2)).sqrt p.ne').congr_deriv ?_
      push_cast
      field_simp
    refine ((((hasDerivAt_id x).mul ds).add
      ((((hasDerivAt_id x).add ds).log xs.ne').const_mul (1 - c ^ 2))).div_const 2).congr_deriv ?_
    unfold R
    rw [← hc]
    simp only [id_eq, Pi.add_apply]
    set s := √(1 - c ^ 2 + x ^ 2)
    have g : 1 - c ^ 2 = s ^ 2 - x ^ 2 := by rw [s2]; ring
    rw [g]
    have := s0.ne'
    have := xs.ne'
    field_simp
    ring
  have cont : Continuous (R k) := by unfold R; fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => der x) (cont.intervalIntegrable _ _)]
  have e1 : 1 - c ^ 2 + c ^ 2 = 1 := by ring
  have e2 : 1 - c ^ 2 + (-c) ^ 2 = 1 := by ring
  rw [e1, e2, sqrt_one]
  have c1 : (0 : ℝ) < 1 - c := by rw [hc]; linarith
  have c2 : (0 : ℝ) < 1 + c := by rw [hc]; linarith
  unfold R3.E3L.SmallK.f
  rw [show -c + 1 = 1 - c by ring, show c + 1 = 1 + c by ring,
    log_div c2.ne' c1.ne']
  have k2 : k = 2 * c := by rw [hc]; ring
  have cn : c ≠ 0 := by rw [hc]; linarith
  rw [k2]
  field_simp
  ring

theorem TB_sum {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    IntervalIntegrable (fun Q => 2 * Q * TB k Q) volume 0 (2 + k) ∧
    (∫ Q in (0 : ℝ)..(2 + k), 2 * Q * TB k Q) = -(2 * R3.E3L.SmallK.f (k / 2) ^ 2) := by
  have B0 : (0 : ℝ) ≤ 2 + k := by linarith
  have cc : -(k / 2) ≤ k / 2 := by linarith
  set c := k / 2 with hc
  have bd2 : ∀ Q ∈ uIoc (0 : ℝ) (2 + k), ∀ y : ℝ, 0 ≤ y → y ≤ 1 → |2 * Q * y| ≤ 5 := by
    intro Q hQ y y0 y1
    rw [uIoc_of_le B0] at hQ
    have Q0 := hQ.1
    rw [abs_of_nonneg (mul_nonneg (by linarith) y0)]
    have := mul_le_mul (show 2 * Q ≤ 5 by linarith [hQ.2]) y1 y0 (by norm_num : (0 : ℝ) ≤ 5)
    linarith
  -- the inner integral over `x'`, jointly measurable in `(x, Q)`
  have m2 : ∀ x : ℝ, Measurable (Function.uncurry fun Q x' : ℝ => 2 * Q * kap k x x' Q) := by
    intro x
    exact (measurable_fst.const_mul 2).mul ((kap_meas k).comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  have m1 : Measurable (Function.uncurry fun Q x : ℝ =>
      2 * Q * ∫ x' in (-c)..c, kap k x x' Q) := by
    have sm : StronglyMeasurable fun z : ℝ × ℝ => ∫ x' in Ioc (-c) c, kap k z.2 x' z.1 := by
      refine StronglyMeasurable.integral_prod_right (f := fun (z : ℝ × ℝ) x' => kap k z.2 x' z.1) ?_
      exact ((kap_meas k).comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).stronglyMeasurable
    have e : (Function.uncurry fun Q x : ℝ => 2 * Q * ∫ x' in (-c)..c, kap k x x' Q)
        = fun z : ℝ × ℝ => 2 * z.1 * ∫ x' in Ioc (-c) c, kap k z.2 x' z.1 := by
      funext z
      simp only [Function.uncurry, intervalIntegral.integral_of_le cc]
    rw [e]
    exact (measurable_fst.const_mul 2).mul sm.measurable
  have in_bd : ∀ x Q : ℝ, 0 ≤ (∫ x' in (-c)..c, kap k x x' Q) ∧
      (∫ x' in (-c)..c, kap k x x' Q) ≤ 1 := by
    intro x Q
    refine ⟨intervalIntegral.integral_nonneg cc fun _ _ => kap_nonneg _ _ _ _, ?_⟩
    have h := norm_integral_le_of_norm_le_const (a := -c) (b := c) (C := 1)
      (f := fun x' => kap k x x' Q) (fun x' _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (kap_nonneg _ _ _ _)]; exact kap_le _ _ _ _)
    rw [one_mul, abs_of_nonneg (by linarith)] at h
    refine (le_abs_self _).trans (h.trans ?_)
    rw [hc]; linarith
  have bd1 : ∀ Q ∈ uIoc (0 : ℝ) (2 + k), ∀ x ∈ uIoc (-c) c,
      |2 * Q * ∫ x' in (-c)..c, kap k x x' Q| ≤ 5 := fun Q hQ x _ =>
    bd2 Q hQ _ (in_bd x Q).1 (in_bd x Q).2
  have split : (fun Q => 2 * Q * TB k Q) = fun Q => -(1 / (2 * k ^ 2)) *
      ∫ x in (-c)..c, 2 * Q * ∫ x' in (-c)..c, kap k x x' Q := by
    funext Q
    unfold TB
    rw [intervalIntegral.integral_const_mul, ← hc]
    ring
  have outer : IntervalIntegrable (fun Q => ∫ x in (-c)..c, 2 * Q * ∫ x' in (-c)..c, kap k x x' Q)
      volume 0 (2 + k) := by
    have sm : StronglyMeasurable fun Q : ℝ =>
        ∫ x in Ioc (-c) c, 2 * Q * ∫ x' in (-c)..c, kap k x x' Q :=
      m1.stronglyMeasurable.integral_prod_right
    have e : (fun Q => ∫ x in (-c)..c, 2 * Q * ∫ x' in (-c)..c, kap k x x' Q)
        = fun Q => ∫ x in Ioc (-c) c, 2 * Q * ∫ x' in (-c)..c, kap k x x' Q := by
      funext Q
      rw [intervalIntegral.integral_of_le cc]
    rw [e]
    refine ii_bdd (C := 5 * (c - -c)) sm.measurable fun Q hQ => ?_
    have h := norm_integral_le_of_norm_le_const (a := -c) (b := c) (C := 5)
      (f := fun x => 2 * Q * ∫ x' in (-c)..c, kap k x x' Q) (fun x hx => by
        rw [Real.norm_eq_abs]; exact bd1 Q hQ x hx)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ c - -c), Real.norm_eq_abs] at h
    rw [← intervalIntegral.integral_of_le cc]
    exact h
  rw [split]
  refine ⟨outer.const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul, swap_bdd m1 bd1]
  have val : (∫ x in (-c)..c, ∫ Q in (0 : ℝ)..(2 + k), 2 * Q * ∫ x' in (-c)..c, kap k x x' Q)
      = ∫ x in (-c)..c, (4 * ∫ x' in (-c)..c, R k x') * R k x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le cc] at hx
    have a : (∫ Q in (0 : ℝ)..(2 + k), 2 * Q * ∫ x' in (-c)..c, kap k x x' Q)
        = ∫ Q in (0 : ℝ)..(2 + k), ∫ x' in (-c)..c, 2 * Q * kap k x x' Q := by
      simp_rw [intervalIntegral.integral_const_mul]
    have b : (∫ x' in (-c)..c, ∫ Q in (0 : ℝ)..(2 + k), 2 * Q * kap k x x' Q)
        = ∫ x' in (-c)..c, 4 * R k x * R k x' := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [MeasureTheory.Measure.ae_ne volume x] with x' ne hx'
      rw [uIoc_of_le cc] at hx'
      exact kap_moment k0 k1 hx ⟨hx'.1.le, hx'.2⟩ ne
    rw [a, swap_bdd (m2 x) (fun Q hQ x' _ => bd2 Q hQ _ (kap_nonneg _ _ _ _) (kap_le _ _ _ _)), b,
      intervalIntegral.integral_const_mul]
    ring
  rw [val, intervalIntegral.integral_const_mul, int_R k0 k1, ← hc]
  have := k0.ne'
  field_simp
  ring

/-- The sum rule `∫ T(y) dy = -2 f²` for `T = TA + TB`. -/
theorem sum_rule {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    (∫ y in (0 : ℝ)..(2 + k) ^ 2, T k y) = -(2 * R3.E3L.SmallK.f (k / 2) ^ 2) := by
  have B0 : (0 : ℝ) ≤ 2 + k := by linarith
  have cv := integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 2 + k)
    (f := fun Q => Q ^ 2) (f' := fun Q => 2 * Q) (g := T k) (by fun_prop)
    (fun Q _ => by simpa using hasDerivAt_pow 2 Q)
    (fun Q hQ => by
      rw [min_eq_left B0] at hQ
      linarith [hQ.1])
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at cv
  rw [← cv]
  have e : (∫ Q in (0 : ℝ)..(2 + k), (T k ∘ fun Q => Q ^ 2) Q * (2 * Q))
      = ∫ Q in (0 : ℝ)..(2 + k), (2 * Q * TA k Q + 2 * Q * TB k Q) := by
    refine intervalIntegral.integral_congr fun Q hQ => ?_
    rw [uIcc_of_le B0] at hQ
    simp only [Function.comp, T, sqrt_sq hQ.1]
    ring
  obtain ⟨i1, v1⟩ := TA_sum k0 k1
  obtain ⟨i2, v2⟩ := TB_sum k0 k1
  rw [e, intervalIntegral.integral_add i1 i2, v1, v2, zero_add]

/-- An instance: the sum rule at `k = 1/2`. -/
theorem sum_rule_half :
    (∫ y in (0 : ℝ)..(5 / 2) ^ 2, T (1 / 2) y) = -(2 * R3.E3L.SmallK.f (1 / 4) ^ 2) := by
  have h := sum_rule (k := 1 / 2) (by norm_num) le_rfl
  rwa [show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num, show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num] at h

end R5.E5L.Sum

#print axioms R5.E5L.Sum.TB_sum
#print axioms R5.E5L.Sum.sum_rule
#print axioms R5.E5L.Sum.sum_rule_half