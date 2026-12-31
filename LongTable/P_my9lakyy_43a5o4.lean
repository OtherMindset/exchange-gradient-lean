import LongTable.P_my9kugkb_f4911i

/-!
Exchange gradient, request E5-6' of E5, part 1 of 2: the moment `∫ 2G(s,Q)/Q dQ = H s` and the
Fubini facts used in part 2. `G` is from E5's formula (my9k0svd-rbq8mb) as transcribed in the
imported file. Also integrability of the logarithms and two elementary integrals.
-/

open intervalIntegral MeasureTheory Set Real

noncomputable section

set_option maxHeartbeats 800000

namespace R5.E5L.Eq6

open R5.E5L.Sum

def H (s : ℝ) : ℝ := s + (1 - s ^ 2) / 2 * log ((1 + s) / |1 - s|)

lemma H_eq {s : ℝ} (s0 : 0 < 1 + s) (s1 : s ≠ 1) :
    H s = s + (1 - s ^ 2) / 2 * (log (1 + s) - log (s - 1)) := by
  unfold H
  rw [log_div s0.ne' (abs_ne_zero.2 (sub_ne_zero.2 s1.symm)), log_abs,
    ← log_neg_eq_log (1 - s), neg_sub]

lemma G_le_mul {s Q : ℝ} (s0 : 0 ≤ s) (Q0 : 0 ≤ Q) : G s Q ≤ s * Q := by
  unfold G
  have : max 0 (min 1 ((s + Q) ^ 2) - (s - Q) ^ 2) ≤ 4 * (s * Q) :=
    max_le (by positivity) (by nlinarith [min_le_right (1 : ℝ) ((s + Q) ^ 2)])
  linarith

lemma G_meas (s : ℝ) : Measurable fun Q => G s Q :=
  (G_cont.comp (continuous_const.prodMk continuous_id)).measurable

/-- `|2 G(s,Q)/Q| ≤ 3` for `s ≤ 3/2`. -/
lemma Gq_le {s Q : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 3 / 2) (Q0 : 0 < Q) : |2 * G s Q / Q| ≤ 3 := by
  have g := G_nonneg s Q
  rw [abs_of_nonneg (by positivity), div_le_iff₀ Q0]
  nlinarith [G_le_mul s0 Q0.le]

/-- The moment of `G` with weight `2/Q`. -/
lemma G_inv {s B : ℝ} (s0 : 1 / 2 ≤ s) (s1 : s ≤ 3 / 2) (sB : s + 1 ≤ B) :
    IntervalIntegrable (fun Q => 2 * G s Q / Q) volume 0 B ∧
      (∫ Q in (0 : ℝ)..B, 2 * G s Q / Q) = H s := by
  have B0 : 0 ≤ B := by linarith
  have m : Measurable fun Q => 2 * G s Q / Q := (measurable_const.mul (G_meas s)).div measurable_id
  have i : IntervalIntegrable (fun Q => 2 * G s Q / Q) volume 0 B := by
    refine ii_bdd (C := 3) m fun Q hQ => ?_
    rw [uIoc_of_le B0] at hQ
    exact Gq_le (by linarith) s1 hQ.1
  refine ⟨i, ?_⟩
  set a := |1 - s| with ha
  have a0 : 0 ≤ a := abs_nonneg _
  have ab : a ≤ s + 1 := by rw [ha]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have sub : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ B →
      IntervalIntegrable (fun Q => 2 * G s Q / Q) volume c d := fun c d c0 cd dB =>
    i.mono_set (by
      rw [uIcc_of_le cd, uIcc_of_le B0]
      exact Icc_subset_Icc c0 dB)
  have i1 := sub 0 a le_rfl a0 (by linarith)
  have i2 := sub a (s + 1) a0 ab sB
  have i3 := sub (s + 1) B (by linarith) sB le_rfl
  have tail : (∫ Q in (s + 1)..B, 2 * G s Q / Q) = 0 := by
    have : (∫ Q in (s + 1)..B, 2 * G s Q / Q) = ∫ _Q in (s + 1)..B, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun Q hQ => ?_
      rw [uIcc_of_le sB] at hQ
      have h1 := hQ.1
      have z : G s Q = 0 := by
        unfold G
        rw [max_eq_left, mul_zero]
        have : 1 ≤ (s - Q) ^ 2 := by nlinarith
        linarith [min_le_left (1 : ℝ) ((s + Q) ^ 2)]
      simp only [z, mul_zero, zero_div]
    rw [this, intervalIntegral.integral_zero]
  have first : (∫ Q in (0 : ℝ)..a, 2 * G s Q / Q) = s * (1 - s + a) := by
    rcases le_total s 1 with h | h
    · have e : a = 1 - s := by rw [ha, abs_of_nonneg (by linarith)]
      have : (∫ Q in (0 : ℝ)..a, 2 * G s Q / Q) = ∫ _Q in (0 : ℝ)..a, 2 * s := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun Q hQ => ?_)
        rw [uIoc_of_le a0] at hQ
        have q0 : 0 < Q := hQ.1
        have q1 : s + Q ≤ 1 := by linarith [hQ.2]
        have z : G s Q = s * Q := by
          unfold G
          have m1 : min 1 ((s + Q) ^ 2) = (s + Q) ^ 2 := min_eq_right (by nlinarith)
          rw [m1, max_eq_right (by nlinarith)]
          ring
        rw [z]
        field_simp
      rw [this, intervalIntegral.integral_const, smul_eq_mul, e]
      ring
    · have e : a = s - 1 := by rw [ha, abs_of_nonpos (by linarith)]; ring
      have : (∫ Q in (0 : ℝ)..a, 2 * G s Q / Q) = ∫ _Q in (0 : ℝ)..a, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun Q hQ => ?_
        rw [uIcc_of_le a0] at hQ
        have q1 : Q ≤ s - 1 := hQ.2.trans e.le
        have z : G s Q = 0 := by
          unfold G
          rw [max_eq_left, mul_zero]
          have : 1 ≤ (s - Q) ^ 2 := by nlinarith
          linarith [min_le_left (1 : ℝ) ((s + Q) ^ 2)]
        simp only [z, mul_zero, zero_div]
      rw [this, intervalIntegral.integral_zero, e]
      ring
  have middle : (∫ Q in a..(s + 1), 2 * G s Q / Q)
      = (1 - s ^ 2) / 2 * log ((1 + s) / a) + s * (s + 1 - a) - ((s + 1) ^ 2 - a ^ 2) / 4 := by
    have zm : ∀ Q ∈ uIoc a (s + 1),
        2 * G s Q / Q = (1 - s ^ 2) / 2 * Q⁻¹ + (s - Q / 2) := by
      intro Q hQ
      rw [uIoc_of_le ab] at hQ
      have Q0 : 0 < Q := lt_of_le_of_lt a0 hQ.1
      obtain ⟨l1, l2⟩ := abs_le.1 (ha ▸ hQ.1.le : |1 - s| ≤ Q)
      have m1 : min 1 ((s + Q) ^ 2) = 1 := min_eq_left (by nlinarith)
      have d : (s - Q) ^ 2 ≤ 1 := by
        have : |s - Q| ≤ 1 := abs_le.2 ⟨by linarith [hQ.2], by linarith⟩
        nlinarith [sq_abs (s - Q), abs_nonneg (s - Q)]
      unfold G
      rw [m1, max_eq_right (by linarith)]
      field_simp
      ring
    have inv : (1 - s ^ 2) / 2 * (∫ Q in a..(s + 1), Q⁻¹)
          = (1 - s ^ 2) / 2 * log ((1 + s) / a)
        ∧ IntervalIntegrable (fun Q => (1 - s ^ 2) / 2 * Q⁻¹) volume a (s + 1) := by
      by_cases h : s = 1
      · subst h
        norm_num
      · have ap : 0 < a := abs_pos.2 (sub_ne_zero.2 (Ne.symm h))
        refine ⟨?_, ?_⟩
        · rw [integral_inv_of_pos ap (by linarith), add_comm s]
        · refine IntervalIntegrable.const_mul (ContinuousOn.intervalIntegrable
            (continuousOn_id.inv₀ fun Q hQ => ?_)) _
          rw [uIcc_of_le ab] at hQ
          exact (lt_of_lt_of_le ap hQ.1).ne'
    have i4 : IntervalIntegrable (fun Q : ℝ => s - Q / 2) volume a (s + 1) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have lin : (∫ Q in a..(s + 1), (s - Q / 2))
        = s * (s + 1 - a) - ((s + 1) ^ 2 - a ^ 2) / 4 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
        intervalIntegral.integral_div, integral_id, smul_eq_mul]
      ring
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ zm),
      intervalIntegral.integral_add inv.2 i4, intervalIntegral.integral_const_mul, inv.1, lin]
    ring
  have a2 : a ^ 2 = (1 - s) ^ 2 := by rw [ha, sq_abs]
  rw [← integral_add_adjacent_intervals (i1.trans i2) i3, tail, add_zero,
    ← integral_add_adjacent_intervals i1 i2, first, middle, a2]
  unfold H
  rw [← ha]
  ring

/-! ### Fubini for one `s`-integral against `Q ∈ [0,B]` -/

lemma fub {F : ℝ → ℝ → ℝ} {a b B : ℝ} (ab : a ≤ b) (B0 : 0 ≤ B)
    (h : Integrable F.uncurry ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 B)))) :
    IntervalIntegrable (fun Q => ∫ s in a..b, F s Q) volume 0 B ∧
      (∫ Q in (0 : ℝ)..B, ∫ s in a..b, F s Q) = ∫ s in a..b, ∫ Q in (0 : ℝ)..B, F s Q := by
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le B0, intervalIntegral.integral_of_le ab,
    intervalIntegral.integral_of_le B0]
  exact ⟨h.integral_prod_right, (integral_integral_swap h).symm⟩

lemma bdd_prod {F : ℝ → ℝ → ℝ} {a b B C : ℝ} (m : Measurable F.uncurry)
    (bd : ∀ s ∈ Ioc a b, ∀ Q ∈ Ioc 0 B, |F s Q| ≤ C) :
    Integrable F.uncurry ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 B))) := by
  refine Integrable.of_bound m.aestronglyMeasurable C ?_
  rw [Measure.prod_restrict]
  refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2 (ae_of_all _ fun p hp => ?_)
  rw [Real.norm_eq_abs]
  exact bd p.1 hp.1 p.2 hp.2

def w (x : ℝ) : ℝ := (√|x|)⁻¹

lemma w_int {k : ℝ} (k0 : 0 ≤ k) : IntervalIntegrable w volume 0 k := by
  refine (intervalIntegrable_rpow' (a := 0) (b := k) (r := -(1 / 2)) (by norm_num)).congr
    fun x hx => ?_
  rw [uIoc_of_le k0] at hx
  unfold w
  rw [abs_of_pos hx.1, rpow_neg hx.1.le, sqrt_eq_rpow]

lemma w_shift {k : ℝ} (k0 : 0 ≤ k) :
    IntervalIntegrable (fun s => w (1 - s)) volume (1 - k) (1 + k) := by
  have n : IntervalIntegrable w volume (-k) 0 := by
    have h := (w_int k0).comp_sub_left 0
    simp only [sub_zero, zero_sub] at h
    have e : (fun x => w (-x)) = w := by funext x; unfold w; rw [abs_neg]
    rw [e] at h
    exact h.symm
  have h := (n.trans (w_int k0)).comp_sub_left 1
  rw [sub_neg_eq_add] at h
  exact h.symm

def F (k s Q : ℝ) : ℝ := 2 * (2 * k * (G s Q - G 1 Q) / (1 - s ^ 2)) / Q

lemma F_prod {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    Integrable (F k).uncurry ((volume.restrict (Ioc (1 - k) (1 + k))).prod
      (volume.restrict (Ioc 0 (2 + k)))) := by
  have B0 : (0 : ℝ) ≤ 2 + k := by linarith
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 (w_shift k0.le)
  have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le B0).1 (w_int B0)
  have m : Measurable (F k).uncurry := by
    have a : Measurable fun p : ℝ × ℝ => G p.1 p.2 := G_cont.measurable
    have b : Measurable fun p : ℝ × ℝ => G 1 p.2 := (G_meas 1).comp measurable_snd
    exact (measurable_const.mul ((measurable_const.mul (a.sub b)).div
      (measurable_const.sub (measurable_fst.pow_const 2)))).div measurable_snd
  refine ((Integrable.mul_prod h1 h2).const_mul 6).mono' m.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2 (ae_of_all _ fun p hp => ?_)
  obtain ⟨s, Q⟩ := p
  obtain ⟨hs, hQ⟩ := hp
  simp only at hs hQ
  have Q0 : 0 < Q := hQ.1
  rw [Real.norm_eq_abs]
  show |F k s Q| ≤ 6 * (w (1 - s) * w Q)
  have w0 : ∀ x, 0 ≤ w x := fun x => inv_nonneg.2 (sqrt_nonneg _)
  by_cases h : s = 1
  · subst h
    have : F k 1 Q = 0 := by unfold F; simp
    rw [this, abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (w0 _) (w0 _))
  have d0 : 0 < |1 - s| := abs_pos.2 (sub_ne_zero.2 (Ne.symm h))
  have s0 : 0 ≤ s := by linarith [hs.1]
  have s1 : s ≤ 3 / 2 := by linarith [hs.2]
  set d := |1 - s| with hd
  set D := |G s Q - G 1 Q| with hD
  have D0 : 0 ≤ D := abs_nonneg _
  have D1 : D ≤ 4 * d := by
    rw [hD, hd, abs_sub_comm (1 : ℝ) s]
    exact G_lip s0 s1 (by norm_num) (by norm_num) Q0.le (by linarith [hQ.2])
  have D2 : D ≤ 3 / 2 * Q := by
    have a := G_le_mul s0 Q0.le
    have b := G_le_mul (zero_le_one' ℝ) Q0.le
    have a' := G_nonneg s Q
    have b' := G_nonneg 1 Q
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have D3 : D ≤ 3 * (√d * √Q) := by
    have : D ^ 2 ≤ (3 * (√d * √Q)) ^ 2 := by
      have p : D * D ≤ (4 * d) * (3 / 2 * Q) := mul_le_mul D1 D2 D0 (by positivity)
      rw [mul_pow, mul_pow, sq_sqrt d0.le, sq_sqrt Q0.le]
      nlinarith [mul_nonneg d0.le Q0.le]
    exact (abs_le_of_sq_le_sq' this (by positivity)).2
  have den : d ≤ |1 - s ^ 2| := by
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring, abs_mul, ← hd,
      abs_of_nonneg (by linarith : 0 ≤ 1 + s)]
    nlinarith
  have e : |F k s Q| = 4 * k * D / (|1 - s ^ 2| * Q) := by
    unfold F
    rw [abs_div, abs_mul, abs_div, abs_mul, ← hD, abs_of_pos Q0,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k), abs_two]
    have : |1 - s ^ 2| ≠ 0 := (lt_of_lt_of_le d0 den).ne'
    field_simp
    ring
  have e2 : 6 * (w (1 - s) * w Q) = 6 * (√d * √Q) / (d * Q) := by
    have a : √d ^ 2 = d := sq_sqrt d0.le
    have b : √Q ^ 2 = Q := sq_sqrt Q0.le
    have a0 : √d ≠ 0 := (sqrt_pos.2 d0).ne'
    have b0 : √Q ≠ 0 := (sqrt_pos.2 Q0).ne'
    unfold w
    rw [← hd, abs_of_pos Q0]
    field_simp
    rw [a, b]
  rw [e, e2]
  have n : 4 * k * D ≤ 6 * (√d * √Q) := by
    have p : 4 * k * D ≤ 2 * D := by nlinarith
    linarith
  exact div_le_div₀ (by positivity) n (by positivity) (mul_le_mul_of_nonneg_right den Q0.le)

/-! ### Integrability of the logarithms and two elementary integrals -/

lemma ii_log_add (c a b : ℝ) : IntervalIntegrable (fun x => log (c + x)) volume a b := by
  have h := (intervalIntegrable_log' (a := c + a) (b := c + b)).comp_add_left c
  simpa using h

lemma ii_log_sub (c a b : ℝ) : IntervalIntegrable (fun x => log (x - c)) volume a b := by
  have h := (intervalIntegrable_log' (a := a - c) (b := b - c)).comp_sub_right c
  simpa using h

lemma ii_log_rsub (c a b : ℝ) : IntervalIntegrable (fun x => log (c - x)) volume a b := by
  have h := (intervalIntegrable_log' (a := c - a) (b := c - b)).comp_sub_left c
  simpa using h

lemma ii_H (a b : ℝ) (a0 : -1 < a) (ab : a ≤ b) : IntervalIntegrable H volume a b := by
  have i : IntervalIntegrable
      (fun s => s + (1 - s ^ 2) / 2 * (log (1 + s) - log (s - 1))) volume a b := by
    refine (Continuous.intervalIntegrable continuous_id _ _).add ?_
    exact ((ii_log_add 1 a b).sub (ii_log_sub 1 a b)).continuousOn_mul
      (Continuous.continuousOn (by fun_prop))
  refine i.congr_ae ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
  filter_upwards [MeasureTheory.Measure.ae_ne volume (1 : ℝ)] with s s1 hs
  rw [uIoc_of_le ab] at hs
  exact (H_eq (by linarith [hs.1]) s1).symm

lemma ulog {k : ℝ} (k0 : 0 < k) :
    (∫ u in (0 : ℝ)..k, (2 * u + k) * log u) = 2 * k ^ 2 * log k - 3 * k ^ 2 / 2 := by
  have c : Continuous fun u : ℝ => u * (u * log u) - u ^ 2 / 2 + k * (u * log u - u) :=
    ((continuous_id.mul continuous_mul_log).sub (by fun_prop)).add
      (continuous_const.mul (continuous_mul_log.sub continuous_id))
  have i : IntervalIntegrable (fun u => (2 * u + k) * log u) volume 0 k :=
    intervalIntegrable_log'.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  rw [integral_eq_sub_of_hasDerivAt_of_le
    (f := fun u => u * (u * log u) - u ^ 2 / 2 + k * (u * log u - u)) k0.le c.continuousOn
    (fun u hu => ?_) i]
  · simp only [log_zero, mul_zero]
    ring
  have n : u ≠ 0 := hu.1.ne'
  have ml := hasDerivAt_mul_log n
  refine ((((hasDerivAt_id u).mul ml).sub ((hasDerivAt_pow 2 u).div_const 2)).add
    ((ml.sub (hasDerivAt_id u)).const_mul k)).congr_deriv ?_
  simp only [id_eq]
  push_cast
  ring

/-- `∫ (v + α) log v` in closed form, away from `0`. -/
lemma vlog (α : ℝ) {p q : ℝ} (p0 : 0 < p) (q0 : 0 < q) :
    (∫ v in p..q, (v + α) * log v)
      = (q ^ 2 / 2 * log q - q ^ 2 / 4 + α * (q * log q - q))
        - (p ^ 2 / 2 * log p - p ^ 2 / 4 + α * (p * log p - p)) := by
  have pos : ∀ v ∈ uIcc p q, v ≠ 0 := fun v hv =>
    (lt_of_lt_of_le (lt_min p0 q0) hv.1).ne'
  refine integral_eq_sub_of_hasDerivAt
    (f := fun v => v ^ 2 / 2 * log v - v ^ 2 / 4 + α * (v * log v - v)) (fun v hv => ?_) ?_
  · have n := pos v hv
    refine (((((hasDerivAt_pow 2 v).div_const 2).mul (hasDerivAt_log n)).sub
      ((hasDerivAt_pow 2 v).div_const 4)).add
        (((hasDerivAt_mul_log n).sub (hasDerivAt_id v)).const_mul α)).congr_deriv ?_
    push_cast
    field_simp
    ring
  · exact intervalIntegrable_log'.continuousOn_mul (Continuous.continuousOn (by fun_prop))

end R5.E5L.Eq6

#print axioms R5.E5L.Eq6.G_inv
#print axioms R5.E5L.Eq6.F_prod
#print axioms R5.E5L.Eq6.ulog