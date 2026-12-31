import LongTable.P_my9lakyy_43a5o4
import LongTable.P_my9kgpw3_svz8sn

/-!
Exchange gradient, request E5-6' of E5, part 2 of 2: `∫₀^{(2+k)²} TA(√y)/y dy = A0 k`, the
first half of Qian's Eq. (3) as split in my9kgpw3-svz8sn. `TA` is E5's formula
(my9k0svd-rbq8mb) as transcribed in the imported files. The other half (`TB`, request E5-7)
is not treated here. That `TA + TB` is the density of the many-body integral is a paper
derivation and is not machine-checked.
-/

open intervalIntegral MeasureTheory Set Real

noncomputable section

set_option maxHeartbeats 800000

namespace R5.E5L.Eq6

open R5.E5L.Sum

/-! ### The two integrals -/

/-- The principal-value piece. -/
lemma pv {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    (∫ s in (1 - k)..(1 + k), 2 * k * (H s - 1) / (1 - s ^ 2))
      = -(k ^ 2 * log (k ^ 2 / (4 - k ^ 2))) := by
  have ab : 1 - k ≤ 1 + k := by linarith
  have e : (∫ s in (1 - k)..(1 + k), 2 * k * (H s - 1) / (1 - s ^ 2))
      = ∫ s in (1 - k)..(1 + k), (k * (log (1 + s) - log (s - 1)) - 2 * k * (1 + s)⁻¹) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume (1 : ℝ)] with s s1 hs
    rw [uIoc_of_le ab] at hs
    have n2 : (1 : ℝ) + s ≠ 0 := by linarith [hs.1]
    have n1 : (1 : ℝ) - s ≠ 0 := sub_ne_zero.2 s1.symm
    rw [H_eq (by linarith [hs.1]) s1, show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
    field_simp
    ring
  have i1 := ii_log_add 1 (1 - k) (1 + k)
  have i2 := ii_log_sub 1 (1 - k) (1 + k)
  have i3 : IntervalIntegrable (fun s : ℝ => (1 + s)⁻¹) volume (1 - k) (1 + k) := by
    refine ContinuousOn.intervalIntegrable
      ((continuousOn_const.add continuousOn_id).inv₀ fun s hs => ?_)
    rw [uIcc_of_le ab] at hs
    show 1 + s ≠ 0
    linarith [hs.1]
  have p : (0 : ℝ) < 2 + k := by linarith
  have m : (0 : ℝ) < 2 - k := by linarith
  have v1 : (∫ s in (1 - k)..(1 + k), log (1 + s))
      = (2 + k) * log (2 + k) - (2 - k) * log (2 - k) - 2 * k := by
    rw [intervalIntegral.integral_comp_add_left (fun x => log x), integral_log,
      show 1 + (1 - k) = 2 - k by ring, show 1 + (1 + k) = 2 + k by ring]
    ring
  have v2 : (∫ s in (1 - k)..(1 + k), log (s - 1)) = 2 * k * log k - 2 * k := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => log x), integral_log,
      show 1 - k - 1 = -k by ring, show 1 + k - 1 = k by ring, log_neg_eq_log]
    ring
  have v3 : (∫ s in (1 - k)..(1 + k), (1 + s)⁻¹) = log (2 + k) - log (2 - k) := by
    rw [intervalIntegral.integral_comp_add_left (fun x => x⁻¹),
      show 1 + (1 - k) = 2 - k by ring, show 1 + (1 + k) = 2 + k by ring,
      integral_inv_of_pos m p, log_div p.ne' m.ne']
  have q : log (k ^ 2 / (4 - k ^ 2)) = 2 * log k - log (2 + k) - log (2 - k) := by
    rw [show 4 - k ^ 2 = (2 + k) * (2 - k) by ring, log_div (by positivity) (mul_pos p m).ne',
      log_mul p.ne' m.ne', log_pow]
    push_cast
    ring
  rw [e, intervalIntegral.integral_sub ((i1.sub i2).const_mul k) (i3.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub i1 i2, v1, v2, v3, q]
  ring

/-- The integral over `[a,b] = [1-k/2, 1+k/2]` of `(H(z+k/2) - H(z-k/2))/z`. -/
lemma side {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    (∫ z in (1 - k / 2)..(1 + k / 2), (H (z + k / 2) - H (z - k / 2)) / z)
      = (1 - k ^ 2 / 4) * R5.E5L.Sum.ell k ^ 2 / 2
        + k ^ 2 / 2 * log (k ^ 2 / (4 - k ^ 2)) := by
  set a := 1 - k / 2 with ha
  set b := 1 + k / 2 with hb
  have a0 : 0 < a := by rw [ha]; linarith
  have b0 : 0 < b := by rw [hb]; linarith
  have ab : a ≤ b := by rw [ha, hb]; linarith
  set P : ℝ → ℝ := fun z => log (b + z) - log (z - a) with hP
  set M : ℝ → ℝ := fun z => log (a + z) - log (b - z) with hM
  have l : log (b / a) = R5.E5L.Sum.ell k := by
    unfold R5.E5L.Sum.ell
    have n : (2 : ℝ) - k ≠ 0 := by linarith
    congr 1
    rw [ha, hb, show 1 - k / 2 = (2 - k) / 2 by ring, show 1 + k / 2 = (2 + k) / 2 by ring]
    field_simp
  have inv : (∫ z in a..b, z⁻¹) = R5.E5L.Sum.ell k := by rw [integral_inv_of_pos a0 b0, l]
  have zc : ContinuousOn (fun z : ℝ => z⁻¹) (uIcc a b) := by
    refine continuousOn_id.inv₀ fun z hz => ?_
    rw [uIcc_of_le ab] at hz
    exact (lt_of_lt_of_le a0 hz.1).ne'
  have iP : IntervalIntegrable P volume a b := (ii_log_add b a b).sub (ii_log_sub a a b)
  have iM : IntervalIntegrable M volume a b := (ii_log_add a a b).sub (ii_log_rsub b a b)
  have iPz : IntervalIntegrable (fun z => P z * z⁻¹) volume a b := iP.mul_continuousOn zc
  have iMz : IntervalIntegrable (fun z => M z * z⁻¹) volume a b := iM.mul_continuousOn zc
  -- `z -> a b / z` swaps the two logarithms up to the constant `log (b/a)`
  have sw : (∫ z in a..b, M z * z⁻¹) = ∫ z in a..b, (P z - R5.E5L.Sum.ell k) * z⁻¹ := by
    have ab' : a * b / a = b := by field_simp
    have ba' : a * b / b = a := by field_simp
    have img : (fun z => a * b / z) '' Ioo a b = Ioo a b := by
      ext x
      constructor
      · rintro ⟨z, ⟨z1, z2⟩, rfl⟩
        have z0 : 0 < z := a0.trans z1
        refine ⟨(lt_div_iff₀ z0).2 ?_, (div_lt_iff₀ z0).2 ?_⟩
        · exact mul_lt_mul_of_pos_left z2 a0
        · rw [mul_comm a]; exact mul_lt_mul_of_pos_left z1 b0
      · rintro ⟨x1, x2⟩
        have x0 : 0 < x := a0.trans x1
        refine ⟨a * b / x, ⟨(lt_div_iff₀ x0).2 ?_, (div_lt_iff₀ x0).2 ?_⟩, ?_⟩
        · exact mul_lt_mul_of_pos_left x2 a0
        · rw [mul_comm a]; exact mul_lt_mul_of_pos_left x1 b0
        · field_simp
    have der : ∀ z ∈ Ioo a b, HasDerivWithinAt (fun z => a * b / z) (-(a * b) / z ^ 2)
        (Ioo a b) z := by
      intro z hz
      have z0 : z ≠ 0 := (a0.trans hz.1).ne'
      refine (((hasDerivAt_const z (a * b)).div (hasDerivAt_id z) z0).congr_deriv
        ?_).hasDerivWithinAt
      simp only [id_eq]
      ring
    have inj : InjOn (fun z => a * b / z) (Ioo a b) := by
      intro x hx y hy h
      have x0 : x ≠ 0 := (a0.trans hx.1).ne'
      have y0 : y ≠ 0 := (a0.trans hy.1).ne'
      have h' : a * b / x = a * b / y := h
      rw [div_eq_div_iff x0 y0] at h'
      exact (mul_left_cancel₀ (mul_pos a0 b0).ne' h').symm
    have cv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo der inj
      (fun x => M x * x⁻¹)
    rw [img] at cv
    simp only [intervalIntegral.integral_of_le ab, integral_Ioc_eq_integral_Ioo]
    rw [cv]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
    have z0 : 0 < z := a0.trans hz.1
    have ab0 : 0 < a * b := mul_pos a0 b0
    have e1 : a + a * b / z = a * (b + z) / z := by field_simp; ring
    have e2 : b - a * b / z = b * (z - a) / z := by field_simp
    have n1 : b + z ≠ 0 := by linarith
    have n2 : z - a ≠ 0 := by linarith [hz.1]
    have eM : M (a * b / z) = P z - R5.E5L.Sum.ell k := by
      simp only [hM, hP]
      rw [e1, e2, log_div (mul_ne_zero a0.ne' n1) z0.ne', log_div (mul_ne_zero b0.ne' n2) z0.ne',
        log_mul a0.ne' n1, log_mul b0.ne' n2, ← l, log_div b0.ne' a0.ne']
      ring
    simp only [smul_eq_mul]
    rw [eM, abs_div, abs_neg, abs_of_pos ab0, abs_of_pos (by positivity : (0 : ℝ) < z ^ 2)]
    field_simp
  have PM : (∫ z in a..b, P z * z⁻¹) - (∫ z in a..b, M z * z⁻¹) = R5.E5L.Sum.ell k ^ 2 := by
    have : (∫ z in a..b, (P z - R5.E5L.Sum.ell k) * z⁻¹)
        = (∫ z in a..b, P z * z⁻¹) - R5.E5L.Sum.ell k * R5.E5L.Sum.ell k := by
      have e : (fun z => (P z - R5.E5L.Sum.ell k) * z⁻¹)
          = fun z => P z * z⁻¹ - R5.E5L.Sum.ell k * z⁻¹ := by funext z; ring
      rw [e, intervalIntegral.integral_sub iPz (zc.intervalIntegrable.const_mul _),
        intervalIntegral.integral_const_mul, inv]
    rw [sw, this]
    ring
  -- the part without `1/z`
  have i1 : IntervalIntegrable (fun z => (k + z) * log (b + z)) volume a b :=
    (ii_log_add b a b).continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have i2 : IntervalIntegrable (fun z => (k - z) * log (a + z)) volume a b :=
    (ii_log_add a a b).continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have i3 : IntervalIntegrable (fun z => (k + z) * log (z - a)) volume a b :=
    (ii_log_sub a a b).continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have i4 : IntervalIntegrable (fun z => (k - z) * log (b - z)) volume a b :=
    (ii_log_rsub b a b).continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have p : (0 : ℝ) < 2 + k := by linarith
  have m : (0 : ℝ) < 2 - k := by linarith
  have v1 : (∫ z in a..b, (k + z) * log (b + z)) = ∫ v in (2 : ℝ)..(2 + k), (v + -a) * log v := by
    have h := intervalIntegral.integral_comp_add_left (a := a) (b := b)
      (fun v => (v + -a) * log v) b
    rw [show b + a = 2 by rw [ha, hb]; ring, show b + b = 2 + k by rw [hb]; ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun z _ => ?_
    show (k + z) * log (b + z) = (b + z + -a) * log (b + z)
    rw [show b + z + -a = k + z by rw [ha, hb]; ring]
  have v2 : (∫ z in a..b, (k - z) * log (a + z))
      = -∫ v in (2 - k)..(2 : ℝ), (v + -b) * log v := by
    have h := intervalIntegral.integral_comp_add_left (a := a) (b := b)
      (fun v => (v + -b) * log v) a
    rw [show a + a = 2 - k by rw [ha]; ring, show a + b = 2 by rw [ha, hb]; ring] at h
    rw [← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun z _ => ?_
    show (k - z) * log (a + z) = -((a + z + -b) * log (a + z))
    rw [show a + z + -b = z - k by rw [ha, hb]; ring]
    ring
  have v34 : (∫ z in a..b, (k + z) * log (z - a)) + (∫ z in a..b, (k - z) * log (b - z))
      = 2 * k ^ 2 * log k - 3 * k ^ 2 / 2 := by
    have h3 : (∫ z in a..b, (k + z) * log (z - a)) = ∫ u in (0 : ℝ)..k, (u + k + a) * log u := by
      have h := intervalIntegral.integral_comp_sub_right (a := a) (b := b)
        (fun u => (u + k + a) * log u) a
      rw [sub_self, show b - a = k by rw [ha, hb]; ring] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun z _ => ?_
      show (k + z) * log (z - a) = (z - a + k + a) * log (z - a)
      ring
    have h4 : (∫ z in a..b, (k - z) * log (b - z)) = ∫ u in (0 : ℝ)..k, (u + k - b) * log u := by
      have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b)
        (fun u => (u + k - b) * log u) b
      rw [sub_self, show b - a = k by rw [ha, hb]; ring] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun z _ => ?_
      show (k - z) * log (b - z) = (b - z + k - b) * log (b - z)
      ring
    have j : ∀ α : ℝ, IntervalIntegrable (fun u => (u + α) * log u) volume 0 k := fun α =>
      intervalIntegrable_log'.continuousOn_mul (Continuous.continuousOn (by fun_prop))
    have j3 : IntervalIntegrable (fun u => (u + k + a) * log u) volume 0 k := by
      simpa [add_assoc] using j (k + a)
    have j4 : IntervalIntegrable (fun u => (u + k - b) * log u) volume 0 k := by
      simpa [add_sub_assoc] using j (k - b)
    rw [h3, h4, ← intervalIntegral.integral_add j3 j4, ← ulog k0]
    refine intervalIntegral.integral_congr fun u _ => ?_
    show (u + k + a) * log u + (u + k - b) * log u = (2 * u + k) * log u
    rw [ha, hb]
    ring
  have regular : (∫ z in a..b, ((k + z) * P z + (k - z) * M z))
      = 2 * k * R5.E5L.Sum.ell k - k ^ 2 * log (k ^ 2 / (4 - k ^ 2)) := by
    have e : (fun z => (k + z) * P z + (k - z) * M z)
        = fun z => ((k + z) * log (b + z) + (k - z) * log (a + z))
          - ((k + z) * log (z - a) + (k - z) * log (b - z)) := by
      funext z; simp only [hP, hM]; ring
    have q : log (k ^ 2 / (4 - k ^ 2)) = 2 * log k - log (2 + k) - log (2 - k) := by
      rw [show 4 - k ^ 2 = (2 + k) * (2 - k) by ring, log_div (by positivity) (mul_pos p m).ne',
        log_mul p.ne' m.ne', log_pow]
      push_cast
      ring
    have le : R5.E5L.Sum.ell k = log (2 + k) - log (2 - k) := by
      unfold R5.E5L.Sum.ell; rw [log_div p.ne' m.ne']
    rw [e, intervalIntegral.integral_sub (i1.add i2) (i3.add i4),
      intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add i3 i4, v34, v1, v2,
      vlog _ two_pos p, vlog _ m two_pos, q, le, ha, hb]
    ring
  have split : (∫ z in a..b, (H (z + k / 2) - H (z - k / 2)) / z)
      = ∫ z in a..b, (k * z⁻¹ + (1 - k ^ 2 / 4) / 2 * (P z * z⁻¹ - M z * z⁻¹)
          - ((k + z) * P z + (k - z) * M z) / 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume a, MeasureTheory.Measure.ae_ne volume b]
      with z za zb hz
    rw [uIoc_of_le ab] at hz
    have z0 : z ≠ 0 := (a0.trans hz.1).ne'
    have s1 : z + k / 2 ≠ 1 := fun h => za (by rw [ha]; linarith)
    have s2 : z - k / 2 ≠ 1 := fun h => zb (by rw [hb]; linarith)
    have h1 : H (z + k / 2) = z + k / 2 + (1 - (z + k / 2) ^ 2) / 2 * P z := by
      rw [H_eq (by linarith [hz.1]) s1, show 1 + (z + k / 2) = b + z by rw [hb]; ring,
        show z + k / 2 - 1 = z - a by rw [ha]; ring]
    have h2 : H (z - k / 2) = z - k / 2 + (1 - (z - k / 2) ^ 2) / 2 * M z := by
      rw [H_eq (by linarith [hz.1]) s2, show 1 + (z - k / 2) = a + z by rw [ha]; ring,
        show z - k / 2 - 1 = -(b - z) by rw [hb]; ring, log_neg_eq_log]
    rw [h1, h2]
    field_simp
    ring
  have j1 : IntervalIntegrable (fun z => k * z⁻¹) volume a b := zc.intervalIntegrable.const_mul _
  have j2 : IntervalIntegrable (fun z => (1 - k ^ 2 / 4) / 2 * (P z * z⁻¹ - M z * z⁻¹))
      volume a b := (iPz.sub iMz).const_mul _
  have j3 : IntervalIntegrable (fun z => ((k + z) * P z + (k - z) * M z) / 2) volume a b :=
    ((iP.continuousOn_mul (Continuous.continuousOn (by fun_prop))).add
      (iM.continuousOn_mul (Continuous.continuousOn (by fun_prop)))).div_const 2
  rw [split, intervalIntegral.integral_sub (j1.add j2) j3, intervalIntegral.integral_add j1 j2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_sub iPz iMz, inv, PM, regular]
  ring

/-! ### Assembly -/

/-- E5-6' in the variable `Q`. -/
theorem TA_first {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    IntervalIntegrable (fun Q => 2 * TA k Q / Q) volume 0 (2 + k) ∧
      (∫ Q in (0 : ℝ)..(2 + k), 2 * TA k Q / Q) = R5.E5.Halves.A0 k := by
  have B0 : (0 : ℝ) ≤ 2 + k := by linarith
  have ab : 1 - k ≤ 1 + k := by linarith
  have a1 : 1 - k ≤ 1 := by linarith
  have a2 : (1 : ℝ) ≤ 1 + k := by linarith
  set S1 : ℝ → ℝ → ℝ := fun s Q => 2 * G s Q / Q * (s + k / 2)⁻¹ with hS1
  set S2 : ℝ → ℝ → ℝ := fun s Q => 2 * G s Q / Q * (s - k / 2)⁻¹ with hS2
  have mq : Measurable fun p : ℝ × ℝ => 2 * G p.1 p.2 / p.2 :=
    (measurable_const.mul G_cont.measurable).div measurable_snd
  have sb : ∀ (c a b : ℝ), 1 / 2 ≤ a → b ≤ 3 / 2 → (∀ s ∈ Ioc a b, 3 / 4 ≤ s + c) →
      Integrable (Function.uncurry fun s Q => 2 * G s Q / Q * (s + c)⁻¹)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 (2 + k)))) := by
    intro c a b la ub low
    refine bdd_prod (C := 4) (mq.mul (measurable_fst.add_const c).inv) fun s hs Q hQ => ?_
    have l := low s hs
    have g := Gq_le (by linarith [hs.1] : 0 ≤ s) (hs.2.trans ub) hQ.1
    have i : (s + c)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (by linarith : 0 ≤ s + c))]
    calc |2 * G s Q / Q| * (s + c)⁻¹ ≤ 3 * (4 / 3) :=
          mul_le_mul g i (inv_nonneg.2 (by linarith)) (by norm_num)
      _ = 4 := by norm_num
  have p1 := sb (k / 2) (1 - k) 1 (by linarith) (by norm_num) (fun s hs => by linarith [hs.1])
  have p2 := sb (-(k / 2)) 1 (1 + k) (by norm_num) (by linarith) (fun s hs => by linarith [hs.1])
  simp only [← sub_eq_add_neg] at p2
  obtain ⟨j1, v1⟩ := fub ab B0 (F_prod k0 k1)
  obtain ⟨j2, v2⟩ := fub (F := S1) a1 B0 p1
  obtain ⟨j3, v3⟩ := fub (F := S2) a2 B0 p2
  obtain ⟨j0, v0⟩ := G_inv (s := 1) (B := 2 + k) (by norm_num) (by norm_num) (by linarith)
  have H1 : H 1 = 1 := by unfold H; norm_num
  rw [H1] at v0
  have dec : ∀ Q : ℝ, 2 * TA k Q / Q
      = 1 / k ^ 2 * (k * R5.E5L.Sum.ell k * (2 * G 1 Q / Q)
        + (∫ s in (1 - k)..(1 + k), F k s Q)
        - (∫ s in (1 - k)..(1:ℝ), S1 s Q) + ∫ s in (1:ℝ)..(1 + k), S2 s Q) := by
    intro Q
    have e1 : (∫ s in (1 - k)..(1 + k), F k s Q)
        = 2 * (∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2)) / Q := by
      unfold F
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    have e2 : ∀ c a b : ℝ, (∫ s in a..b, 2 * G s Q / Q * (s + c)⁻¹)
        = 2 * (∫ s in a..b, G s Q / (s + c)) / Q := by
      intro c a b
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun s _ => ?_
      ring
    have e3 := e2 (-(k / 2)) 1 (1 + k)
    simp only [← sub_eq_add_neg] at e3
    simp only [hS1, hS2]
    rw [e1, e2, e3]
    unfold TA
    ring
  have t0 := j0.const_mul (k * R5.E5L.Sum.ell k)
  refine ⟨?_, ?_⟩
  · simp only [dec]
    exact (((t0.add j1).sub j2).add j3).const_mul _
  -- the inner `Q` integrals are `H`
  have w1 : (∫ s in (1 - k)..(1 + k), ∫ Q in (0 : ℝ)..(2 + k), F k s Q)
      = -(k ^ 2 * log (k ^ 2 / (4 - k ^ 2))) := by
    rw [← pv k0 k1]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ab] at hs
    obtain ⟨g1, g2⟩ := G_inv (s := s) (B := 2 + k) (by linarith [hs.1]) (by linarith [hs.2])
      (by linarith [hs.2])
    have e : (fun Q => F k s Q)
        = fun Q => 2 * k / (1 - s ^ 2) * (2 * G s Q / Q - 2 * G 1 Q / Q) := by
      funext Q; unfold F; ring
    show (∫ Q in (0 : ℝ)..(2 + k), F k s Q) = 2 * k * (H s - 1) / (1 - s ^ 2)
    rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub g1 j0, g2, v0]
    ring
  have w2 : ∀ c a b : ℝ, a ≤ b → 1 / 2 ≤ a → b ≤ 3 / 2 → b ≤ 1 + k →
      (∫ s in a..b, ∫ Q in (0 : ℝ)..(2 + k), 2 * G s Q / Q * (s + c)⁻¹)
        = ∫ s in a..b, H s / (s + c) := by
    intro c a b ab' la ub uk
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ab'] at hs
    obtain ⟨_, g2⟩ := G_inv (s := s) (B := 2 + k) (la.trans hs.1) (hs.2.trans ub)
      (by linarith [hs.2])
    show (∫ Q in (0 : ℝ)..(2 + k), 2 * G s Q / Q * (s + c)⁻¹) = H s / (s + c)
    rw [intervalIntegral.integral_mul_const, g2, div_eq_mul_inv]
  have w3 := w2 (k / 2) (1 - k) 1 a1 (by linarith) (by norm_num) a2
  have w4 := w2 (-(k / 2)) 1 (1 + k) a2 (by norm_num) (by linarith) le_rfl
  simp only [← sub_eq_add_neg] at w4
  -- shift to `z` on `[1-k/2, 1+k/2]`
  have s1 : (∫ s in (1 - k)..(1:ℝ), H s / (s + k / 2))
      = ∫ z in (1 - k / 2)..(1 + k / 2), H (z - k / 2) / z := by
    have h := intervalIntegral.integral_comp_sub_right (a := 1 - k / 2) (b := 1 + k / 2)
      (fun s => H s / (s + k / 2)) (k / 2)
    rw [show 1 - k / 2 - k / 2 = 1 - k by ring, show 1 + k / 2 - k / 2 = 1 by ring] at h
    simp only [sub_add_cancel] at h
    exact h.symm
  have s2 : (∫ s in (1:ℝ)..(1 + k), H s / (s - k / 2))
      = ∫ z in (1 - k / 2)..(1 + k / 2), H (z + k / 2) / z := by
    have h := intervalIntegral.integral_comp_add_right (a := 1 - k / 2) (b := 1 + k / 2)
      (fun s => H s / (s - k / 2)) (k / 2)
    rw [show 1 - k / 2 + k / 2 = 1 by ring, show 1 + k / 2 + k / 2 = 1 + k by ring] at h
    simp only [add_sub_cancel_right] at h
    exact h.symm
  have zc : ContinuousOn (fun z : ℝ => z⁻¹) (uIcc (1 - k / 2) (1 + k / 2)) := by
    refine continuousOn_id.inv₀ fun z hz => ?_
    rw [uIcc_of_le (by linarith)] at hz
    have := hz.1
    exact (show (0 : ℝ) < z by linarith).ne'
  have h1 : IntervalIntegrable (fun z => H (z - k / 2) / z) volume (1 - k / 2) (1 + k / 2) := by
    have h := (ii_H (1 - k) 1 (by linarith) a1).comp_sub_right (k / 2)
    rw [show 1 - k + k / 2 = 1 - k / 2 by ring] at h
    exact h.mul_continuousOn zc
  have h2 : IntervalIntegrable (fun z => H (z + k / 2) / z) volume (1 - k / 2) (1 + k / 2) := by
    have h := (ii_H 1 (1 + k) (by norm_num) a2).comp_add_right (k / 2)
    rw [show 1 + k - k / 2 = 1 + k / 2 by ring] at h
    exact h.mul_continuousOn zc
  have sd : (∫ z in (1 - k / 2)..(1 + k / 2), H (z + k / 2) / z)
      - (∫ z in (1 - k / 2)..(1 + k / 2), H (z - k / 2) / z)
      = (1 - k ^ 2 / 4) * R5.E5L.Sum.ell k ^ 2 / 2
        + k ^ 2 / 2 * log (k ^ 2 / (4 - k ^ 2)) := by
    rw [← intervalIntegral.integral_sub h2 h1, ← side k0 k1]
    refine intervalIntegral.integral_congr fun z _ => ?_
    ring
  have le : R5.E5.Halves.A0 k = (1 - k ^ 2 / 4) * R5.E5L.Sum.ell k ^ 2 / (2 * k ^ 2)
      + R5.E5L.Sum.ell k / k - log (k ^ 2 / (4 - k ^ 2)) / 2 := by
    have n : (2 : ℝ) - k ≠ 0 := by linarith
    have e : R3.E3L.SmallK.l k = R5.E5L.Sum.ell k := by
      unfold R3.E3L.SmallK.l R5.E5L.Sum.ell
      congr 1
      rw [show 1 - k / 2 = (2 - k) / 2 by ring, show 1 + k / 2 = (2 + k) / 2 by ring]
      field_simp
    unfold R5.E5.Halves.A0
    rw [e]
  have key : (∫ Q in (0 : ℝ)..(2 + k), (k * R5.E5L.Sum.ell k * (2 * G 1 Q / Q)
        + (∫ s in (1 - k)..(1 + k), F k s Q)
        - (∫ s in (1 - k)..(1:ℝ), S1 s Q) + ∫ s in (1:ℝ)..(1 + k), S2 s Q))
      = k * R5.E5L.Sum.ell k - k ^ 2 * log (k ^ 2 / (4 - k ^ 2))
        + ((1 - k ^ 2 / 4) * R5.E5L.Sum.ell k ^ 2 / 2
          + k ^ 2 / 2 * log (k ^ 2 / (4 - k ^ 2))) := by
    rw [intervalIntegral.integral_add ((t0.add j1).sub j2) j3,
      intervalIntegral.integral_sub (t0.add j1) j2, intervalIntegral.integral_add t0 j1,
      intervalIntegral.integral_const_mul, v0, v1, v2, v3, w1]
    simp only [hS1, hS2]
    rw [w3, w4, s1, s2, ← sd]
    ring
  simp only [dec]
  rw [intervalIntegral.integral_const_mul, key, le]
  have := k0.ne'
  field_simp
  ring

/-- E5-6' in the variable `y = Q²`, the form used by `Phys.first`. -/
theorem TA_first_y {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    (∫ y in (0 : ℝ)..(2 + k) ^ 2, TA k (√y) / y) = R5.E5.Halves.A0 k := by
  have B0 : (0 : ℝ) ≤ 2 + k := by linarith
  have cv := integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 2 + k)
    (f := fun Q => Q ^ 2) (f' := fun Q => 2 * Q) (g := fun y => TA k (√y) / y) (by fun_prop)
    (fun Q _ => by simpa using hasDerivAt_pow 2 Q)
    (fun Q hQ => by
      rw [min_eq_left B0] at hQ
      linarith [hQ.1])
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at cv
  rw [← cv, ← (TA_first k0 k1).2]
  refine intervalIntegral.integral_congr fun Q hQ => ?_
  rw [uIcc_of_le B0] at hQ
  simp only [Function.comp, sqrt_sq hQ.1]
  by_cases h : Q = 0
  · simp [h]
  field_simp

/-- An instance. -/
theorem TA_first_half :
    (∫ y in (0 : ℝ)..(5 / 2) ^ 2, TA (1 / 2) (√y) / y) = R5.E5.Halves.A0 (1 / 2) := by
  have h := TA_first_y (k := 1 / 2) (by norm_num) le_rfl
  rwa [show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num] at h

end R5.E5L.Eq6

#print axioms R5.E5L.Eq6.TA_first
#print axioms R5.E5L.Eq6.TA_first_y
#print axioms R5.E5L.Eq6.TA_first_half