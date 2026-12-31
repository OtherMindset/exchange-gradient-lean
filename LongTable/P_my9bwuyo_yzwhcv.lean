import LongTable.P_my9btdxv_ngrt8t

/-!
Exchange gradient. The screened response built from a density `T` that equals the integral of
formulas (a), (b) of my980c68-cvzcb9 up to `y = (2-k)²` and satisfies three facts beyond it has
limit points exactly `[1/36, 5/72]`. Those three facts, and the reduction of the many-body
integral to `T`, are paper derivations and are not machine-checked.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R3.E3L.Ray R4.E4L.Density R4.E4L.Bound R4.E4L.Final R4.E4L.Setup

noncomputable section

set_option maxHeartbeats 800000

namespace R4.E4L.Response

/-- The bounds of `R4.E4L.Bound.Data` follow from `Phys`. -/
theorem data {T : ℝ → ℝ → ℝ} {B : ℝ} (B0 : 0 ≤ B) (h : ∀ k ∈ Ioo (0 : ℝ) (1 / 2), Phys (T k) k B) :
    Data (fun k y => T k y + ind y) (fun k => (2 + k) ^ 2) (12 + 10 * B) (1 / 2) := by
  have main : ∀ k ∈ Ioo (0 : ℝ) (1 / 2),
      IntervalIntegrable (fun y => (T k y + ind y) / y) volume 0 ((2 + k) ^ 2) ∧
      (∀ y ∈ Ioo 0 (k ^ 2), |T k y + ind y - M k y| ≤ k ^ 4 / 6 * (√y / k)) ∧
      (∀ y ∈ Icc (k ^ 2) ((2 - k) ^ 2), |T k y + ind y| ≤ k ^ 2 * (k ^ 2 / 5 + y / 45)) ∧
      (∀ m : ℝ, 0 < m → k ^ 2 + m ^ 2 < 1 →
        |∫ y in (1 : ℝ)..(2 + k) ^ 2, (T k y + ind y) / (y * (y + m ^ 2))|
          ≤ (12 + 10 * B) * k ^ 2) ∧
      |(∫ y in (0 : ℝ)..(2 + k) ^ 2, (T k y + ind y) / y) - k ^ 2 / 36| ≤ k ^ 4 / 15 := by
    intro k hk
    have k0 : 0 < k := hk.1
    have k1 : k ≤ 1 / 2 := hk.2.le
    have H := h k hk
    have u0 : 0 < k ^ 2 := by positivity
    have u1 : k ^ 2 ≤ 1 / 4 := by nlinarith
    set Y1 := (2 - k) ^ 2 with hY1
    set Y := (2 + k) ^ 2 with hY
    have Y1l : 9 / 4 ≤ Y1 := by rw [hY1]; nlinarith
    have Y14 : Y1 ≤ 4 := by rw [hY1]; nlinarith
    have Y4 : 4 ≤ Y := by rw [hY]; nlinarith
    have indlt : ∀ y ∈ Ico 0 Y1, ind y = y / 4 := fun y hy => by
      simp only [ind, ite_eq_left (hy.2.trans_le Y14)]
    -- low part
    have low : ∀ y ∈ Ioo 0 (k ^ 2), |T k y + ind y - M k y| ≤ k ^ 4 / 6 * (√y / k) := by
      intro y hy
      have sk : √y ≤ k := (sqrt_le_left k0.le).2 hy.2.le
      have yY : y < Y1 := by linarith [hy.2]
      rw [H.inner y ⟨hy.1.le, yY.le⟩, indlt y ⟨hy.1.le, yY⟩, Tin_low sk]
      have t := T_low k0 k1 (sqrt_nonneg y) sk
      have l : lead k (√y) = M k y := rfl
      rw [sq_sqrt hy.1.le, l] at t
      refine t.trans (le_of_eq ?_)
      have := k0.ne'
      field_simp
    -- middle part
    set C := (∫ q in (0 : ℝ)..k, 2 * P k q) + k * ell k / 4 with hC
    obtain ⟨l1, l2⟩ := ell_bounds k0.le k1
    have Cb : |C| ≤ k ^ 4 / 5 := by
      have t := T_low k0 k1 k0.le le_rfl
      have l : lead k k = 0 := by unfold lead; rw [div_self k0.ne']; ring
      rw [l, sub_zero] at t
      have a := mul_le_mul_of_nonneg_left l1 k0.le
      have b := mul_le_mul_of_nonneg_left l2 k0.le
      have t' := abs_le.1 t
      have k4 : 0 ≤ k ^ 4 := by positivity
      rw [hC, abs_le]
      constructor <;> nlinarith [t'.1, t'.2]
    set e := ell k / k - 1 with he
    have e0 : 0 ≤ e := by rw [he, le_sub_iff_add_le, zero_add, one_le_div k0]; exact l1
    have e1 : e ≤ 4 / 45 * k ^ 2 := by
      rw [he, sub_le_iff_le_add, div_le_iff₀ k0]; nlinarith
    have mid : ∀ y ∈ Icc (k ^ 2) Y1, |T k y + ind y| ≤ k ^ 2 * (k ^ 2 / 5 + y / 45) := by
      intro y hy
      have y0 : 0 ≤ y := u0.le.trans hy.1
      have iy : ind y = y / 4 := by
        unfold ind
        split_ifs with c
        · rfl
        · exfalso
          have : y = Y1 := le_antisymm hy.2 (Y14.trans (not_lt.1 c))
          have : Y1 < 4 := by rw [hY1]; nlinarith
          linarith [not_lt.1 c]
      have id : T k y + ind y = C - e * y / 4 := by
        rw [H.inner y ⟨y0, hy.2⟩, iy, Tin_high k0 k1 hy.1, hC, he]
        have := k0.ne'
        field_simp
        ring
      have a := mul_le_mul_of_nonneg_right e1 y0
      have b : 0 ≤ e * y := mul_nonneg e0 y0
      have c := abs_le.1 Cb
      rw [id, abs_le]
      constructor <;> nlinarith [c.1, c.2]
    have small : ∀ y ∈ Ioc 0 Y1, |T k y + ind y| ≤ k ^ 2 := by
      intro y hy
      rcases lt_or_ge y (k ^ 2) with c | c
      · have a := low y ⟨hy.1, c⟩
        have s : √y ≤ k := (sqrt_le_left k0.le).2 c.le
        set t := √y / k with ht
        have t0 : 0 ≤ t := div_nonneg (sqrt_nonneg _) k0.le
        have t1 : t ≤ 1 := (div_le_one k0).2 s
        have m : |M k y| ≤ k ^ 2 / 12 := by
          have i : M k y = -(k ^ 2 / 12 * (t * (1 - t) ^ 3)) := by unfold M; rw [ht]; ring
          have p : t * (1 - t) ^ 3 ≤ 1 :=
            (mul_le_mul t1 (pow_le_one₀ (by linarith) (by linarith)) (pow_nonneg (by linarith) 3)
              zero_le_one).trans (one_mul 1).le
          have q : 0 ≤ t * (1 - t) ^ 3 := mul_nonneg t0 (pow_nonneg (by linarith) 3)
          rw [i, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) q)]
          exact mul_le_of_le_one_right (by positivity) p
        have b : k ^ 4 / 6 * t ≤ k ^ 4 / 6 := mul_le_of_le_one_right (by positivity) t1
        have d : k ^ 4 ≤ k ^ 2 := pow_le_pow_of_le_one k0.le (by linarith) (by norm_num)
        have tri := abs_add_le (T k y + ind y - M k y) (M k y)
        rw [sub_add_cancel] at tri
        linarith
      · refine (mid y ⟨c, hy.2⟩).trans (mul_le_of_le_one_right u0.le ?_)
        linarith [hy.2]
    -- integrability
    have ciT : ContinuousOn (Tin k) (uIcc 0 Y1) := by
      have k2 : (0 : ℝ) ≤ 2 - k := by linarith
      have io : IntegrableOn (fun q => 2 * qT k q) (uIcc 0 (2 - k)) volume := by
        rw [uIcc_of_le k2]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le k2).1 (qT_int k0 k1 k2)
      have c := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := 2 - k) io
      refine c.comp continuous_sqrt.continuousOn fun y hy => ?_
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ Y1)] at hy
      rw [uIcc_of_le k2]
      exact ⟨sqrt_nonneg _, (sqrt_le_left k2).2 hy.2⟩
    have Ti1 : IntervalIntegrable (T k) volume 0 Y1 := by
      refine ciT.intervalIntegrable.congr fun y hy => ?_
      rw [uIoc_of_le (by linarith)] at hy
      exact (H.inner y ⟨hy.1.le, hy.2⟩).symm
    have indi : ∀ a b : ℝ, IntervalIntegrable ind volume a b := by
      intro a b
      have e : ind = (Iio (4 : ℝ)).indicator fun y => y / 4 := by
        funext y; simp [ind, indicator_apply]
      have c : IntervalIntegrable (fun y : ℝ => y / 4) volume a b :=
        (continuous_id.div_const 4).intervalIntegrable _ _
      rw [e]
      exact ⟨c.1.indicator measurableSet_Iio, c.2.indicator measurableSet_Iio⟩
    have D1 : IntervalIntegrable (fun y => T k y + ind y) volume 0 Y1 := Ti1.add (indi _ _)
    have D2 : IntervalIntegrable (fun y => T k y + ind y) volume Y1 Y := H.int.add (indi _ _)
    have inv : ∀ a b : ℝ, 0 < a → 0 < b → ∀ w : ℝ, 0 ≤ w →
        ContinuousOn (fun y => (y * (y + w))⁻¹) (uIcc a b) := by
      intro a b a0 b0 w w0
      refine (continuousOn_id.mul (continuousOn_id.add continuousOn_const)).inv₀ fun y hy => ?_
      have : 0 < y := (lt_min a0 b0).trans_le hy.1
      exact (mul_pos this (show 0 < y + w by positivity)).ne'
    have low_int : IntervalIntegrable (fun y => (T k y + ind y) / y) volume 0 (k ^ 2) := by
      have a := M_div_int k0
      have b : IntervalIntegrable (fun y => (T k y + ind y - M k y) / y) volume 0 (k ^ 2) := by
        have g : IntervalIntegrable (fun y : ℝ => k ^ 3 / 6 * y ^ (-(1 / 2) : ℝ)) volume 0
            (k ^ 2) := (intervalIntegrable_rpow' (by norm_num)).const_mul _
        have s : uIcc 0 (k ^ 2) ⊆ uIcc 0 Y1 := by
          rw [uIcc_of_le u0.le, uIcc_of_le (by linarith)]
          exact Icc_subset_Icc le_rfl (by linarith)
        have mD := ((D1.mono_set s).sub ((M_cont k).intervalIntegrable 0 (k ^ 2)))
        refine g.mono_fun' ?_ ?_
        · have := mD.def'.aestronglyMeasurable.mul (measurable_inv.aestronglyMeasurable
            (μ := volume.restrict (uIoc 0 (k ^ 2))))
          exact this
        · rw [uIoc_of_le u0.le]
          refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
          filter_upwards [MeasureTheory.Measure.ae_ne volume (k ^ 2)] with y yk hy
          have y0 := hy.1
          have q : √y * √y = y := mul_self_sqrt y0.le
          have s0 : 0 < √y := sqrt_pos.2 y0
          have i : k ^ 3 / 6 * y ^ (-(1 / 2) : ℝ) = k ^ 4 / 6 * (√y / k) / y := by
            rw [rpow_neg y0.le, ← sqrt_eq_rpow]
            generalize √y = z at s0 q ⊢
            subst q
            have := s0.ne'
            have := k0.ne'
            field_simp
          rw [i, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos y0]
          exact div_le_div_of_nonneg_right (low y ⟨y0, lt_of_le_of_ne hy.2 yk⟩) y0.le
      refine (a.add b).congr fun y _ => ?_
      show (M k y / y) + ((T k y + ind y - M k y) / y) = (T k y + ind y) / y
      ring
    have restI : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (fun y => T k y + ind y) volume a b →
        IntervalIntegrable (fun y => (T k y + ind y) / y) volume a b := by
      intro a b a0 b0 i
      exact i.mul_continuousOn (g := fun y => y⁻¹) (continuousOn_id.inv₀ fun y hy =>
        ((lt_min a0 b0).trans_le hy.1).ne')
    have D1' : IntervalIntegrable (fun y => T k y + ind y) volume (k ^ 2) Y1 := by
      refine D1.mono_set ?_
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc u0.le le_rfl
    have allI : IntervalIntegrable (fun y => (T k y + ind y) / y) volume 0 Y :=
      (low_int.trans (restI _ _ u0 (by linarith) D1')).trans
        (restI _ _ (by linarith) (by linarith) D2)
    -- zero
    have zero : |(∫ y in (0 : ℝ)..Y, (T k y + ind y) / y) - k ^ 2 / 36| ≤ k ^ 4 / 15 := by
      have hg : IntervalIntegrable (fun y : ℝ => y / 4 * y⁻¹) volume 0 4 := by
        refine (intervalIntegrable_const (c := (1 / 4 : ℝ))).congr fun y hy => ?_
        rw [uIoc_of_le (by norm_num)] at hy
        have := hy.1.ne'
        field_simp
      obtain ⟨a, b⟩ := ind_int (fun y => y⁻¹) Y4 hg
      have v : (∫ y in (0 : ℝ)..4, y / 4 * y⁻¹) = 1 := by
        have : (∫ y in (0 : ℝ)..4, y / 4 * y⁻¹) = ∫ _ in (0 : ℝ)..4, (1 / 4 : ℝ) := by
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
          rw [uIoc_of_le (by norm_num)] at hy
          have := hy.1.ne'
          field_simp
        rw [this, intervalIntegral.integral_const]
        norm_num
      have Ta : IntervalIntegrable (fun y => T k y / y) volume 0 Y := by
        refine (allI.sub a).congr fun y _ => ?_
        show (T k y + ind y) / y - ind y * y⁻¹ = T k y / y
        ring
      have s : (∫ y in (0 : ℝ)..Y, (T k y + ind y) / y) = R3.E3L.SmallK.I k + 1 := by
        rw [← v, ← b, ← H.first, ← intervalIntegral.integral_add Ta a]
        exact intervalIntegral.integral_congr fun y _ => by ring
      rw [s]
      exact eq3_rate k0 k1
    -- high
    have high : ∀ m : ℝ, 0 < m → k ^ 2 + m ^ 2 < 1 →
        |∫ y in (1 : ℝ)..Y, (T k y + ind y) / (y * (y + m ^ 2))| ≤ (12 + 10 * B) * k ^ 2 := by
      intro m m0 r1
      set w := m ^ 2 with hw
      have w0 : 0 ≤ w := sq_nonneg m
      have w1 : w ≤ 1 := by linarith
      have D1'' : IntervalIntegrable (fun y => T k y + ind y) volume 1 Y1 := by
        refine D1.mono_set ?_
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc zero_le_one le_rfl
      have E1 : IntervalIntegrable (fun y => (T k y + ind y) / (y * (y + w))) volume 1 Y1 :=
        D1''.mul_continuousOn (inv 1 Y1 one_pos (by linarith) w w0)
      have E2 : IntervalIntegrable (fun y => (T k y + ind y) / (y * (y + w))) volume Y1 Y :=
        D2.mul_continuousOn (inv Y1 Y (by linarith) (by linarith) w w0)
      have P1 : |∫ y in (1 : ℝ)..Y1, (T k y + ind y) / (y * (y + w))| ≤ k ^ 2 := by
        have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := Y1)
          (C := k ^ 2 / 4) (f := fun y => (T k y + ind y) / (y * (y + w))) (fun y hy => ?_)
        · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Y1 - 1)] at b
          refine b.trans ?_
          have := mul_le_mul_of_nonneg_left (show Y1 - 1 ≤ 3 by linarith)
            (show 0 ≤ k ^ 2 / 4 by positivity)
          linarith
        · rw [uIoc_of_le (by linarith)] at hy
          have y1 : 1 ≤ y := hy.1.le
          have y0 : 0 < y := by linarith
          have yy : y ≤ y * (y + w) := le_mul_of_one_le_right y0.le (by linarith)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le y0 yy),
            div_le_iff₀ (lt_of_lt_of_le y0 yy)]
          refine (mid y ⟨by linarith, hy.2⟩).trans ?_
          have a : k ^ 2 / 5 + y / 45 ≤ y / 4 := by linarith
          have := mul_le_mul_of_nonneg_left (a.trans (by linarith : y / 4 ≤ y * (y + w) / 4)) u0.le
          exact this.trans (le_of_eq (by ring))
      have bd3 : ∀ y ∈ Ioc Y1 Y, |T k y + ind y| ≤ B + 1 := by
        intro y hy
        have a := H.bd y ⟨hy.1.le, hy.2⟩
        have b : |ind y| ≤ 1 := by
          unfold ind
          split_ifs with c
          · rw [abs_of_nonneg (by linarith [hy.1])]; linarith
          · rw [abs_zero]; exact zero_le_one
        exact (abs_add_le _ _).trans (add_le_add a b)
      have S : |∫ y in Y1..Y, (T k y + ind y)| ≤ 5 * k ^ 2 := by
        have s1 : (∫ y in (0 : ℝ)..Y1, ind y) = Y1 ^ 2 / 8 := by
          have : (∫ y in (0 : ℝ)..Y1, ind y) = ∫ y in (0 : ℝ)..Y1, y / 4 := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [MeasureTheory.Measure.ae_ne volume Y1] with y yy hy
            rw [uIoc_of_le (by linarith)] at hy
            exact indlt y ⟨hy.1.le, lt_of_le_of_ne hy.2 yy⟩
          rw [this, intervalIntegral.integral_div, integral_id]; ring
        have s2 : (∫ y in (0 : ℝ)..Y, ind y) = 2 := by
          have hg : IntervalIntegrable (fun y : ℝ => y / 4 * 1) volume 0 4 :=
            (by fun_prop : Continuous fun y : ℝ => y / 4 * 1).intervalIntegrable _ _
          have b := (ind_int (fun _ => 1) Y4 hg).2
          simp only [mul_one] at b
          rw [b, intervalIntegral.integral_div, integral_id]; norm_num
        have T2 : (∫ y in (0 : ℝ)..Y1, T k y) + (∫ y in Y1..Y, T k y)
            = -(2 * R3.E3L.SmallK.f (k / 2) ^ 2) := by
          rw [integral_add_adjacent_intervals Ti1 H.int]; exact H.sum
        have I2 : (∫ y in (0 : ℝ)..Y1, ind y) + (∫ y in Y1..Y, ind y) = 2 := by
          rw [integral_add_adjacent_intervals (indi _ _) (indi _ _)]; exact s2
        have a1 : (∫ y in (0 : ℝ)..Y1, (T k y + ind y))
            = (∫ y in (0 : ℝ)..Y1, T k y) + ∫ y in (0 : ℝ)..Y1, ind y :=
          intervalIntegral.integral_add Ti1 (indi _ _)
        have a2 : (∫ y in Y1..Y, (T k y + ind y))
            = (∫ y in Y1..Y, T k y) + ∫ y in Y1..Y, ind y :=
          intervalIntegral.integral_add H.int (indi _ _)
        have id : (∫ y in Y1..Y, (T k y + ind y))
            = (2 - 2 * R3.E3L.SmallK.f (k / 2) ^ 2) - ∫ y in (0 : ℝ)..Y1, (T k y + ind y) := by
          linarith
        have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Y1)
          (C := k ^ 2) (f := fun y => T k y + ind y) (fun y hy => by
            rw [uIoc_of_le (by linarith)] at hy
            exact small y hy)
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Y1)] at b
        have c := mul_le_mul_of_nonneg_left Y14 u0.le
        rw [id]
        refine (abs_sub _ _).trans ?_
        linarith [f_bounds k0 k1]
      set c := (4 * (4 + w))⁻¹ with hc
      have c0 : 0 ≤ c := inv_nonneg.2 (by positivity)
      have c1 : c ≤ 1 / 16 := by
        rw [hc, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
      have rest : IntervalIntegrable (fun y => (T k y + ind y) * ((y * (y + w))⁻¹ - c))
          volume Y1 Y :=
        D2.mul_continuousOn ((inv Y1 Y (by linarith) (by linarith) w w0).sub continuousOn_const)
      have P2 : |∫ y in Y1..Y, (T k y + ind y) / (y * (y + w))|
          ≤ (5 / 16 + 10 * (B + 1)) * k ^ 2 := by
        have split : (∫ y in Y1..Y, (T k y + ind y) / (y * (y + w)))
            = c * (∫ y in Y1..Y, (T k y + ind y))
              + ∫ y in Y1..Y, (T k y + ind y) * ((y * (y + w))⁻¹ - c) := by
          rw [← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (D2.const_mul c) rest]
          exact intervalIntegral.integral_congr fun y _ => by ring
        have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := Y1) (b := Y)
          (C := (B + 1) * (5 * k / 4)) (f := fun y => (T k y + ind y) * ((y * (y + w))⁻¹ - c))
          (fun y hy => ?_)
        · have len : Y - Y1 = 8 * k := by rw [hY, hY1]; ring
          rw [Real.norm_eq_abs, len, abs_of_pos (by linarith : (0 : ℝ) < 8 * k)] at b
          have a : |c * (∫ y in Y1..Y, (T k y + ind y))| ≤ 1 / 16 * (5 * k ^ 2) := by
            rw [abs_mul, abs_of_nonneg c0]
            exact mul_le_mul c1 S (abs_nonneg _) (by norm_num)
          rw [split]
          refine (abs_add_le _ _).trans ((add_le_add a b).trans (le_of_eq (by ring)))
        · rw [uIoc_of_le (by linarith)] at hy
          have y2 : 2 ≤ y := by linarith [hy.1]
          have y0 : 0 < y := by linarith
          have yw : 0 < y * (y + w) := mul_pos y0 (by linarith)
          have d : |y - 4| ≤ 5 * k := by
            have a1 := hy.1
            have a2 := hy.2
            rw [hY1] at a1
            rw [hY] at a2
            rw [abs_le]
            constructor <;> nlinarith
          have phi : |(y * (y + w))⁻¹ - c| ≤ 5 * k / 4 := by
            have i : (y * (y + w))⁻¹ - c
                = (4 - y) * ((y + 4 + w) / (y * (y + w) * (4 * (4 + w)))) := by
              rw [hc]
              have := yw.ne'
              have : (4 : ℝ) + w ≠ 0 := by positivity
              field_simp
              ring
            have den : 0 < y * (y + w) * (4 * (4 + w)) := mul_pos yw (by positivity)
            have q : (y + 4 + w) / (y * (y + w) * (4 * (4 + w))) ≤ 1 / 4 := by
              rw [div_le_iff₀ den]
              have a : 2 * (y + w) ≤ y * (y + w) := mul_le_mul_of_nonneg_right y2 (by linarith)
              have b : y * (y + w) * 4 ≤ y * (y + w) * (4 + w) :=
                mul_le_mul_of_nonneg_left (by linarith) yw.le
              nlinarith
            have q0 : 0 ≤ (y + 4 + w) / (y * (y + w) * (4 * (4 + w))) :=
              div_nonneg (by linarith) den.le
            rw [i, abs_mul, abs_of_nonneg q0, abs_sub_comm]
            refine (mul_le_mul d q q0 (by positivity)).trans (le_of_eq (by ring))
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (bd3 y hy) phi (abs_nonneg _) (by linarith)
      rw [← integral_add_adjacent_intervals E1 E2]
      refine (abs_add_le _ _).trans ?_
      have : 0 ≤ k ^ 2 * (12 + 10 * B - (1 + (5 / 16 + 10 * (B + 1)))) :=
        mul_nonneg u0.le (by linarith)
      linarith
    exact ⟨allI, low, mid, high, zero⟩
  refine ⟨by linarith, fun k hk => by nlinarith [hk.1], fun k hk => (main k hk).1, ?_, ?_, ?_, ?_⟩
  · intro k hk y hy
    refine ((main k hk).2.1 y hy).trans (mul_le_mul_of_nonneg_right ?_
      (div_nonneg (sqrt_nonneg _) hk.1.le))
    have p : 0 ≤ k ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_right (show (1 / 6 : ℝ) ≤ 12 + 10 * B by linarith) p
    linarith
  · intro k hk y hy
    have y0 : 0 ≤ y := (sq_nonneg k).trans hy.1
    have yY : y ≤ (2 - k) ^ 2 := hy.2.trans (by nlinarith [hk.2])
    refine ((main k hk).2.2.1 y ⟨hy.1, yY⟩).trans ?_
    have a : k ^ 2 / 5 + y / 45 ≤ k ^ 2 + y := by have := sq_nonneg k; linarith
    have b := mul_le_mul_of_nonneg_left a (sq_nonneg k)
    have c : 0 ≤ k ^ 2 * (k ^ 2 + y) := mul_nonneg (sq_nonneg k) (add_nonneg (sq_nonneg k) y0)
    have d := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 12 + 10 * B by linarith) c
    exact b.trans (le_trans (le_of_eq (one_mul _).symm) (d.trans (le_of_eq (by ring))))
  · intro k hk m m0 r1
    exact ((main k hk).2.2.2.1 m m0 r1).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg k))
  · intro k hk
    have u0 : 0 < k ^ 2 := pow_pos hk.1 2
    have l : 0 ≤ log (1 / k ^ 2) := log_nonneg (by
      rw [le_div_iff₀ u0]; nlinarith [hk.1, hk.2])
    refine (main k hk).2.2.2.2.trans ?_
    have p : 0 ≤ k ^ 4 := by positivity
    have a := mul_le_mul_of_nonneg_right (show (1 / 15 : ℝ) ≤ 12 + 10 * B by linarith) p
    have b := le_mul_of_one_le_right (mul_nonneg (show (0 : ℝ) ≤ 12 + 10 * B by linarith) p)
      (show 1 ≤ 1 + log (1 / k ^ 2) by linarith)
    linarith

lemma K_eq {T : ℝ → ℝ → ℝ} {B k m : ℝ} (B0 : 0 ≤ B)
    (h : ∀ k ∈ Ioo (0 : ℝ) (1 / 2), Phys (T k) k B) (hk : k ∈ Ioo (0 : ℝ) (1 / 2)) (m0 : 0 < m) :
    K T k m = Kof (fun k y => T k y + ind y) (fun k => (2 + k) ^ 2) k m := by
  have D := data B0 h
  have Y4 : 4 ≤ (2 + k) ^ 2 := by nlinarith [hk.1]
  have w0 : 0 < m ^ 2 := by positivity
  obtain ⟨a, b⟩ := ind_screen w0 Y4
  have all : IntervalIntegrable (fun y => (T k y + ind y) / (y + m ^ 2)) volume 0 ((2 + k) ^ 2) := by
    have c : ContinuousOn (fun y => y / (y + m ^ 2)) (uIcc 0 ((2 + k) ^ 2)) := by
      refine continuousOn_id.div (continuousOn_id.add continuousOn_const) fun y hy => ?_
      rw [uIcc_of_le (by linarith)] at hy
      have := hy.1
      exact (show 0 < y + m ^ 2 by positivity).ne'
    refine ((D.int k hk).mul_continuousOn c).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume (0 : ℝ)] with y y0 _
    field_simp
  have Ta : IntervalIntegrable (fun y => T k y / (y + m ^ 2)) volume 0 ((2 + k) ^ 2) := by
    refine (all.sub a).congr fun y _ => ?_
    show (T k y + ind y) / (y + m ^ 2) - ind y / (y + m ^ 2) = T k y / (y + m ^ 2)
    ring
  have s : (∫ y in (0 : ℝ)..(2 + k) ^ 2, (T k y + ind y) / (y + m ^ 2))
      = (∫ y in (0 : ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2)) - I0 (m ^ 2) := by
    rw [sub_eq_add_neg, ← b, ← intervalIntegral.integral_add Ta a]
    exact intervalIntegral.integral_congr fun y _ => by ring
  unfold K Kof
  rw [s]

/-- **The error bound for the response built from `T`.** -/
theorem error_bound {T : ℝ → ℝ → ℝ} {B : ℝ} (B0 : 0 ≤ B)
    (h : ∀ k ∈ Ioo (0 : ℝ) (1 / 2), Phys (T k) k B) {k m : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 2))
    (m0 : 0 < m) (r1 : k ^ 2 + m ^ 2 < 1) :
    |K T k m - F (k / m)|
      ≤ 6 * (12 + 10 * B) * ((k ^ 2 + m ^ 2) * (1 + log (1 / (k ^ 2 + m ^ 2)))) := by
  rw [K_eq B0 h hk m0]
  exact R4.E4L.Bound.error_bound (data B0 h) (by norm_num) hk m0 r1

/-- **The limit points of the response built from `T` are exactly `[1/36, 5/72]`.** -/
theorem limit_points {T : ℝ → ℝ → ℝ} {B : ℝ} (B0 : 0 ≤ B)
    (h : ∀ k ∈ Ioo (0 : ℝ) (1 / 2), Phys (T k) k B) :
    {x | MapClusterPt x nq fun p => K T p.1 p.2} = Icc (1 / 36) (5 / 72) := by
  have eq : (fun p : ℝ × ℝ => K T p.1 p.2)
      =ᶠ[nq] fun p => Kof (fun k y => T k y + ind y) (fun k => (2 + k) ^ 2) p.1 p.2 := by
    have a : ∀ᶠ p : ℝ × ℝ in nq, p.1 < 1 / 2 := by
      have : Iio (1 / 2 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
        prod_mem_nhds (Iio_mem_nhds (by norm_num)) univ_mem
      exact (show ∀ᶠ p : ℝ × ℝ in nq, p ∈ Iio (1 / 2 : ℝ) ×ˢ (univ : Set ℝ) from
        nhdsWithin_le_nhds this).mono fun p hp => hp.1
    have b : ∀ᶠ p : ℝ × ℝ in nq, p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
    filter_upwards [a, b] with p hp q
    exact K_eq B0 h ⟨q.1, hp⟩ q.2
  rw [← R4.E4L.Bound.limit_points (data B0 h) (by norm_num) (by norm_num)]
  ext x
  simp only [mem_ofPred_eq, MapClusterPt, ClusterPt, Filter.map_congr eq]

end R4.E4L.Response

#print axioms R4.E4L.Response.error_bound
#print axioms R4.E4L.Response.limit_points