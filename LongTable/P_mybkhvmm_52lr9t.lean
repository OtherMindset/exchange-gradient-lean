import LongTable.P_mya3wmr9_4r71cr
import LongTable.P_mya4egbt_lpwumx

/-!
Exchange gradient, regulator family, file 1 of 4: estimates.

`T` is the density of the imported posts (R5.E5L.Sum.T, my9kwrr2-gbc57d), written out again in file 2;
`ind y = y/4` for `y < 4` and `0` otherwise (R4.E4L.Setup, my9btdxv-ngrt8t), so `-ind` is the density
of the uniform gas; `D = T + ind`. For a bounded measurable weight `η`, `∫ D(k,y)/y η(y) dy` is
computed to order `k²`: the only part that survives is
`-(k²/6) ∫₀¹ (1-t)³ η(k²t²) dt`, from the region `y < k²`.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R4.E4L.Density R4.E4L.Bound R4.E4L.Final R4.E4L.Setup

noncomputable section

set_option maxHeartbeats 800000

namespace R14.E14C.Est

def D (k y : ℝ) : ℝ := R5.E5L.Sum.T k y + ind y

lemma phys {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 2)) : Phys (R5.E5L.Sum.T k) k 31 :=
  R5.E5L.Red.phys_of_inner_first hk.1 hk.2.le (R6.E6.Inner.inner hk.1 hk.2.le)
    (R6.E6LA.Third.first hk.1 hk.2.le)

lemma data : Data D (fun k => (2 + k) ^ 2) (12 + 10 * 31) (1 / 2) :=
  R4.E4L.Response.data (T := R5.E5L.Sum.T) (by norm_num) fun _ hk => phys hk

lemma prod_int {f η : ℝ → ℝ} {a b H : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (m : Measurable η) (hH : ∀ y, 0 < y → |η y| ≤ H) :
    IntervalIntegrable (fun y => f y * η y) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab] at hf ⊢
  exact Integrable.mul_bdd (c := H) hf m.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun y hy => hH y (a0.trans_lt hy.1)))

lemma abs_int {η : ℝ → ℝ} {a b H : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b)
    (m : Measurable η) (hH : ∀ y, 0 < y → |η y| ≤ H) :
    IntervalIntegrable (fun y => |η y|) volume a b := by
  have h := prod_int a0 ab (intervalIntegrable_const (c := (1 : ℝ))) (continuous_abs.measurable.comp m)
    (H := H) (fun y hy => by
      rw [Function.comp_apply, abs_abs]; exact hH y hy)
  simpa only [one_mul, Function.comp_apply] using h

lemma rt_int (a b : ℝ) : IntervalIntegrable (fun y : ℝ => y ^ (-(1 / 2) : ℝ)) volume a b :=
  intervalIntegrable_rpow' (by norm_num)

lemma rt_val {c : ℝ} (c0 : 0 ≤ c) : (∫ y in (0 : ℝ)..c ^ 2, y ^ (-(1 / 2) : ℝ)) = 2 * c := by
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num
  rw [← sqrt_eq_rpow, sqrt_sq c0]
  ring

lemma rt_eq {y : ℝ} (y0 : 0 < y) : y ^ (-(1 / 2) : ℝ) = √y / y := by
  have q : √y * √y = y := mul_self_sqrt y0.le
  have s : 0 < √y := sqrt_pos.2 y0
  rw [rpow_neg y0.le, ← sqrt_eq_rpow, eq_div_iff y0.ne']
  nth_rw 2 [← q]
  field_simp

/-! ### The region `y < k²` -/

lemma sub_int {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 2)) {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b)
    (bY : b ≤ (2 + k) ^ 2) : IntervalIntegrable (fun y => D k y / y) volume a b := by
  refine (data.int k hk).mono_set ?_
  rw [uIcc_of_le ab, uIcc_of_le (sq_nonneg _)]
  exact Icc_subset_Icc a0 bY

lemma model {k : ℝ} (k0 : 0 < k) (η : ℝ → ℝ) :
    (∫ y in (0 : ℝ)..k ^ 2, M k y / y * η y)
      = -(k ^ 2 / 6) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * η ((k * t) ^ 2) := by
  have v := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun Q : ℝ => Q ^ 2) (f' := fun Q => 2 * Q) (g := fun y => M k y / y * η y)
    (a := 0) (b := k)
    (Continuous.continuousOn (by fun_prop))
    (fun Q _ => by simpa using hasDerivAt_pow 2 Q)
    (fun Q hQ => by
      rw [min_eq_left k0.le, max_eq_right k0.le] at hQ
      exact mul_nonneg zero_le_two hQ.1.le)
  rw [zero_pow two_ne_zero] at v
  rw [← v]
  have e : (∫ Q in (0 : ℝ)..k, ((fun y => M k y / y * η y) ∘ fun Q => Q ^ 2) Q * (2 * Q))
      = ∫ Q in (0 : ℝ)..k, -(k / 6) * ((1 - Q / k) ^ 3 * η ((k * (Q / k)) ^ 2)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume (0 : ℝ)] with Q Q0 hQ
    rw [uIoc_of_le k0.le] at hQ
    have := k0.ne'
    rw [mul_div_cancel₀ _ this]
    simp only [Function.comp_apply, M, sqrt_sq hQ.1.le]
    field_simp
    ring
  rw [e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t => (1 - t) ^ 3 * η ((k * t) ^ 2)) k0.ne',
    zero_div, div_self k0.ne', smul_eq_mul]
  ring

lemma low {k H : ℝ} {η : ℝ → ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 2)) (m : Measurable η)
    (hH : ∀ y, 0 < y → |η y| ≤ H) :
    |(∫ y in (0 : ℝ)..k ^ 2, D k y / y * η y)
        + k ^ 2 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * η ((k * t) ^ 2)| ≤ 644 * H * k ^ 4 := by
  have k0 := hk.1
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 1 one_pos)
  have u0 : 0 < k ^ 2 := by positivity
  have i1 := prod_int le_rfl u0.le (sub_int hk le_rfl u0.le (by nlinarith)) m hH
  have i2 := prod_int le_rfl u0.le (M_div_int k0) m hH
  have e : (∫ y in (0 : ℝ)..k ^ 2, D k y / y * η y)
        + k ^ 2 / 6 * (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * η ((k * t) ^ 2))
      = ∫ y in (0 : ℝ)..k ^ 2, (D k y / y * η y - M k y / y * η y) := by
    rw [intervalIntegral.integral_sub i1 i2, model k0]; ring
  have b := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) u0.le
    (f := fun y => D k y / y * η y - M k y / y * η y)
    (g := fun y => 322 * H * k ^ 3 * y ^ (-(1 / 2) : ℝ)) ?_ ((rt_int _ _).const_mul _)
  · rw [e]
    refine b.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, rt_val k0.le]; ring
  · filter_upwards [MeasureTheory.Measure.ae_ne volume (k ^ 2)] with y yk hy
    have y0 : 0 < y := hy.1
    have a := data.low k hk y ⟨y0, lt_of_le_of_ne hy.2 yk⟩
    have e2 : D k y / y * η y - M k y / y * η y = (D k y - M k y) / y * η y := by ring
    rw [e2, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos y0, rt_eq y0]
    refine (mul_le_mul (div_le_div_of_nonneg_right a y0.le) (hH y y0) (abs_nonneg _)
      (div_nonneg ((abs_nonneg _).trans a) y0.le)).trans (le_of_eq ?_)
    have := k0.ne'
    field_simp
    ring

/-! ### The region `k² ≤ y ≤ (2-k)²` -/

lemma mid_pt {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 2)) {y : ℝ}
    (hy : y ∈ Icc (k ^ 2) ((2 - k) ^ 2)) : |D k y| ≤ k ^ 2 * (k ^ 2 / 5 + y / 45) := by
  have k0 : 0 < k := hk.1
  have k1 : k ≤ 1 / 2 := hk.2.le
  have H := phys hk
  have u0 : 0 < k ^ 2 := by positivity
  have Y14 : (2 - k) ^ 2 < 4 := by nlinarith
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
  have y0 : 0 ≤ y := u0.le.trans hy.1
  have iy : ind y = y / 4 := by simp only [ind, ite_eq_left (hy.2.trans_lt Y14)]
  have id : D k y = C - e * y / 4 := by
    unfold D
    rw [H.inner y ⟨y0, hy.2⟩, iy, Tin_high k0 k1 hy.1, hC, he]
    have := k0.ne'
    field_simp
    ring
  have a := mul_le_mul_of_nonneg_right e1 y0
  have b : 0 ≤ e * y := mul_nonneg e0 y0
  have c := abs_le.1 Cb
  rw [id, abs_le]
  constructor <;> nlinarith [c.1, c.2]

lemma mid {k H : ℝ} {η : ℝ → ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 2)) (m : Measurable η)
    (hH : ∀ y, 0 < y → |η y| ≤ H) :
    |∫ y in (k ^ 2)..(2 - k) ^ 2, D k y / y * η y|
      ≤ 4 * H * k ^ 3 + k ^ 2 * ∫ y in (0 : ℝ)..4, |η y| := by
  have k0 := hk.1
  have k1 := hk.2
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 1 one_pos)
  have u0 : 0 < k ^ 2 := by positivity
  have ab : k ^ 2 ≤ (2 - k) ^ 2 := by nlinarith
  set G : ℝ → ℝ := fun y => H * k ^ 3 * y ^ (-(1 / 2) : ℝ) + k ^ 2 * |η y| with hG
  have Gi : IntervalIntegrable G volume 0 4 :=
    ((rt_int _ _).const_mul _).add ((abs_int le_rfl (by norm_num) m hH).const_mul _)
  have Gi' : IntervalIntegrable G volume (k ^ 2) ((2 - k) ^ 2) := by
    refine Gi.mono_set ?_
    rw [uIcc_of_le ab, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc u0.le (by nlinarith)
  have b := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ab
    (f := fun y => D k y / y * η y) (g := G) (ae_of_all _ fun y hy => ?_) Gi'
  · have c : (∫ y in (k ^ 2)..(2 - k) ^ 2, G y) ≤ ∫ y in (0 : ℝ)..4, G y := by
      refine intervalIntegral.integral_mono_interval u0.le ab (by nlinarith) ?_ Gi
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun y hy => ?_)
      have : 0 ≤ y ^ (-(1 / 2) : ℝ) := rpow_nonneg hy.1.le _
      show 0 ≤ G y
      simp only [hG]; positivity
    refine (b.trans c).trans (le_of_eq ?_)
    simp only [hG]
    rw [intervalIntegral.integral_add ((rt_int _ _).const_mul _)
      ((abs_int le_rfl (by norm_num) m hH).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have := rt_val (c := 2) zero_le_two
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at this
    rw [this]; ring
  · have y0 : 0 < y := u0.trans hy.1
    have a := mid_pt hk ⟨hy.1.le, hy.2⟩
    have s : k ≤ √y := le_sqrt_of_sq_le hy.1.le
    have r : |D k y| / y ≤ k ^ 3 * (√y / y) + k ^ 2 := by
      rw [div_le_iff₀ y0]
      have : (k ^ 3 * (√y / y) + k ^ 2) * y = k ^ 3 * √y + k ^ 2 * y := by field_simp
      rw [this]
      have : k ^ 3 * k ≤ k ^ 3 * √y := mul_le_mul_of_nonneg_left s (by positivity)
      have : 0 ≤ k ^ 2 * y := by positivity
      have : 0 ≤ k ^ 4 := by positivity
      nlinarith
    show ‖D k y / y * η y‖ ≤ G y
    simp only [hG]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos y0, rt_eq y0]
    have h := hH y y0
    have p : 0 ≤ k ^ 3 * (√y / y) := by positivity
    calc _ ≤ (k ^ 3 * (√y / y) + k ^ 2) * |η y| := mul_le_mul_of_nonneg_right r (abs_nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h p]

/-! ### The edge `(2-k)² ≤ y ≤ (2+k)²`, of width `8k` -/

lemma edge_pt {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 2)) {y : ℝ}
    (hy : y ∈ Icc ((2 - k) ^ 2) ((2 + k) ^ 2)) : |D k y / y| ≤ 16 := by
  have y2 : 2 ≤ y := by nlinarith [hy.1, hk.1, hk.2]
  have a := (phys hk).bd y hy
  have b : |ind y| ≤ 1 := by
    unfold ind
    split_ifs with c
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_zero]; exact zero_le_one
  have c : |D k y| ≤ 32 := (abs_add_le _ _).trans (by linarith)
  rw [abs_div, abs_of_pos (by linarith : 0 < y), div_le_iff₀ (by linarith)]
  linarith

lemma edge {k c : ℝ} {η : ℝ → ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 2))
    (h : ∀ y ∈ Icc ((2 - k) ^ 2) ((2 + k) ^ 2), |η y| ≤ c) :
    |∫ y in ((2 - k) ^ 2)..(2 + k) ^ 2, D k y / y * η y| ≤ 128 * c * k := by
  have ab : (2 - k) ^ 2 ≤ (2 + k) ^ 2 := by nlinarith [hk.1]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (2 - k) ^ 2)
    (b := (2 + k) ^ 2) (C := 16 * c) (f := fun y => D k y / y * η y) (fun y hy => ?_)
  · rw [Real.norm_eq_abs, show (2 + k) ^ 2 - (2 - k) ^ 2 = 8 * k by ring,
      abs_of_pos (by linarith [hk.1] : (0 : ℝ) < 8 * k)] at b
    exact b.trans (le_of_eq (by ring))
  · rw [uIoc_of_le ab] at hy
    have hy' := Ioc_subset_Icc_self hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (edge_pt hk hy') (h y hy') (abs_nonneg _) (by norm_num)

lemma three {k H : ℝ} {η : ℝ → ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 2)) (m : Measurable η)
    (hH : ∀ y, 0 < y → |η y| ≤ H) :
    (∫ y in (0 : ℝ)..(2 + k) ^ 2, D k y / y * η y)
      = (∫ y in (0 : ℝ)..k ^ 2, D k y / y * η y)
        + (∫ y in (k ^ 2)..(2 - k) ^ 2, D k y / y * η y)
        + ∫ y in ((2 - k) ^ 2)..(2 + k) ^ 2, D k y / y * η y := by
  have k0 := hk.1
  have k1 := hk.2
  have h1 : k ^ 2 ≤ (2 - k) ^ 2 := by nlinarith
  have h2 : (2 - k) ^ 2 ≤ (2 + k) ^ 2 := by nlinarith
  have i1 := prod_int le_rfl (sq_nonneg k) (sub_int hk le_rfl (sq_nonneg k) (h1.trans h2)) m hH
  have i2 := prod_int (sq_nonneg k) h1 (sub_int hk (sq_nonneg k) h1 h2) m hH
  have i3 := prod_int (sq_nonneg _) h2 (sub_int hk (sq_nonneg _) h2 le_rfl) m hH
  rw [integral_add_adjacent_intervals i1 i2, integral_add_adjacent_intervals (i1.trans i2) i3]

/-! ### The estimates used in file 2 -/

/-- The bare interaction. -/
theorem total {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 2)) :
    |(∫ y in (0 : ℝ)..(2 + k) ^ 2, D k y / y) - k ^ 2 / 36| ≤ 644 * k ^ 3 := by
  have k0 := hk.1
  refine (data.zero k hk).trans ?_
  have l := log_le_sub_one_of_pos (one_div_pos.2 k0)
  have e : log (1 / k ^ 2) = 2 * log (1 / k) := by
    rw [← one_div_pow, log_pow]; norm_num
  have q : k ^ 4 * (1 + log (1 / k ^ 2)) ≤ k ^ 4 * (2 / k) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [e, show 2 / k = 2 * (1 / k) by ring]; linarith
  have r : k ^ 4 * (2 / k) = 2 * k ^ 3 := by field_simp
  rw [r] at q
  linarith

lemma weight {k H : ℝ} {η : ℝ → ℝ} (k0 : 0 < k) (hH : ∀ y, 0 < y → |η y| ≤ H) :
    |∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * η ((k * t) ^ 2)| ≤ H := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 1 one_pos)
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := H)
    (f := fun t => (1 - t) ^ 3 * η ((k * t) ^ 2)) (fun t ht => ?_)
  · simpa using b
  · rw [uIoc_of_le zero_le_one] at ht
    have h0 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith [ht.2]) 3
    have h1 : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
    have p : 0 < (k * t) ^ 2 := pow_pos (mul_pos k0 ht.1) 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hH _ p)

/-- First order in `k`, any bounded weight. -/
theorem crude {k H : ℝ} {η : ℝ → ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 2)) (m : Measurable η)
    (hH : ∀ y, 0 < y → |η y| ≤ H) :
    |∫ y in (0 : ℝ)..(2 + k) ^ 2, D k y / y * η y| ≤ 1000 * H * k := by
  have k0 := hk.1
  have k1 := hk.2
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 1 one_pos)
  have a := low hk m hH
  have b := mid hk m hH
  have c := edge hk (η := η) (c := H) fun y hy => hH y (by nlinarith [hy.1])
  have w := weight k0 hH
  have i : (∫ y in (0 : ℝ)..4, |η y|) ≤ 4 * H := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 4) (C := H)
      (f := fun y => |η y|) (fun y hy => by
        rw [uIoc_of_le (by norm_num)] at hy
        rw [Real.norm_eq_abs, abs_abs]; exact hH y hy.1)
    rw [Real.norm_eq_abs] at this
    refine (le_abs_self _).trans (this.trans (le_of_eq ?_)); norm_num; ring
  rw [three hk m hH]
  have a' := abs_le.1 a
  have b' := abs_le.1 b
  have c' := abs_le.1 c
  have w' := abs_le.1 w
  have Hk : 0 ≤ H * k := mul_nonneg H0 k0.le
  have p2 : H * k ^ 2 ≤ H * k * (1 / 2) := by nlinarith
  have p3 : H * k ^ 3 ≤ H * k * (1 / 4) := by nlinarith [mul_nonneg H0 (sq_nonneg k)]
  have p4 : H * k ^ 4 ≤ H * k * (1 / 8) := by
    have : 0 ≤ H * k ^ 3 := by positivity
    nlinarith
  have q := mul_le_mul_of_nonneg_left i (sq_nonneg k)
  have w1 := mul_le_mul_of_nonneg_left w'.1 (show 0 ≤ k ^ 2 / 6 by positivity)
  have w2 := mul_le_mul_of_nonneg_left w'.2 (show 0 ≤ k ^ 2 / 6 by positivity)
  rw [abs_le]
  constructor <;> nlinarith

/-- Second order in `k`: `η` bounded, small at `y = 4`, and nearly constant across the edge. -/
theorem fine {k H ε : ℝ} {η : ℝ → ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 2)) (m : Measurable η)
    (hH : ∀ y, 0 < y → |η y| ≤ H) (e4 : |η 4| ≤ ε)
    (osc : ∀ y ∈ Icc ((2 - k) ^ 2) ((2 + k) ^ 2), |η y - η 4| ≤ ε * k) :
    |(∫ y in (0 : ℝ)..(2 + k) ^ 2, D k y / y * η y)
        + k ^ 2 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * η ((k * t) ^ 2)|
      ≤ k ^ 2 * (700 * H * k + (∫ y in (0 : ℝ)..4, |η y|) + 1000 * ε) := by
  have k0 := hk.1
  have k1 := hk.2
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 1 one_pos)
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans e4
  have h2 : (2 - k) ^ 2 ≤ (2 + k) ^ 2 := by nlinarith
  have a := low hk m hH
  have b := mid hk m hH
  -- the edge with weight one
  have one : ∀ y : ℝ, 0 < y → |(fun _ : ℝ => (1 : ℝ)) y| ≤ 1 := fun _ _ => by simp
  have E1 : |∫ y in ((2 - k) ^ 2)..(2 + k) ^ 2, D k y / y| ≤ 500 * k ^ 2 := by
    have t := three hk measurable_const one
    have a1 := low hk measurable_const one
    have b1 := mid hk measurable_const one
    have w1 := weight k0 one
    have s := total hk
    simp only [mul_one, abs_one] at t a1 b1 w1
    rw [intervalIntegral.integral_const, smul_eq_mul] at b1
    have a' := abs_le.1 a1
    have b' := abs_le.1 b1
    have w' := abs_le.1 w1
    have s' := abs_le.1 s
    have k2 : 0 ≤ k ^ 2 := sq_nonneg k
    have p3 : k ^ 3 ≤ k ^ 2 * (1 / 2) := by nlinarith
    have p4 : k ^ 4 ≤ k ^ 2 * (1 / 4) := by nlinarith
    have q1 := mul_le_mul_of_nonneg_left w'.1 (show 0 ≤ k ^ 2 / 6 by positivity)
    have q2 := mul_le_mul_of_nonneg_left w'.2 (show 0 ≤ k ^ 2 / 6 by positivity)
    rw [abs_le]
    constructor <;> nlinarith
  have i := sub_int hk (sq_nonneg (2 - k)) h2 le_rfl
  have j := prod_int (sq_nonneg _) h2 i m hH
  have sp : (∫ y in ((2 - k) ^ 2)..(2 + k) ^ 2, D k y / y * η y)
      = η 4 * (∫ y in ((2 - k) ^ 2)..(2 + k) ^ 2, D k y / y)
        + ∫ y in ((2 - k) ^ 2)..(2 + k) ^ 2, D k y / y * (η y - η 4) := by
    have e : (fun y => D k y / y * (η y - η 4))
        = fun y => D k y / y * η y - η 4 * (D k y / y) := by funext y; ring
    rw [e, intervalIntegral.integral_sub j (i.const_mul _), intervalIntegral.integral_const_mul]
    ring
  have E2 := edge hk (η := fun y => η y - η 4) osc
  have E3 : |η 4 * ∫ y in ((2 - k) ^ 2)..(2 + k) ^ 2, D k y / y| ≤ ε * (500 * k ^ 2) := by
    rw [abs_mul]; exact mul_le_mul e4 E1 (abs_nonneg _) ε0
  rw [three hk m hH, sp]
  have a' := abs_le.1 a
  have b' := abs_le.1 b
  have c' := abs_le.1 E2
  have d' := abs_le.1 E3
  have p4 : H * k ^ 4 ≤ H * k ^ 3 * (1 / 2) := by
    have : 0 ≤ H * k ^ 3 := by positivity
    nlinarith
  have p3 : 0 ≤ H * k ^ 3 := by positivity
  have p5 : 0 ≤ ε * k ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Witnesses -/

lemma quarter : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by constructor <;> norm_num

theorem total_nonvacuous : ∃ k : ℝ, k ∈ Ioo (0 : ℝ) (1 / 2) := ⟨_, quarter⟩

theorem crude_nonvacuous : ∃ (k H : ℝ) (η : ℝ → ℝ), k ∈ Ioo (0 : ℝ) (1 / 2) ∧ Measurable η ∧
    ∀ y, 0 < y → |η y| ≤ H := ⟨_, 1, fun _ => 1, quarter, measurable_const, fun _ _ => by simp⟩

theorem fine_nonvacuous : ∃ (k H ε : ℝ) (η : ℝ → ℝ), k ∈ Ioo (0 : ℝ) (1 / 2) ∧ Measurable η ∧
    (∀ y, 0 < y → |η y| ≤ H) ∧ |η 4| ≤ ε ∧
    ∀ y ∈ Icc ((2 - k) ^ 2) ((2 + k) ^ 2), |η y - η 4| ≤ ε * k :=
  ⟨_, 1, 1, fun _ => 1, quarter, measurable_const, fun _ _ => by simp, by simp,
    fun _ _ => by norm_num⟩

theorem total_instance :
    |(∫ y in (0 : ℝ)..(2 + 1 / 4) ^ 2, D (1 / 4) y / y) - (1 / 4) ^ 2 / 36| ≤ 644 * (1 / 4) ^ 3 :=
  total quarter

theorem crude_instance :
    |∫ y in (0 : ℝ)..(2 + 1 / 4) ^ 2, D (1 / 4) y / y * 1| ≤ 1000 * 1 * (1 / 4) :=
  crude quarter (η := fun _ => 1) measurable_const fun _ _ => by simp

theorem fine_instance :
    |(∫ y in (0 : ℝ)..(2 + 1 / 4) ^ 2, D (1 / 4) y / y * 1)
        + (1 / 4) ^ 2 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * 1|
      ≤ (1 / 4) ^ 2 * (700 * 1 * (1 / 4) + (∫ _ in (0 : ℝ)..4, |(1 : ℝ)|) + 1000 * 1) :=
  fine quarter (η := fun _ => 1) measurable_const (fun _ _ => by simp) (by simp)
    fun _ _ => by norm_num

end R14.E14C.Est

#print axioms R14.E14C.Est.total
#print axioms R14.E14C.Est.crude
#print axioms R14.E14C.Est.fine