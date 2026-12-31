import LongTable.P_myb5v7uu_m61s2n
import LongTable.P_mybk61ol_cbirjj
import LongTable.P_mybkhvmm_52lr9t

/-!
Exchange gradient, support file for the inner limit `k -> 0+` at fixed screening: the algebra of limits
`g k = g0 + k^2 (c + o(1))` (`Has2`), and the estimates that give the response at fixed `w = m^2` up to
`O(k^3)` from the density `T`: split of `1/(y+w)` into `1`, `1/y` and a term with a double zero at
`y0 = 4 + k^2`, the outer strip, the form of `T` for `y <= (2-k)^2`, and the elementary integral.
Nothing here is a statement about a limit of the response; the next file uses these lemmas.
-/

set_option maxHeartbeats 800000

noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate Matrix

namespace R15.X15D.Resp

open R4.E4L.Setup R4.E4L.Density
open R3.E3L (SmallK.f SmallK.I)
def Has2 (g : ℝ → ℝ) (g0 : ℝ) : Prop := ∃ c, Tendsto (fun k => (g k - g0) / k ^ 2) (𝓝[>] 0) (𝓝 c)
lemma sq0 : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun k : ℝ => k ^ 2) (𝓝 0) (𝓝 ((0:ℝ) ^ 2)) := (continuous_pow 2).tendsto 0
  rw [zero_pow two_ne_zero] at h
  exact h.mono_left nhdsWithin_le_nhds
lemma Has2.lim {g : ℝ → ℝ} {g0 : ℝ} (h : Has2 g g0) : Tendsto g (𝓝[>] 0) (𝓝 g0) := by
  obtain ⟨c, h⟩ := h
  have t := (h.mul sq0).add_const g0
  rw [mul_zero, zero_add] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (k0 : 0 < k)
  field_simp; ring
lemma Has2.const (c : ℝ) : Has2 (fun _ => c) c := ⟨0, by simp⟩
lemma Has2.add {f g : ℝ → ℝ} {a b : ℝ} (hf : Has2 f a) (hg : Has2 g b) :
    Has2 (fun k => f k + g k) (a + b) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨c + d, (hc.add hd).congr fun k => by ring⟩
lemma Has2.mul {f g : ℝ → ℝ} {a b : ℝ} (hf : Has2 f a) (hg : Has2 g b) :
    Has2 (fun k => f k * g k) (a * b) := by
  have l := hg.lim
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨c * b + a * d, ((hc.mul l).add (hd.const_mul a)).congr fun k => by ring⟩
lemma Has2.neg {f : ℝ → ℝ} {a : ℝ} (hf : Has2 f a) : Has2 (fun k => -f k) (-a) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨-c, hc.neg.congr fun k => by ring⟩
lemma Has2.inv {f : ℝ → ℝ} {a : ℝ} (hf : Has2 f a) (a0 : a ≠ 0) : Has2 (fun k => (f k)⁻¹) a⁻¹ := by
  have l := hf.lim
  obtain ⟨c, hc⟩ := hf
  refine ⟨-c * (a⁻¹ * a⁻¹), (hc.neg.mul ((l.inv₀ a0).mul_const a⁻¹)).congr' ?_⟩
  filter_upwards [l.eventually_ne a0, self_mem_nhdsWithin] with k h (k0 : 0 < k)
  field_simp; ring
lemma Has2.of_sq {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F 0) : Has2 (fun k => F (k ^ 2)) (F 0) := by
  have s : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨sq0, by
      filter_upwards [self_mem_nhdsWithin] with k (k0 : 0 < k)
      exact (pow_pos k0 2).ne'⟩
  refine ⟨deriv F 0, ((hasDerivAt_iff_tendsto_slope_zero.1 hF.hasDerivAt).comp s).congr fun k => ?_⟩
  simp only [Function.comp, zero_add, smul_eq_mul]
  ring
def lam (k : ℝ) : ℝ := ell k / (4 * k)
lemma f_two : Has2 (fun k => SmallK.f (k / 2)) 1 := ⟨_, R3.E3L.SmallK.f_lim⟩
lemma I_two : Has2 SmallK.I (-1) :=
  ⟨1 / 36, R3.E3L.SmallK.coeff.congr fun k => by rw [sub_neg_eq_add]⟩
lemma f_eq {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) : SmallK.f (k / 2) = R12.E12C.Grad.fL k :=
  (R12.E12C.Grad.fL_eq k0 k1).symm
lemma lam_two : Has2 lam (1 / 4) := by
  have d : Tendsto (fun k : ℝ => 2 - k ^ 2 / 2) (𝓝[>] 0) (𝓝 2) := by
    have := (sq0.div_const 2).const_sub 2
    simpa using this
  refine ⟨_, ((R3.E3L.SmallK.f_lim.add_const (1 / 8)).div d two_ne_zero).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1 / 2)] with k hk
  obtain ⟨k0, k1⟩ := hk
  have h1 : 2 - k ^ 2 / 2 ≠ 0 := by nlinarith
  have h2 : 4 - k ^ 2 ≠ 0 := by nlinarith
  have e : lam k = (SmallK.f (k / 2) - 1 / 2) / (2 - k ^ 2 / 2) := by
    rw [f_eq k0 k1.le, eq_div_iff h1]
    unfold lam ell R12.E12C.Grad.fL
    field_simp; ring
  have q : (SmallK.f (k / 2) - 1 / 2) / (2 - k ^ 2 / 2) - 1 / 4
      = (SmallK.f (k / 2) - 1 + k ^ 2 / 8) / (2 - k ^ 2 / 2) := by
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]; ring
  have h3 : k ^ 2 ≠ 0 := (pow_pos k0 2).ne'
  have r : (SmallK.f (k / 2) - 1) / k ^ 2 + 1 / 8
      = (SmallK.f (k / 2) - 1 + k ^ 2 / 8) / k ^ 2 := by
    rw [eq_div_iff h3, add_mul, div_mul_cancel₀ _ h3]; ring
  simp only [Pi.div_apply]
  rw [e, q, r, div_right_comm]
def y0 (k : ℝ) : ℝ := 4 + k ^ 2
def al (w k : ℝ) : ℝ := w / (y0 k + w) ^ 2
def be (w k : ℝ) : ℝ := y0 k ^ 2 / (y0 k + w) ^ 2
def Af (w Y : ℝ) : ℝ := Y - w * (log (Y + w) - log w) - w / (Y + w) ^ 2 * Y ^ 2 / 2 - Y ^ 2 / (Y + w) ^ 2 * Y
def M (w k : ℝ) : ℝ :=
  al w k * -(2 * SmallK.f (k / 2) ^ 2) + be w k * SmallK.I k - lam k * Af w (y0 k)
lemma yW_int {w k Y : ℝ} (w0 : 0 < w) (Y0 : 0 ≤ Y) :
    ∫ y in (0:ℝ)..Y, (y / (y + w) - al w k * y - be w k)
      = Y - w * (log (Y + w) - log w) - al w k * Y ^ 2 / 2 - be w k * Y := by
  have d : ∀ y ∈ uIcc 0 Y, HasDerivAt (fun y => y - w * log (y + w) - al w k * y ^ 2 / 2 - be w k * y)
      (y / (y + w) - al w k * y - be w k) y := by
    intro y hy
    rw [uIcc_of_le Y0] at hy
    have p : y + w ≠ 0 := by linarith [hy.1]
    have a := (((hasDerivAt_id y).add_const w).log p).const_mul w
    have b := ((hasDerivAt_pow 2 y).const_mul (al w k)).div_const 2
    have c := (hasDerivAt_id y).const_mul (be w k)
    refine ((((hasDerivAt_id y).sub a).sub b).sub c).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat]
    field_simp
    ring
  have c : ContinuousOn (fun y => y / (y + w) - al w k * y - be w k) (uIcc 0 Y) := by
    refine ((continuousOn_id.div (by fun_prop) fun y hy => ?_).sub (by fun_prop)).sub (by fun_prop)
    rw [uIcc_of_le Y0] at hy
    show y + w ≠ 0
    linarith [hy.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  simp only [zero_add]
  ring
lemma of_bound {a b C : ℝ} {g : ℝ → ℝ} (ab : a ≤ b) (h : ∀ y ∈ Ioc a b, |g y| ≤ C) :
    |∫ y in a..b, g y| ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C) (f := g)
    (fun y hy => by rw [uIoc_of_le ab] at hy; rw [Real.norm_eq_abs]; exact h y hy)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ab)] at this
lemma low_first {k μ : ℝ} {d : ℝ → ℝ} (k0 : 0 < k)
    (di : IntervalIntegrable (fun y => d y / y) volume 0 (k ^ 2))
    (h : ∀ y ∈ Ioo 0 (k ^ 2), |d y / y - -(k / 12) * (1 - √y / k) ^ 3 / √y| ≤ k ^ 3 / 6 / √y + μ) :
    |(∫ y in (0:ℝ)..k ^ 2, d y / y) + k ^ 2 / 24| ≤ k ^ 4 / 3 + μ * k ^ 2 := by
  have k2 : 0 ≤ k ^ 2 := sq_nonneg k
  have rt : ∀ y : ℝ, 0 < y → y ^ (-(1 / 2) : ℝ) = 1 / √y := by
    intro y y0
    rw [rpow_neg y0.le, ← sqrt_eq_rpow, one_div]
  have ri : IntervalIntegrable (fun y : ℝ => y ^ (-(1 / 2) : ℝ)) volume 0 (k ^ 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have rv : (∫ y in (0:ℝ)..k ^ 2, y ^ (-(1 / 2) : ℝ)) = 2 * k := by
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
    rw [← sqrt_eq_rpow, sqrt_sq k0.le]
    ring
  set g' : ℝ → ℝ := fun y => -(k / 12) * (1 - √y / k) ^ 3 / √y with hg'
  have gi : IntervalIntegrable g' volume 0 (k ^ 2) := by
    refine (ri.const_mul (k / 12)).mono_fun' (Measurable.aestronglyMeasurable (by rw [hg']; fun_prop)) ?_
    rw [uIoc_of_le k2]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun y hy => ?_)
    have sy : 0 < √y := sqrt_pos.2 hy.1
    have s1 : √y / k ≤ 1 := (div_le_one k0).2 ((sqrt_le_left k0.le).2 hy.2)
    have s0 : 0 ≤ √y / k := by positivity
    have c1 : (1 - √y / k) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have c0 : 0 ≤ (1 - √y / k) ^ 3 := pow_nonneg (by linarith) 3
    simp only [hg', Real.norm_eq_abs]
    rw [rt y hy.1, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < k / 12),
      abs_of_nonneg c0, abs_of_pos sy, mul_one_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) c1) sy.le
  have gv : (∫ y in (0:ℝ)..k ^ 2, g' y) = -(k ^ 2 / 24) := by
    have D : ∀ y ∈ Ioo 0 (k ^ 2), HasDerivAt (fun y => k ^ 2 / 24 * (1 - √y / k) ^ 4) (g' y) y := by
      intro y hy
      have sy : √y ≠ 0 := (sqrt_pos.2 hy.1).ne'
      have a := ((((hasDerivAt_sqrt hy.1.ne').div_const k).const_sub 1).pow 4).const_mul (k ^ 2 / 24)
      refine a.congr_deriv ?_
      have kne : k ≠ 0 := k0.ne'
      simp only [hg', Nat.cast_ofNat, Nat.add_one_sub_one]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le k2 (Continuous.continuousOn (by fun_prop)) D gi,
      sqrt_sq k0.le, sqrt_zero, div_self k0.ne']
    ring
  have e : (∫ y in (0:ℝ)..k ^ 2, d y / y) + k ^ 2 / 24 = ∫ y in (0:ℝ)..k ^ 2, (d y / y - g' y) := by
    rw [intervalIntegral.integral_sub di gi, gv]; ring
  have bi : IntervalIntegrable (fun y => k ^ 3 / 6 * y ^ (-(1 / 2) : ℝ) + μ) volume 0 (k ^ 2) :=
    (ri.const_mul _).add intervalIntegrable_const
  have bv : (∫ y in (0:ℝ)..k ^ 2, (k ^ 3 / 6 * y ^ (-(1 / 2) : ℝ) + μ)) = k ^ 4 / 3 + μ * k ^ 2 := by
    rw [intervalIntegral.integral_add (ri.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, rv, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e, ← bv, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le k2 ?_ bi
  have ne : ∀ᵐ y : ℝ, y ≠ k ^ 2 := by rw [ae_iff]; simp
  filter_upwards [ne] with y hy hm
  have y0 : 0 < y := hm.1
  rw [Real.norm_eq_abs, rt y y0, mul_one_div]
  exact h y ⟨y0, lt_of_le_of_ne hm.2 hy⟩
lemma outer_bound {w k : ℝ} (w0 : 0 < w) (k0 : 0 < k) (k1 : k < 1 / 2) (T : ℝ → ℝ)
    (Tbd : ∀ y ∈ Icc ((2 - k) ^ 2) ((2 + k) ^ 2), |T y| ≤ 31) :
    ∀ y ∈ Ioc ((2 - k) ^ 2) ((2 + k) ^ 2),
      |al w k * T y + be w k * (T y / y) - T y / (y + w)| ≤ 31 * k ^ 2 := by
  set a := (2 - k) ^ 2 with ha
  set b := (2 + k) ^ 2 with hb
  set Rm : ℝ → ℝ := fun y => al w k * T y + be w k * (T y / y) - T y / (y + w) with hRm
  have k2 : (0:ℝ) < k ^ 2 := by positivity
  have a2 : (2:ℝ) ≤ a := by rw [ha]; nlinarith
  have y4 : 4 ≤ y0 k := by unfold y0; linarith
  have Rm_bd : ∀ y ∈ Ioc a b, |Rm y| ≤ 31 * k ^ 2 := by
    intro y hy
    have y2 : 2 ≤ y := a2.trans hy.1.le
    have yp : 0 < y := by linarith
    have yw : 0 < y + w := by linarith
    have Yw : 0 < y0 k + w := by linarith
    have e : Rm y = T y * (w * (y - y0 k) ^ 2 / ((y + w) * y * (y0 k + w) ^ 2)) := by
      simp only [hRm, al, be]
      field_simp
      ring
    have dy : |y - y0 k| ≤ 4 * k := by
      have l : y0 k - 4 * k = a := by rw [ha, y0]; ring
      have u : y0 k + 4 * k = b := by rw [hb, y0]; ring
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have q : (y - y0 k) ^ 2 ≤ 16 * k ^ 2 := by
      have := sq_le_sq' (abs_le.1 dy).1 (abs_le.1 dy).2
      linarith
    have fr : w * (y - y0 k) ^ 2 / ((y + w) * y * (y0 k + w) ^ 2) ≤ k ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : w * (y - y0 k) ^ 2 ≤ (y + w) * (16 * k ^ 2) :=
        mul_le_mul (by linarith) q (sq_nonneg _) yw.le
      have h2 : (16:ℝ) ≤ y * (y0 k + w) ^ 2 := by
        have : (16:ℝ) ≤ (y0 k + w) ^ 2 := by nlinarith
        nlinarith
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg yw.le k2.le)
      linear_combination h1 + this
    have Tb : |T y| ≤ 31 := Tbd y ⟨hy.1.le, hy.2⟩
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w * (y - y0 k) ^ 2 / ((y + w) * y * (y0 k + w) ^ 2))]
    exact mul_le_mul Tb fr (by positivity) (by norm_num)
  exact Rm_bd
lemma d_bounds {k : ℝ} (k0 : 0 < k) (k1 : k < 1 / 2) (T : ℝ → ℝ)
    (Tin_eq : ∀ y ∈ Icc 0 ((2 - k) ^ 2), T y = Tin k y) (mu : |lam k - 1 / 4| ≤ k ^ 2) :
    let d := fun y => T y + lam k * y
    let c := (∫ q in (0:ℝ)..k, 2 * P k q) + lam k * k ^ 2
    (∀ y ∈ Icc (k ^ 2) ((2 - k) ^ 2), d y = c) ∧ |c| ≤ 2 * k ^ 4 ∧
    (∀ y ∈ Ioo 0 (k ^ 2), |d y - (-(k / 12) * √y * (1 - √y / k) ^ 3)| ≤ k ^ 3 * √y / 6 + k ^ 2 * y) ∧
    (∀ y ∈ Ioo 0 (k ^ 2), |d y| ≤ k ^ 2) := by
  intro d c0
  set a := (2 - k) ^ 2 with ha
  have k2 : (0:ℝ) < k ^ 2 := by positivity
  have k2a : k ^ 2 ≤ a := by rw [ha]; nlinarith
  have hd : d = fun y => T y + lam k * y := rfl
  set X := ∫ q in (0:ℝ)..k, 2 * P k q with hX
  have high : ∀ y ∈ Icc (k ^ 2) a, d y = X + lam k * k ^ 2 := by
    intro y hy
    have hT' : T y = Tin k y := Tin_eq y ⟨k2.le.trans hy.1, hy.2⟩
    rw [Tin_high k0 k1.le hy.1] at hT'
    simp only [hd, hT', lam, hX]
    ring
  have Xb : |X + k ^ 2 / 4| ≤ k ^ 4 / 6 := by
    have h := T_low (k := k) (Q := k) k0 k1.le k0.le le_rfl
    have l : lead k k = 0 := by unfold lead; rw [div_self k0.ne']; ring
    rw [l, sub_zero] at h
    refine h.trans_eq ?_
    ring
  set c := X + lam k * k ^ 2 with hc
  have cb : |c| ≤ 2 * k ^ 4 := by
    have e : c = (X + k ^ 2 / 4) + (lam k - 1 / 4) * k ^ 2 := by rw [hc]; ring
    have h : |(lam k - 1 / 4) * k ^ 2| ≤ k ^ 4 := by
      rw [abs_mul, abs_of_nonneg k2.le]
      exact (mul_le_mul_of_nonneg_right mu k2.le).trans_eq (by ring)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : 0 ≤ k ^ 4 := by positivity
    linarith
  have low : ∀ y ∈ Ioo 0 (k ^ 2),
      |d y - (-(k / 12) * √y * (1 - √y / k) ^ 3)| ≤ k ^ 3 * √y / 6 + k ^ 2 * y := by
    intro y hy
    have sk : √y ≤ k := (sqrt_le_left k0.le).2 hy.2.le
    have hT' : T y = Tin k y := Tin_eq y ⟨hy.1.le, hy.2.le.trans k2a⟩
    rw [Tin_low sk] at hT'
    have h := T_low (k := k) (Q := √y) k0 k1.le (sqrt_nonneg y) sk
    rw [sq_sqrt hy.1.le] at h
    have l : lead k (√y) = -(k / 12) * √y * (1 - √y / k) ^ 3 := by
      unfold lead; field_simp
    rw [l] at h
    set J := ∫ q in (0:ℝ)..√y, 2 * P k q with hJ
    have e : d y - (-(k / 12) * √y * (1 - √y / k) ^ 3)
        = (J + y / 4 - -(k / 12) * √y * (1 - √y / k) ^ 3) + (lam k - 1 / 4) * y := by
      simp only [hd, hT']; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add h ?_)
    rw [abs_mul, abs_of_pos hy.1]
    exact mul_le_mul_of_nonneg_right mu hy.1.le
  have dbd : ∀ y ∈ Ioo 0 (k ^ 2), |d y| ≤ k ^ 2 := by
    intro y hy
    have sk : √y ≤ k := (sqrt_le_left k0.le).2 hy.2.le
    have s0 := sqrt_nonneg y
    have s1 : √y / k ≤ 1 := (div_le_one k0).2 sk
    have s2 : 0 ≤ √y / k := by positivity
    have c1 : (1 - √y / k) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have c0 : 0 ≤ (1 - √y / k) ^ 3 := pow_nonneg (by linarith) 3
    have m1 : |-(k / 12) * √y * (1 - √y / k) ^ 3| ≤ k ^ 2 / 12 := by
      have h1 : k / 12 * √y ≤ k / 12 * k := mul_le_mul_of_nonneg_left sk (by positivity)
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < k / 12), abs_of_nonneg s0,
        abs_of_nonneg c0]
      exact (mul_le_of_le_one_right (by positivity) c1).trans (h1.trans_eq (by ring))
    have m2 : k ^ 3 * √y / 6 ≤ k ^ 4 / 6 := by
      have := mul_le_mul_of_nonneg_left sk (by positivity : (0:ℝ) ≤ k ^ 3)
      have e : k ^ 3 * k = k ^ 4 := by ring
      linarith
    have m3 : k ^ 2 * y ≤ k ^ 4 := (mul_le_mul_of_nonneg_left hy.2.le k2.le).trans_eq (by ring)
    have m4 : k ^ 4 ≤ k ^ 2 / 4 := by
      have : k ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have := abs_le.1 ((low y hy).trans (add_le_add m2 m3))
    have m1' := abs_le.1 m1
    rw [abs_le]; constructor <;> linarith [this.1, this.2, m1'.1, m1'.2, k2]
  exact ⟨high, cb, low, dbd⟩
lemma yW_ii {w k Y : ℝ} (w0 : 0 < w) (Y0 : 0 ≤ Y) :
    IntervalIntegrable (fun y => y / (y + w) - al w k * y - be w k) volume 0 Y := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ((continuousOn_id.div (by fun_prop) fun y hy => ?_).sub (by fun_prop)).sub (by fun_prop)
  rw [uIcc_of_le Y0] at hy
  show y + w ≠ 0
  linarith [hy.1]
lemma elem_bound {w k : ℝ} (w0 : 0 < w) (k0 : 0 < k) (k1 : k < 1 / 2) :
    |(∫ y in (0:ℝ)..(2 - k) ^ 2, (y / (y + w) - al w k * y - be w k)) - Af w (y0 k)| ≤ 4 * k ^ 3 := by
  set a := (2 - k) ^ 2 with ha
  have k2 : (0:ℝ) < k ^ 2 := by positivity
  have a2 : (2:ℝ) ≤ a := by rw [ha]; nlinarith
  have a0 : 0 ≤ a := by linarith
  have ay : a ≤ y0 k := by rw [ha, y0]; nlinarith
  have y4 : 4 ≤ y0 k := by unfold y0; linarith
  have ydiff : y0 k - a = 4 * k := by rw [ha, y0]; ring
  have yW : ∀ Y, 0 ≤ Y → IntervalIntegrable (fun y => y / (y + w) - al w k * y - be w k) volume 0 Y :=
    fun _ Y0 => yW_ii w0 Y0
  have J4 : |(∫ y in (0:ℝ)..a, (y / (y + w) - al w k * y - be w k)) - Af w (y0 k)| ≤ 4 * k ^ 3 := by
    have v : (∫ y in (0:ℝ)..y0 k, (y / (y + w) - al w k * y - be w k)) = Af w (y0 k) := by
      rw [yW_int w0 (by linarith)]; rfl
    have i2 : IntervalIntegrable (fun y => y / (y + w) - al w k * y - be w k) volume a (y0 k) :=
      (yW a a0).symm.trans (yW (y0 k) (by linarith))
    rw [← v, abs_sub_comm, intervalIntegral.integral_interval_sub_left (yW _ (by linarith)) (yW a a0)]
    refine (of_bound (C := k ^ 2) ay fun y hy => ?_).trans_eq (by rw [ydiff]; ring)
    have y2 : 2 ≤ y := a2.trans hy.1.le
    have yp : 0 < y := by linarith
    have yw : 0 < y + w := by linarith
    have Yw : 0 < y0 k + w := by linarith
    have e : y / (y + w) - al w k * y - be w k
        = -(w * (y - y0 k) ^ 2 / ((y + w) * (y0 k + w) ^ 2)) := by
      unfold al be
      field_simp
      ring
    have q : (y - y0 k) ^ 2 ≤ 16 * k ^ 2 := by
      have := sq_le_sq' (show -(4 * k) ≤ y - y0 k by linarith [hy.1]) (show y - y0 k ≤ 4 * k by linarith [hy.2])
      linarith
    rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : w * (y - y0 k) ^ 2 ≤ (y + w) * (16 * k ^ 2) :=
      mul_le_mul (by linarith) q (sq_nonneg _) yw.le
    have h2 : (16:ℝ) ≤ (y0 k + w) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg yw.le k2.le)
    linear_combination h1 + this
  exact J4
lemma split_eq {w k a b : ℝ} (w0 : 0 < w) (a0 : 0 ≤ a) (ab : a ≤ b) (T : ℝ → ℝ)
    (iT : IntervalIntegrable T volume 0 b) (ib : IntervalIntegrable (fun y => T y / y) volume 0 b)
    (iTw : IntervalIntegrable (fun y => T y / (y + w)) volume 0 b) :
    let d := fun y => T y + lam k * y
    (∫ y in (0:ℝ)..b, T y / (y + w))
      = al w k * (∫ y in (0:ℝ)..b, T y) + be w k * (∫ y in (0:ℝ)..b, T y / y)
        + ((∫ y in (0:ℝ)..a, d y / (y + w)) - al w k * (∫ y in (0:ℝ)..a, d y)
          - be w k * (∫ y in (0:ℝ)..a, d y / y)
          - lam k * ∫ y in (0:ℝ)..a, (y / (y + w) - al w k * y - be w k))
        - ∫ y in a..b, (al w k * T y + be w k * (T y / y) - T y / (y + w)) := by
  intro d
  have hd : d = fun y => T y + lam k * y := rfl
  have b0 : 0 ≤ b := a0.trans ab
  set Rm : ℝ → ℝ := fun y => al w k * T y + be w k * (T y / y) - T y / (y + w) with hRm
  have sub1 : uIcc 0 a ⊆ uIcc 0 b := uIcc_subset_uIcc_left (by
    rw [uIcc_of_le b0]; exact ⟨a0, ab⟩)
  have sub2 : uIcc a b ⊆ uIcc 0 b := uIcc_subset_uIcc_right (by
    rw [uIcc_of_le b0]; exact ⟨a0, ab⟩)
  have id0 : IntervalIntegrable d volume 0 a :=
    (iT.mono_set sub1).add (Continuous.intervalIntegrable (by fun_prop) _ _)
  have idy : IntervalIntegrable (fun y => d y / y) volume 0 a := by
    refine ((ib.mono_set sub1).add (intervalIntegrable_const (c := lam k))).congr fun y hy => ?_
    rw [uIoc_of_le a0] at hy
    have : y ≠ 0 := hy.1.ne'
    simp only [hd]
    field_simp
  have yW : ∀ Y, 0 ≤ Y → IntervalIntegrable (fun y => y / (y + w) - al w k * y - be w k) volume 0 Y :=
    fun _ Y0 => yW_ii w0 Y0
  have split : (∫ y in (0:ℝ)..b, T y / (y + w))
      = al w k * (∫ y in (0:ℝ)..b, T y) + be w k * (∫ y in (0:ℝ)..b, T y / y)
        + ((∫ y in (0:ℝ)..a, d y / (y + w)) - al w k * (∫ y in (0:ℝ)..a, d y)
          - be w k * (∫ y in (0:ℝ)..a, d y / y)
          - lam k * ∫ y in (0:ℝ)..a, (y / (y + w) - al w k * y - be w k))
        - ∫ y in a..b, Rm y := by
    have s5 : uIcc 0 a ⊆ uIcc 0 b := sub1
    have o : (∫ y in a..b, Rm y) = al w k * (∫ y in a..b, T y) + be w k * (∫ y in a..b, T y / y)
        - ∫ y in a..b, T y / (y + w) := by
      simp only [hRm]
      rw [intervalIntegral.integral_sub (((iT.mono_set sub2).const_mul _).add ((ib.mono_set sub2).const_mul _))
          (iTw.mono_set sub2),
        intervalIntegral.integral_add ((iT.mono_set sub2).const_mul _) ((ib.mono_set sub2).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have idw : IntervalIntegrable (fun y => d y / (y + w)) volume 0 a := by
      refine id0.mul_continuousOn (g := fun y => (y + w)⁻¹) ?_
      refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
      rw [uIcc_of_le a0] at hy
      show y + w ≠ 0
      linarith [hy.1]
    have iyW := yW a a0
    have inner : (∫ y in (0:ℝ)..a, T y / (y + w))
        = al w k * (∫ y in (0:ℝ)..a, T y) + be w k * (∫ y in (0:ℝ)..a, T y / y)
          + ((∫ y in (0:ℝ)..a, d y / (y + w)) - al w k * (∫ y in (0:ℝ)..a, d y)
            - be w k * (∫ y in (0:ℝ)..a, d y / y)
            - lam k * ∫ y in (0:ℝ)..a, (y / (y + w) - al w k * y - be w k)) := by
      have i1 := (iT.mono_set s5).const_mul (al w k)
      have i2 := (ib.mono_set s5).const_mul (be w k)
      have i3 := id0.const_mul (al w k)
      have i4 := idy.const_mul (be w k)
      have i5 := iyW.const_mul (lam k)
      rw [← intervalIntegral.integral_const_mul (al w k) T,
        ← intervalIntegral.integral_const_mul (be w k) (fun y => T y / y),
        ← intervalIntegral.integral_const_mul (al w k) d,
        ← intervalIntegral.integral_const_mul (be w k) (fun y => d y / y),
        ← intervalIntegral.integral_const_mul (lam k),
        ← intervalIntegral.integral_sub idw i3, ← intervalIntegral.integral_sub (idw.sub i3) i4,
        ← intervalIntegral.integral_sub ((idw.sub i3).sub i4) i5,
        ← intervalIntegral.integral_add i1 i2,
        ← intervalIntegral.integral_add (i1.add i2) (((idw.sub i3).sub i4).sub i5)]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
      rw [uIoc_of_le a0] at hy
      have yp : y ≠ 0 := hy.1.ne'
      have yw : y + w ≠ 0 := by linarith [hy.1]
      simp only [hd]
      field_simp
      ring
    rw [o, ← intervalIntegral.integral_add_adjacent_intervals (iTw.mono_set sub1) (iTw.mono_set sub2),
      ← intervalIntegral.integral_add_adjacent_intervals (iT.mono_set sub1) (iT.mono_set sub2),
      ← intervalIntegral.integral_add_adjacent_intervals (ib.mono_set sub1) (ib.mono_set sub2), inner]
    ring
  exact split
lemma near_zero : ∀ᶠ k in 𝓝[>] (0:ℝ), (0 < k ∧ k < 1 / 2) ∧ SmallK.I k ≠ 0 ∧
    SmallK.f (k / 2) ≠ 0 ∧ |lam k - 1 / 4| ≤ k ^ 2 := by
  have s : ∀ᶠ k in 𝓝[>] (0:ℝ), k ∈ Ioo (0:ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have mu : ∀ᶠ k in 𝓝[>] (0:ℝ), |lam k - 1 / 4| ≤ k ^ 2 := by
    have d : Tendsto (fun k : ℝ => 2 - k ^ 2 / 2) (𝓝[>] 0) (𝓝 2) := by
      simpa using (sq0.div_const 2).const_sub 2
    have t := (R3.E3L.SmallK.f_lim.add_const (1 / 8)).div d two_ne_zero
    have h : ∀ᶠ k in 𝓝[>] (0:ℝ), |((SmallK.f (k / 2) - 1) / k ^ 2 + 1 / 8) / (2 - k ^ 2 / 2)| ≤ 1 :=
      t.abs.eventually_le_const (by norm_num [abs_of_pos])
    filter_upwards [h, s] with k h hk
    obtain ⟨k0, k1⟩ := hk
    have h1 : 2 - k ^ 2 / 2 ≠ 0 := by nlinarith
    have h2 : 4 - k ^ 2 ≠ 0 := by nlinarith
    have h4 : 2 * 2 - k ^ 2 ≠ 0 := by nlinarith
    have h3 : k ≠ 0 := k0.ne'
    have e : lam k = (SmallK.f (k / 2) - 1 / 2) / (2 - k ^ 2 / 2) := by
      rw [f_eq k0 k1.le, eq_div_iff h1]
      unfold lam ell R12.E12C.Grad.fL
      field_simp; ring
    have e2 : lam k - 1 / 4 = ((SmallK.f (k / 2) - 1) / k ^ 2 + 1 / 8) / (2 - k ^ 2 / 2) * k ^ 2 := by
      have q : (SmallK.f (k / 2) - 1 / 2) / (2 - k ^ 2 / 2) - 1 / 4
          = (SmallK.f (k / 2) - 1 + k ^ 2 / 8) / (2 - k ^ 2 / 2) := by
        rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]; ring
      have h5 : k ^ 2 ≠ 0 := (pow_pos k0 2).ne'
      rw [e, q, div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ h5]
      congr 1; ring
    rw [e2, abs_mul, abs_of_nonneg (sq_nonneg k)]
    exact mul_le_of_le_one_left (sq_nonneg k) h
  filter_upwards [s, I_two.lim.eventually_ne (by norm_num : (-1:ℝ) ≠ 0),
    f_two.lim.eventually_ne one_ne_zero, mu] with k a b c d
  exact ⟨a, b, c, d⟩

end R15.X15D.Resp
end

#check @R15.X15D.Resp.split_eq
#check @R15.X15D.Resp.d_bounds
#check @R15.X15D.Resp.elem_bound
#print axioms R15.X15D.Resp.split_eq
#print axioms R15.X15D.Resp.d_bounds
#print axioms R15.X15D.Resp.elem_bound
#print axioms R15.X15D.Resp.near_zero