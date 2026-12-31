import LongTable.P_myb5v7uu_m61s2n
import LongTable.P_mybk61ol_cbirjj
import LongTable.P_mybkhvmm_52lr9t
import LongTable.P_mybnybf4_9iuzc9

/-!
Exchange gradient: the INNER limits of the two orders exist. `ν(k,m)` is the gradient coefficient of
`R12.E12C.Reader.gradient_coefficient` (#myb5v7uu-m61s2n), from the responses `X1`, `X0` of the box
determinants with screening `m`. For each `0 < k ≤ 1/2` the limit `N k = lim ν(k,m)`, `m → 0+`, exists and
`N k → 10/81`; for each `0 < m < 1` the limit `M m = lim ν(k,m)`, `k → 0+`, exists and `M m → 7/81`.

New here: existence. The two numbers then follow from the nested bounds already proved. The `m → 0` limit
uses #mybk61ol-cbirjj. The `k → 0` limit at fixed `m` uses the density of #mybkhvmm-52lr9t (sum rule,
first moment, its form for `y ≤ (2-k)²`): `resp(k,m)` is a combination of `S(k)`, `I(k)` and an elementary
function, up to `O(k³)`. No formula for `M m` is stated.
Definitions in the statement are written out in `R15.X15D.Inner` and proved equal to the imported ones.
-/

set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate Matrix

namespace R15.X15D.Inner

open R4.E4L.Setup R4.E4L.Density
open R3.E3L (SmallK.f SmallK.I)
open R15.X15D.Resp
lemma remainder {w k : ℝ} (w0 : 0 < w) (k0 : 0 < k) (k1 : k < 1 / 2)
    (P0 : Phys (R5.E5L.Sum.T k) k 31) (l0 : SmallK.I k ≠ 0) (f0 : SmallK.f (k / 2) ≠ 0)
    (mu : |lam k - 1 / 4| ≤ k ^ 2) :
    |(∫ y in (0:ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y / (y + w)) - M w k - be w k * k ^ 2 / 24|
      ≤ (270 + 9 / w) * k ^ 3 := by
  set T := R5.E5L.Sum.T k with hT
  set a := (2 - k) ^ 2 with ha
  set b := (2 + k) ^ 2 with hb
  have k2 : (0:ℝ) < k ^ 2 := by positivity
  have k2a : k ^ 2 ≤ a := by rw [ha]; nlinarith
  have a2 : (2:ℝ) ≤ a := by rw [ha]; nlinarith
  have a0 : 0 ≤ a := by linarith
  have a4 : a ≤ 4 := by rw [ha]; nlinarith
  have ab : a ≤ b := by rw [ha, hb]; nlinarith
  have b0 : 0 ≤ b := a0.trans ab
  have ay : a ≤ y0 k := by rw [ha, y0]; nlinarith
  have yb : y0 k ≤ b := by rw [hb, y0]; nlinarith
  have y4 : 4 ≤ y0 k := by unfold y0; linarith
  have ydiff : y0 k - a = 4 * k := by rw [ha, y0]; ring
  have ib : IntervalIntegrable (fun y => T y / y) volume 0 b := by
    by_contra h
    exact l0 (P0.first ▸ intervalIntegral.integral_undef h)
  have iT : IntervalIntegrable T volume 0 b := by
    by_contra h
    have := P0.sum ▸ intervalIntegral.integral_undef h
    exact f0 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have sub1 : uIcc 0 a ⊆ uIcc 0 b := uIcc_subset_uIcc_left (by
    rw [uIcc_of_le b0]; exact ⟨a0, ab⟩)
  have sub2 : uIcc a b ⊆ uIcc 0 b := uIcc_subset_uIcc_right (by
    rw [uIcc_of_le b0]; exact ⟨a0, ab⟩)
  have iTw : IntervalIntegrable (fun y => T y / (y + w)) volume 0 b := by
    refine ib.norm.mono_fun' ?_ ?_
    · exact iT.def'.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
    · rw [uIoc_of_le b0]
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun y hy => ?_)
      have h1 : 0 < y := hy.1
      show ‖T y / (y + w)‖ ≤ ‖T y / y‖
      rw [norm_div, norm_div, Real.norm_of_nonneg h1.le, Real.norm_of_nonneg (by linarith : 0 ≤ y + w)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) h1 (by linarith)
  set Rm : ℝ → ℝ := fun y => al w k * T y + be w k * (T y / y) - T y / (y + w) with hRm
  have iR : IntervalIntegrable Rm volume a b :=
    (((iT.mono_set sub2).const_mul _).add ((ib.mono_set sub2).const_mul _)).sub (iTw.mono_set sub2)
  have Rm_bd : ∀ y ∈ Ioc a b, |Rm y| ≤ 31 * k ^ 2 := outer_bound w0 k0 k1 T P0.bd
  have outer : |∫ y in a..b, Rm y| ≤ 248 * k ^ 3 := by
    refine (of_bound ab Rm_bd).trans_eq ?_
    rw [ha, hb]; ring
  set d : ℝ → ℝ := fun y => T y + lam k * y with hd
  set X := ∫ q in (0:ℝ)..k, 2 * P k q with hX
  obtain ⟨high0, cb, low0, dbd0⟩ := d_bounds k0 k1 T P0.inner mu
  have high : ∀ y ∈ Icc (k ^ 2) a, d y = (∫ q in (0:ℝ)..k, 2 * P k q) + lam k * k ^ 2 := high0
  have dbd : ∀ y ∈ Ioo 0 (k ^ 2), |d y| ≤ k ^ 2 := dbd0
  have low : ∀ y ∈ Ioo 0 (k ^ 2), |d y - (-(k / 12) * √y * (1 - √y / k) ^ 3)| ≤ k ^ 3 * √y / 6 + k ^ 2 * y := low0
  set c := (∫ q in (0:ℝ)..k, 2 * P k q) + lam k * k ^ 2 with hc
  have id0 : IntervalIntegrable d volume 0 a :=
    (iT.mono_set sub1).add (Continuous.intervalIntegrable (by fun_prop) _ _)
  have idy : IntervalIntegrable (fun y => d y / y) volume 0 a := by
    refine ((ib.mono_set sub1).add (intervalIntegrable_const (c := lam k))).congr fun y hy => ?_
    rw [uIoc_of_le a0] at hy
    have : y ≠ 0 := hy.1.ne'
    simp only [hd]
    field_simp
  have s3 : uIcc 0 (k ^ 2) ⊆ uIcc 0 a := uIcc_subset_uIcc_left (by
    rw [uIcc_of_le a0]; exact ⟨k2.le, k2a⟩)
  have s4 : uIcc (k ^ 2) a ⊆ uIcc 0 a := uIcc_subset_uIcc_right (by
    rw [uIcc_of_le a0]; exact ⟨k2.le, k2a⟩)
  have abs_d : ∫ y in (0:ℝ)..a, |d y| ≤ 9 * k ^ 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (id0.abs.mono_set s3) (id0.abs.mono_set s4)]
    have h1 : |∫ y in (0:ℝ)..k ^ 2, (|d y|)| ≤ k ^ 2 * (k ^ 2 - 0) := by
      refine of_bound k2.le fun y hy => ?_
      rw [abs_abs]
      rcases eq_or_lt_of_le hy.2 with e | e
      · rw [high y ⟨e.ge, e.le.trans k2a⟩]
        have : k ^ 4 ≤ k ^ 2 / 4 := by
          have : k ^ 2 ≤ 1 / 4 := by nlinarith
          nlinarith
        linarith
      · exact dbd y ⟨hy.1, e⟩
    have h2 : |∫ y in k ^ 2..a, (|d y|)| ≤ 2 * k ^ 4 * (a - k ^ 2) := by
      refine of_bound k2a fun y hy => ?_
      rw [abs_abs, high y ⟨hy.1.le, hy.2⟩]; exact cb
    have h3 : 2 * k ^ 4 * (a - k ^ 2) ≤ 8 * k ^ 4 := by
      have := mul_le_mul_of_nonneg_left (show a - k ^ 2 ≤ 4 by linarith) (by positivity : (0:ℝ) ≤ 2 * k ^ 4)
      linarith
    have e : k ^ 2 * (k ^ 2 - 0) = k ^ 4 := by ring
    linarith [(le_abs_self (∫ y in (0:ℝ)..k ^ 2, (|d y|))).trans h1,
      (le_abs_self (∫ y in k ^ 2..a, (|d y|))).trans h2]
  have J1 : |∫ y in (0:ℝ)..a, d y / (y + w)| ≤ 9 * k ^ 4 / w := by
    have i1 : IntervalIntegrable (fun y => |d y| / w) volume 0 a := id0.abs.div_const w
    have h : ‖∫ y in (0:ℝ)..a, d y / (y + w)‖ ≤ ∫ y in (0:ℝ)..a, |d y| / w := by
      refine intervalIntegral.norm_integral_le_of_norm_le a0 (ae_of_all _ fun y hy => ?_) i1
      have yw : 0 < y + w := by linarith [hy.1]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos yw]
      exact div_le_div_of_nonneg_left (abs_nonneg _) w0 (by linarith [hy.1])
    rw [Real.norm_eq_abs, intervalIntegral.integral_div] at h
    exact h.trans (div_le_div_of_nonneg_right abs_d w0.le)
  have al0 : 0 ≤ al w k := by unfold al; positivity
  have al1 : al w k ≤ 1 / 4 := by
    unfold al
    rw [div_le_iff₀ (by have : 0 < y0 k + w := (by linarith); positivity)]
    nlinarith [sq_nonneg (y0 k + w - 2)]
  have be0 : 0 ≤ be w k := by unfold be; positivity
  have be1 : be w k ≤ 1 := by
    unfold be
    rw [div_le_one (by have : 0 < y0 k + w := (by linarith); positivity)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have J2 : |al w k * ∫ y in (0:ℝ)..a, d y| ≤ 9 / 4 * k ^ 4 := by
    have h : |∫ y in (0:ℝ)..a, d y| ≤ 9 * k ^ 4 :=
      (intervalIntegral.abs_integral_le_integral_abs a0).trans abs_d
    rw [abs_mul, abs_of_nonneg al0]
    exact (mul_le_mul al1 h (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have J3 : |(∫ y in (0:ℝ)..a, d y / y) + k ^ 2 / 24| ≤ 4 / 3 * k ^ 4 + 8 * k ^ 3 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (idy.mono_set s3) (idy.mono_set s4)]
    have h1 := low_first (μ := k ^ 2) (d := d) k0 (idy.mono_set s3) (fun y hy => by
      have y0' : 0 < y := hy.1
      have sy : 0 < √y := sqrt_pos.2 y0'
      have q : √y * √y = y := mul_self_sqrt y0'.le
      have e : d y / y - -(k / 12) * (1 - √y / k) ^ 3 / √y
          = (d y - (-(k / 12) * √y * (1 - √y / k) ^ 3)) / y := by
        have : -(k / 12) * (1 - √y / k) ^ 3 / √y = -(k / 12) * √y * (1 - √y / k) ^ 3 / y := by
          rw [div_eq_div_iff sy.ne' y0'.ne']
          linear_combination (k / 12 * (1 - √y / k) ^ 3) * q
        rw [this, sub_div]
      rw [e, abs_div, abs_of_pos y0', div_le_iff₀ y0']
      refine (low y hy).trans_eq ?_
      have : (k ^ 3 / 6 / √y + k ^ 2) * y = k ^ 3 * √y / 6 + k ^ 2 * y := by
        have : y / √y = √y := by rw [div_eq_iff sy.ne', q]
        calc (k ^ 3 / 6 / √y + k ^ 2) * y = k ^ 3 / 6 * (y / √y) + k ^ 2 * y := by ring
          _ = _ := by rw [this]; ring
      rw [this])
    have h2 : |∫ y in k ^ 2..a, d y / y| ≤ 8 * k ^ 3 := by
      have e : (∫ y in k ^ 2..a, d y / y) = c * log (a / k ^ 2) := by
        rw [← integral_inv_of_pos k2 (by linarith), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le k2a] at hy
        simp only [high y hy, div_eq_mul_inv]
      have r1 : 1 ≤ a / k ^ 2 := (one_le_div k2).2 k2a
      have l0' : 0 ≤ log (a / k ^ 2) := log_nonneg r1
      have l1 : log (a / k ^ 2) ≤ 4 / k := by
        have q : a / k ^ 2 = ((2 - k) / k) ^ 2 := by rw [ha, div_pow]
        have p : 0 < (2 - k) / k := div_pos (by linarith) k0
        have h := log_le_sub_one_of_pos p
        have : (2 - k) / k ≤ 2 / k := div_le_div_of_nonneg_right (by linarith) k0.le
        rw [q, log_pow, Nat.cast_ofNat, show (4:ℝ) / k = 2 * (2 / k) by ring]
        linarith
      rw [e, abs_mul, abs_of_nonneg l0']
      refine (mul_le_mul cb l1 l0' (by positivity)).trans_eq ?_
      field_simp
      ring
    have e : ∀ x z : ℝ, x + z + k ^ 2 / 24 = (x + k ^ 2 / 24) + z := fun x z => by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have e4 : k ^ 2 * k ^ 2 = k ^ 4 := by ring
    linarith
  have J4 : |(∫ y in (0:ℝ)..a, (y / (y + w) - al w k * y - be w k)) - Af w (y0 k)| ≤ 4 * k ^ 3 :=
    elem_bound w0 k0 k1
  have split : (∫ y in (0:ℝ)..b, T y / (y + w))
      = al w k * (∫ y in (0:ℝ)..b, T y) + be w k * (∫ y in (0:ℝ)..b, T y / y)
        + ((∫ y in (0:ℝ)..a, d y / (y + w)) - al w k * (∫ y in (0:ℝ)..a, d y)
          - be w k * (∫ y in (0:ℝ)..a, d y / y)
          - lam k * ∫ y in (0:ℝ)..a, (y / (y + w) - al w k * y - be w k))
        - ∫ y in a..b, Rm y := split_eq w0 a0 ab T iT ib iTw
  have lb : |lam k| ≤ 1 := by
    have h := abs_le.1 mu
    have : k ^ 2 ≤ 1 / 4 := by nlinarith
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have J5 : |lam k * ((∫ y in (0:ℝ)..a, (y / (y + w) - al w k * y - be w k)) - Af w (y0 k))|
      ≤ 4 * k ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul lb J4 (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have J6 : |be w k * ((∫ y in (0:ℝ)..a, d y / y) + k ^ 2 / 24)| ≤ 4 / 3 * k ^ 4 + 8 * k ^ 3 := by
    rw [abs_mul, abs_of_nonneg be0]
    exact (mul_le_mul be1 J3 (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have E : (∫ y in (0:ℝ)..b, T y / (y + w)) - M w k - be w k * k ^ 2 / 24
      = (∫ y in (0:ℝ)..a, d y / (y + w)) - al w k * (∫ y in (0:ℝ)..a, d y)
        - be w k * ((∫ y in (0:ℝ)..a, d y / y) + k ^ 2 / 24)
        - lam k * ((∫ y in (0:ℝ)..a, (y / (y + w) - al w k * y - be w k)) - Af w (y0 k))
        - ∫ y in a..b, Rm y := by
    rw [split, P0.sum, P0.first, M]; ring
  rw [E]
  have k4 : k ^ 4 ≤ k ^ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left k1.le (by positivity : (0:ℝ) ≤ k ^ 3)
    have e : k ^ 3 * k = k ^ 4 := by ring
    linarith
  have J1' : |∫ y in (0:ℝ)..a, d y / (y + w)| ≤ 9 / w * k ^ 3 := by
    refine J1.trans ?_
    have : 0 ≤ k ^ 3 := by positivity
    have h : 9 * k ^ 4 / w ≤ 9 * k ^ 3 / w := div_le_div_of_nonneg_right (by linarith) w0.le
    exact h.trans_eq (by ring)
  have t : ∀ p q r s u : ℝ, |p - q - r - s - u| ≤ |p| + |q| + |r| + |s| + |u| := fun p q r s u => by
    linarith [abs_sub (p - q - r - s) u, abs_sub (p - q - r) s, abs_sub (p - q) r, abs_sub p q]
  refine (t _ _ _ _ _).trans ?_
  have : 0 ≤ k ^ 3 := by positivity
  linarith
lemma resp_two {m : ℝ} (m0 : 0 < m) : Has2 (fun k => R11.E11.Final.resp k m) (R11.E11.Final.Iloc m) := by
  set w := m ^ 2 with hw
  have w0 : 0 < w := by positivity
  have w4 : (4 : ℝ) + w ≠ 0 := by positivity
  have al2 : Has2 (fun k => al w k) (w / (4 + w) ^ 2) := by
    have h := Has2.of_sq (F := fun u => w / (4 + u + w) ^ 2)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simpa using pow_ne_zero 2 w4))
    simp only [add_zero] at h
    exact h
  have be2 : Has2 (fun k => be w k) (16 / (4 + w) ^ 2) := by
    have h := Has2.of_sq (F := fun u => (4 + u) ^ 2 / (4 + u + w) ^ 2)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simpa using pow_ne_zero 2 w4))
    simp only [add_zero] at h
    rw [show (4:ℝ) ^ 2 = 16 by norm_num] at h
    exact h
  have A2 : Has2 (fun k => Af w (y0 k)) (Af w 4) := by
    have d : DifferentiableAt ℝ (fun u => Af w (4 + u)) 0 := by
      unfold Af
      have p : DifferentiableAt ℝ (fun u : ℝ => 4 + u + w) 0 := by fun_prop
      have q : (4 : ℝ) + 0 + w ≠ 0 := by simpa using w4
      refine (((DifferentiableAt.sub (by fun_prop) ((DifferentiableAt.sub (p.log q) (by fun_prop)).const_mul w)).sub
        (((DifferentiableAt.div (by fun_prop) (p.pow 2) (pow_ne_zero 2 q)).mul (by fun_prop)).div_const 2)).sub
        ((DifferentiableAt.div (by fun_prop) (p.pow 2) (pow_ne_zero 2 q)).mul (by fun_prop)))
    have h := Has2.of_sq d
    simp only [add_zero] at h
    exact h
  have S2 : Has2 (fun k => -(2 * SmallK.f (k / 2) ^ 2)) (-2) := by
    have h := ((Has2.const 2).mul (f_two.mul f_two)).neg
    rw [show -(2 * ((1:ℝ) * 1)) = -2 by ring] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, hc.congr fun k => by ring⟩
  have M2 : Has2 (M w) (R11.E11.Final.Iloc m) := by
    have h := ((al2.mul S2).add (be2.mul I_two)).add (lam_two.mul A2).neg
    have v : w / (4 + w) ^ 2 * -2 + 16 / (4 + w) ^ 2 * -1 + -(1 / 4 * Af w 4) = R11.E11.Final.Iloc m := by
      have l : log (1 + 4 / m ^ 2) = log (4 + w) - log w := by
        rw [← hw, ← log_div w4 w0.ne']
        congr 1; field_simp; ring
      unfold R11.E11.Final.Iloc Af
      rw [l, ← hw]
      field_simp
      ring
    rw [v] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, hc.congr fun k => by unfold M; ring⟩
  obtain ⟨c, hc⟩ := M2
  have err : Tendsto (fun k => (R11.E11.Final.resp k m - M w k - be w k * k ^ 2 / 24) / k ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have z : Tendsto (fun k : ℝ => (270 + 9 / w) * k) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_id.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (270 + 9 / w)
      simpa using this
    refine squeeze_zero_norm' ?_ z
    filter_upwards [near_zero] with k ⟨⟨k0, k1⟩, l0, f0, mu⟩
    have h := remainder w0 k0 k1 (R14.E14C.Est.phys ⟨k0, k1⟩) l0 f0 mu
    have r : R11.E11.Final.resp k m = ∫ y in (0:ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y / (y + w) :=
      R11.E11.Final.response_eq k0 k1.le m0
    rw [← r] at h
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos k0 2), div_le_iff₀ (pow_pos k0 2)]
    exact h.trans_eq (by ring)
  refine ⟨c + 16 / (4 + w) ^ 2 / 24, ((err.add hc).add (be2.lim.div_const 24)).congr' ?_ |>.trans (by rw [zero_add])⟩
  filter_upwards [self_mem_nhdsWithin] with k (k0 : 0 < k)
  field_simp
  ring
abbrev Mom := (ℝ × ℝ) × ℝ
abbrev Z := ℤ × ℤ × ℤ
def nsq (p : Mom) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
def pt (L : ℝ) (a : Z) : Mom := ((2 * π / L * a.1, 2 * π / L * a.2.1), 2 * π / L * a.2.2)
def v (m : ℝ) (p : Mom) : ℝ := 4 * π / (nsq p + m ^ 2)
variable (B : Finset Z) (L : ℝ) (Mw : ℕ)
def H (ε : ℝ) : Matrix B B ℂ := fun a b =>
  (if a = b then ((nsq (pt L a) / 2 : ℝ) : ℂ) else 0)
    + ε * if (b : Z) = (a : Z) + (0, 0, (Mw : ℤ)) ∨ (a : Z) = (b : Z) + (0, 0, (Mw : ℤ)) then 1 else 0
def Ground (ε : ℝ) (γ : Matrix B B ℂ) : Prop :=
  let N := (Finset.univ.filter fun a : B => nsq (pt L a) < 1).card
  γ.IsHermitian ∧ γ * γ = γ ∧ γ.trace = N ∧ ∀ γ' : Matrix B B ℂ, γ'.IsHermitian → γ' * γ' = γ' →
    γ'.trace = N → (H B L Mw ε * γ).trace.re ≤ (H B L Mw ε * γ').trace.re
def Ex (m : ℝ) (γ : Matrix B B ℂ) : ℝ :=
  -(1 / L ^ 3) ^ 2 * (∑ a : B, ∑ b : B, ∑ c : B, ∑ d : B,
    if (a : Z) - (c : Z) = (b : Z) - (d : Z) then (v m (pt L a - pt L c) : ℂ) * (γ a b * conj (γ c d)) else 0).re
def rho (γ : Matrix B B ℂ) : ℂ :=
  2 / (L : ℂ) ^ 3 * ∑ a : B, ∑ b : B, if (b : Z) = (a : Z) + (0, 0, (Mw : ℤ)) then γ a b else 0
def Big : Prop := ∀ a : Z, nsq (pt L a) < 1 →
  a ∈ B ∧ a + (0, 0, (Mw : ℤ)) ∈ B ∧ a - (0, 0, (Mw : ℤ)) ∈ B
def Expands (m E D : ℝ) : Prop :=
  ∀ γ : ℝ → Matrix B B ℂ, (∀ ε, Ground B L Mw ε (γ ε)) →
    Tendsto (fun ε => (Ex B L m (γ ε) - Ex B L m (γ 0)) / ε ^ 2) (𝓝[≠] 0) (𝓝 E) ∧
    Tendsto (fun ε : ℝ => rho B L Mw (γ ε) / ε) (𝓝[≠] 0) (𝓝 (D : ℂ))
def Response (k m X1 X0 : ℝ) : Prop :=
  ∀ B : ℕ → Finset Z, (∀ j, 0 < j → Big (B j) (2 * π * j / k) j) → ∃ E D : ℕ → ℝ,
    (∀ j, 0 < j → Expands (B j) (2 * π * j / k) j m (E j) (D j)) ∧
    Tendsto E atTop (𝓝 X1) ∧ Tendsto D atTop (𝓝 X0)
theorem Response_eq : Response = R12.E12C.Reader.Response := rfl
/-- **Both inner limits exist, and their limits are `10/81` and `7/81`.** `κ₀` and `ν` are those of
`gradient_coefficient`. -/
theorem inner_limits (X1 X0 : ℝ → ℝ → ℝ)
    (hX : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k m (X1 k m) (X0 k m)) :
    ∃ κ₀ : ℝ → ℝ,
    (∀ m, 0 < m → m < 1 → Tendsto (fun k => X1 k m / X0 k m ^ 2) (𝓝[>] 0) (𝓝 (κ₀ m))) ∧
    ∀ ν : ℝ → ℝ → ℝ, (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m →
      -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4) = (X1 k m / X0 k m ^ 2 - κ₀ m) / 4) →
    (∃ N : ℝ → ℝ, (∀ k, 0 < k → k ≤ 1 / 2 → Tendsto (fun m => ν k m) (𝓝[>] 0) (𝓝 (N k))) ∧
      Tendsto N (𝓝[>] 0) (𝓝 (10 / 81))) ∧
    (∃ Mm : ℝ → ℝ, (∀ m, 0 < m → m < 1 → Tendsto (fun k => ν k m) (𝓝[>] 0) (𝓝 (Mm m))) ∧
      Tendsto Mm (𝓝[>] 0) (𝓝 (7 / 81))) := by
  rw [Response_eq] at hX
  obtain ⟨κ₀, hκ, h⟩ := R12.E12C.Reader.gradient_coefficient X1 X0 hX
  refine ⟨κ₀, hκ, fun ν hν => ?_⟩
  obtain ⟨-, -, n1, n2, -⟩ := h ν hν
  have p := pi_pos
  have e : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → X1 k m / X0 k m ^ 2 = R12.E12C.Grad.Kx k m := fun k m a b c => by
    have h := R12.E12C.Reader.response_uniq a (hX k m a b c) (R12.E12C.Reader.response_val a b c)
    rw [h.1, h.2]; rfl
  have sm : ∀ᶠ k in 𝓝[>] (0:ℝ), k ∈ Ioo (0:ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have kap : ∀ m, 0 < m → m < 1 → κ₀ m = π * R11.E11.Final.Iloc m := fun m m0 m1 => by
    refine tendsto_nhds_unique ((hκ m m0 m1).congr' ?_) (R12.E12C.Grad.kernel_local m0 m1)
    filter_upwards [sm] with k hk using e k m hk.1 hk.2.le m0
  have val : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → m < 1 →
      ν k m = -(8 / 9) * ((R11.E11.Final.resp k m * (SmallK.f (k / 2) * SmallK.f (k / 2))⁻¹
        - R11.E11.Final.Iloc m) / k ^ 2) := by
    intro k m k0 k1 m0 m1
    have h := hν k m k0 k1 m0
    rw [e k m k0 k1 m0, kap m m0 m1, R12.E12C.Grad.Kx_eq k0 k1, ← f_eq k0 k1] at h
    set F := SmallK.f (k / 2) * SmallK.f (k / 2) with hF
    rw [show SmallK.f (k / 2) ^ 2 = F by rw [hF, sq]] at h
    rw [← div_eq_mul_inv]
    set q := R11.E11.Final.resp k m / F
    have h' : (q - R11.E11.Final.Iloc m) = -(9 / 8) * ν k m * k ^ 2 := by
      have : π * ((q - R11.E11.Final.Iloc m) + 9 / 8 * ν k m * k ^ 2) = 0 := by linear_combination -4 * h
      have := (mul_eq_zero.1 this).resolve_left p.ne'
      linarith
    rw [h']
    field_simp
  set N : ℝ → ℝ := fun k => -(8 / 9) *
    ((SmallK.I k * (SmallK.f (k / 2) * SmallK.f (k / 2))⁻¹ - -1) / k ^ 2) with hN
  have Il : Tendsto R11.E11.Final.Iloc (𝓝[>] 0) (𝓝 (-1)) := by
    have z : Tendsto (fun m : ℝ => m ^ 2 / 4 * log (1 + 4 / m ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' (g := fun m => m) ?_ ?_
        ((continuous_id.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with m (m0 : 0 < m)
        have : 0 ≤ log (1 + 4 / m ^ 2) := log_nonneg (by
          have : 0 ≤ 4 / m ^ 2 := by positivity
          linarith)
        positivity
      · filter_upwards [self_mem_nhdsWithin] with m (m0 : 0 < m)
        have h1 : log (1 + 4 / m ^ 2) ≤ 2 * log (1 + 2 / m) := by
          have : log ((1 + 2 / m) ^ 2) = 2 * log (1 + 2 / m) := by rw [log_pow]; norm_num
          rw [← this]
          refine log_le_log (by positivity) ?_
          have : (1 + 2 / m) ^ 2 = 1 + 4 / m ^ 2 + 4 / m := by field_simp; ring
          rw [this]
          have : 0 ≤ 4 / m := by positivity
          linarith
        have h2 : log (1 + 2 / m) ≤ 2 / m := by
          have := log_le_sub_one_of_pos (show 0 < 1 + 2 / m by positivity)
          linarith
        have h3 : log (1 + 4 / m ^ 2) ≤ 4 / m := by
          have e4 : 4 / m = 2 * (2 / m) := by ring
          linarith
        refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
        field_simp
    have := z.const_add (-1)
    rw [add_zero] at this
    exact this
  have lim1 : ∀ k, 0 < k → k ≤ 1 / 2 → Tendsto (fun m => ν k m) (𝓝[>] 0) (𝓝 (N k)) := by
    intro k k0 k1
    have r : Tendsto (fun m => R11.E11.Final.resp k m) (𝓝[>] 0) (𝓝 (SmallK.I k)) := by
      have t := (R14.E14D.Bare.bare_value k0 k1).2
      rw [R14.E14D.Bare.density_closed k0 k1] at t
      refine t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with m (m0 : 0 < m)
      exact (R11.E11.Final.response_eq k0 k1 m0).symm
    have t := (((r.mul_const (SmallK.f (k / 2) * SmallK.f (k / 2))⁻¹).sub Il).div_const (k ^ 2)).const_mul (-(8 / 9))
    refine t.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with m hm
    exact (val k m k0 k1 hm.1 hm.2).symm
  have ex2 : ∀ m, 0 < m → m < 1 → ∃ c, Tendsto (fun k => ν k m) (𝓝[>] 0) (𝓝 c) := by
    intro m m0 m1
    have h := (resp_two m0).mul ((f_two.mul f_two).inv (by norm_num))
    rw [show R11.E11.Final.Iloc m * (1 * 1 : ℝ)⁻¹ = R11.E11.Final.Iloc m by norm_num] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨-(8 / 9) * c, (hc.const_mul (-(8 / 9))).congr' ?_⟩
    filter_upwards [sm] with k hk
    exact (val k m hk.1 hk.2.le m0 m1).symm
  have ex3 : ∀ m : ℝ, ∃ c, 0 < m → m < 1 → Tendsto (fun k => ν k m) (𝓝[>] 0) (𝓝 c) := fun m => by
    by_cases h : 0 < m ∧ m < 1
    · exact (ex2 m h.1 h.2).imp fun _ t _ _ => t
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose Mm hM using ex3
  refine ⟨⟨N, lim1, ?_⟩, ⟨Mm, hM, ?_⟩⟩
  · refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    filter_upwards [n1 (ε / 2) (by positivity), sm] with k hk s
    have := le_of_tendsto (((lim1 k s.1 s.2.le).sub_const (10 / 81)).abs) (hk.mono fun _ h => h.le)
    rw [Real.dist_eq]; linarith
  · refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    filter_upwards [n2 (ε / 2) (by positivity), Ioo_mem_nhdsGT one_pos] with m hm s
    have := le_of_tendsto (((hM m s.1 s.2).sub_const (7 / 81)).abs) (hm.mono fun _ h => h.le)
    rw [Real.dist_eq]; linarith
theorem inner_limits_nonvacuous : ∃ X1 X0 : ℝ → ℝ → ℝ,
    ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k m (X1 k m) (X0 k m) :=
  ⟨_, _, fun _ _ => R12.E12C.Reader.response_val⟩
theorem inner_limits_instance : ∃ (ν : ℝ → ℝ → ℝ) (N Mm : ℝ → ℝ),
    (∀ k, 0 < k → k ≤ 1 / 2 → Tendsto (fun m => ν k m) (𝓝[>] 0) (𝓝 (N k))) ∧
    Tendsto N (𝓝[>] 0) (𝓝 (10 / 81)) ∧
    (∀ m, 0 < m → m < 1 → Tendsto (fun k => ν k m) (𝓝[>] 0) (𝓝 (Mm m))) ∧
    Tendsto Mm (𝓝[>] 0) (𝓝 (7 / 81)) := by
  obtain ⟨κ₀, -, h⟩ := inner_limits _ _ fun _ _ => R12.E12C.Reader.response_val
  obtain ⟨⟨N, a, b⟩, ⟨Mm, c, d⟩⟩ := h (fun k m => -(8 / (9 * π)) *
    ((R11.E11.Final.resp k m / π ^ 3 / R12.E12C.Grad.Pi0 k ^ 2 - κ₀ m) / k ^ 2))
    fun k m k0 _ _ => by have := pi_pos; field_simp; ring
  exact ⟨_, N, Mm, a, b, c, d⟩

end R15.X15D.Inner
end

#check @R15.X15D.Inner.inner_limits
#check @R15.X15D.Inner.inner_limits_instance
#print axioms R15.X15D.Inner.inner_limits
#print axioms R15.X15D.Inner.inner_limits_instance