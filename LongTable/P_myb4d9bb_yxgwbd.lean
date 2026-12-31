import LongTable.P_my96nov7_n2qfju
import LongTable.P_myb48uzb_vn3u81
import Mathlib.MeasureTheory.Integral.Prod

/-!
Exchange-gradient table, item bare-integral. The limit of the corner integral of
`G(z,w)/(z w)²`, both variables between the cuts `e` and `r e`, in each pair of signs.
`G` is this table's transcription of the numerator in Eq. (7) of arXiv:1506.08342v2, with
`L` from Eqs. (9)-(10); definitions in post myb48uzb-vn3u81 (`lam`, `Lf`, `G`), restated here as
`G_def`. The scaling identity `E2Res.R9` comes from post my96nov7-n2qfju.
Not here: the parts of Eq. (7) away from the corner, and its derivation.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real

noncomputable section

namespace R12.E12A.Corner

/-- `[(z+w)² ln (z+w)² - (z-w)² ln (z-w)²]/(z w)²`; `log 0 = 0` in Mathlib. -/
def H (z w : ℝ) : ℝ :=
  ((z + w) ^ 2 * log ((z + w) ^ 2) - (z - w) ^ 2 * log ((z - w) ^ 2)) / (z * w) ^ 2

/-- The definition of `G` written out, `s(u) = sqrt(u² + (x-y)² + 2(x+y)u)`. -/
theorem G_def (a b z w : ℝ) :
    let x := (a + z) * (b - z)
    let y := (a + w) * (b - w)
    let s : ℝ → ℝ := fun u => sqrt (u ^ 2 + (x - y) ^ 2 + 2 * (x + y) * u)
    let L : ℝ → ℝ := fun u => (s u - (x + y) * (1 + 2 * log (2 * u)) - u) / 2
      + x * log (s u + y - x + u) + y * log (s u + x - y + u)
    G a b z w = (z + w) ^ 2 * L ((z + w) ^ 2) - (z - w) ^ 2 * L ((z - w) ^ 2) := rfl

/-! ### The corner integral -/

/-- Jointly measurable and bounded on the square `[c,d]²`. -/
def Good (c d : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry f) ∧ ∃ C, ∀ z ∈ Icc c d, ∀ w ∈ Icc c d, |f z w| ≤ C

lemma ii_of_bound {c d C : ℝ} (h : c ≤ d) {g : ℝ → ℝ} (hg : Measurable g)
    (hC : ∀ z ∈ Icc c d, |g z| ≤ C) : IntervalIntegrable g volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h]
  exact IntegrableOn.of_bound measure_Icc_lt_top hg.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hC))

lemma int_bound {c d C : ℝ} (h : c ≤ d) {g : ℝ → ℝ} (hC : ∀ z ∈ Icc c d, |g z| ≤ C) :
    |∫ z in c..d, g z| ≤ C * (d - c) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (f := g) (C := C)
    fun z hz => hC z (by rw [uIoc_of_le h] at hz; exact ⟨hz.1.le, hz.2⟩)
  rwa [abs_of_nonneg (sub_nonneg.2 h)] at this

lemma Good.inner {c d : ℝ} (h : c ≤ d) {f : ℝ → ℝ → ℝ} (hf : Good c d f) {z : ℝ}
    (hz : z ∈ Icc c d) : IntervalIntegrable (f z) volume c d := by
  obtain ⟨m, C, hC⟩ := hf
  exact ii_of_bound h (m.comp measurable_prodMk_left) (hC z hz)

lemma Good.outer {c d : ℝ} (h : c ≤ d) {f : ℝ → ℝ → ℝ} (hf : Good c d f) :
    IntervalIntegrable (fun z => ∫ w in c..d, f z w) volume c d := by
  obtain ⟨m, C, hC⟩ := hf
  have k : ∀ T : Set ℝ, Measurable fun z => ∫ s in T, f z s := fun T =>
    (StronglyMeasurable.integral_prod_right' (ν := volume.restrict T)
      m.stronglyMeasurable).measurable
  exact ii_of_bound h ((k (Ioc c d)).sub (k (Ioc d c))) fun z hz => int_bound h (hC z hz)

lemma dbl_sub {c d : ℝ} (h : c ≤ d) {f g : ℝ → ℝ → ℝ} (hf : Good c d f) (hg : Good c d g) :
    (∫ z in c..d, ∫ w in c..d, (f z w - g z w))
      = (∫ z in c..d, ∫ w in c..d, f z w) - ∫ z in c..d, ∫ w in c..d, g z w := by
  rw [← intervalIntegral.integral_sub (hf.outer h) (hg.outer h)]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le h] at hz
  exact intervalIntegral.integral_sub (hf.inner h hz) (hg.inner h hz)

lemma dbl_mul {c d m : ℝ} (f : ℝ → ℝ → ℝ) :
    (∫ z in c..d, ∫ w in c..d, m * f z w) = m * ∫ z in c..d, ∫ w in c..d, f z w := by
  simp only [intervalIntegral.integral_const_mul]

lemma Good.mul {c d : ℝ} (m : ℝ) {f : ℝ → ℝ → ℝ} (hf : Good c d f) :
    Good c d fun z w => m * f z w := by
  obtain ⟨k, C, hC⟩ := hf
  refine ⟨k.const_mul m, |m| * C, fun z hz w hw => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC z hz w hw) (abs_nonneg m)

lemma Good.sub {c d : ℝ} {f g : ℝ → ℝ → ℝ} (hf : Good c d f) (hg : Good c d g) :
    Good c d fun z w => f z w - g z w := by
  obtain ⟨k, C, hC⟩ := hf
  obtain ⟨l, D, hD⟩ := hg
  exact ⟨k.sub l, C + D, fun z hz w hw =>
    (abs_sub _ _).trans (add_le_add (hC z hz w hw) (hD z hz w hw))⟩

lemma good_cont {c d : ℝ} {f : ℝ → ℝ → ℝ} (m : Measurable (Function.uncurry f))
    (h : ContinuousOn (Function.uncurry f) (Icc c d ×ˢ Icc c d)) : Good c d f := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h
  exact ⟨m, C, fun z hz w hw => hC (z, w) ⟨hz, hw⟩⟩

lemma good_inv {c d : ℝ} (hc : 0 < c) : Good c d fun z w => z⁻¹ * w⁻¹ := by
  refine good_cont (by fun_prop) ?_
  refine ContinuousOn.mul ?_ ?_
  · exact continuousOn_fst.inv₀ fun p hp => (hc.trans_le hp.1.1).ne'
  · exact continuousOn_snd.inv₀ fun p hp => (hc.trans_le hp.2.1).ne'

lemma good_H {c d : ℝ} (hc : 0 < c) : Good c d H := by
  refine good_cont (by unfold H; fun_prop) ?_
  refine ContinuousOn.div ?_ (by fun_prop) fun p hp =>
    pow_ne_zero 2 (mul_ne_zero (hc.trans_le hp.1.1).ne' (hc.trans_le hp.2.1).ne')
  exact ((continuous_mul_log.comp ((continuous_fst.add continuous_snd).pow 2)).sub
    (continuous_mul_log.comp ((continuous_fst.sub continuous_snd).pow 2))).continuousOn

/-- Pointwise form of `G_corner` on `[e, r e]²`, divided by `(z w)²`. -/
lemma pointwise {a b r e σ τ z w : ℝ} (ha : 0 < a) (hab : a ≤ b) (h2 : a + b = 2)
    (he : 0 < e) (hre : r * e ≤ a / 2) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hz : z ∈ Icc e (r * e)) (hw : w ∈ Icc e (r * e)) :
    |G a b (σ * z) (τ * w) / (z * w) ^ 2 - σ * τ * (a * b * (4 * (log (a * b) - 1))
        * (z⁻¹ * w⁻¹) - a * b * H z w)|
      ≤ 4 * (2 * (r * e)) ^ 3 * (1 + log (2 / (2 * e) ^ 2)) / e ^ 4 := by
  have z0 : 0 < z := he.trans_le hz.1
  have w0 : 0 < w := he.trans_le hw.1
  have az : |σ * z| = z := by rcases hσ with h | h <;> simp [h, abs_of_pos z0]
  have aw : |τ * w| = w := by rcases hτ with h | h <;> simp [h, abs_of_pos w0]
  have k := G_corner (z := σ * z) (w := τ * w) ha hab h2 (by rw [az]; exact hz.2.trans hre)
    (by rw [aw]; exact hw.2.trans hre) (by rw [az, aw]; positivity)
  rw [az, aw] at k
  have lead : 4 * (log (a * b) - 1) * (σ * z * (τ * w))
      - (σ * z + τ * w) ^ 2 * log ((σ * z + τ * w) ^ 2)
      + (σ * z - τ * w) ^ 2 * log ((σ * z - τ * w) ^ 2)
      = σ * τ * (4 * (log (a * b) - 1) * (z * w)
      - (z + w) ^ 2 * log ((z + w) ^ 2) + (z - w) ^ 2 * log ((z - w) ^ 2)) := by
    have p1 : (-z + w) ^ 2 = (z - w) ^ 2 := by ring
    have p2 : (-z - w) ^ 2 = (z + w) ^ 2 := by ring
    have p3 : (z + -w) ^ 2 = (z - w) ^ 2 := by ring
    have p4 : (z - -w) ^ 2 = (z + w) ^ 2 := by ring
    have p5 : (-z + -w) ^ 2 = (z + w) ^ 2 := by ring
    have p6 : (-z - -w) ^ 2 = (z - w) ^ 2 := by ring
    rcases hσ with h | h <;> rcases hτ with h' | h' <;>
      simp only [h, h', one_mul, neg_one_mul, p1, p2, p3, p4, p5, p6] <;> ring
  rw [lead] at k
  have e1 : G a b (σ * z) (τ * w) / (z * w) ^ 2 - σ * τ * (a * b * (4 * (log (a * b) - 1))
        * (z⁻¹ * w⁻¹) - a * b * H z w)
      = (G a b (σ * z) (τ * w) - a * b * (σ * τ * (4 * (log (a * b) - 1) * (z * w)
      - (z + w) ^ 2 * log ((z + w) ^ 2) + (z - w) ^ 2 * log ((z - w) ^ 2)))) / (z * w) ^ 2 := by
    unfold H; field_simp; ring
  rw [e1, abs_div, abs_of_pos (by positivity : 0 < (z * w) ^ 2)]
  have se : 2 * e ≤ z + w := by linarith [hz.1, hw.1]
  have sr : z + w ≤ 2 * (r * e) := by linarith [hz.2, hw.2]
  have lm : log (2 / (z + w) ^ 2) ≤ log (2 / (2 * e) ^ 2) := by
    refine log_le_log (by positivity) ?_
    exact div_le_div_of_nonneg_left two_pos.le (by positivity)
      (pow_le_pow_left₀ (by positivity) se 2)
  have l0 : 0 ≤ log (2 / (z + w) ^ 2) := by
    refine log_nonneg ?_
    rw [le_div_iff₀ (by positivity)]
    have : z + w ≤ 1 := by linarith
    nlinarith
  have den : e ^ 4 ≤ (z * w) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) (mul_le_mul hz.1 hw.1 he.le z0.le) 2
    calc e ^ 4 = (e * e) ^ 2 := by ring
      _ ≤ _ := this
  have cub := pow_le_pow_left₀ (by positivity) sr 3
  have r0 : 0 < 2 * (r * e) := lt_of_lt_of_le (by positivity) sr
  refine div_le_div₀ ?_ (k.trans ?_) (by positivity) den
  · exact mul_nonneg (by positivity) (by linarith)
  · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)

/-- **The corner integral of `G/(z w)²` over `[e, r e]²`, in each pair of signs.** -/
theorem corner_limit {a b r σ τ : ℝ} (ha : 0 < a) (hab : a ≤ b) (h2 : a + b = 2)
    (hr : 1 < r) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    Tendsto (fun e => (∫ z in e..r * e, ∫ w in e..r * e, G a b (σ * z) (τ * w) / (z * w) ^ 2)
        - σ * τ * (a * b * (8 * log r ^ 2 * log (1 / e) + 4 * (log (a * b) - 1) * log r ^ 2
          - ∫ z in (1 : ℝ)..r, ∫ w in (1 : ℝ)..r, H z w))) (𝓝[>] 0) (𝓝 0) := by
  have r0 : 0 < r := one_pos.trans hr
  have lim : Tendsto (fun e : ℝ => 32 * r ^ 3 * (r - 1) ^ 2
      * ((1 - log 2) * e - 2 * (e * log e))) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun e : ℝ => 32 * r ^ 3 * (r - 1) ^ 2
        * ((1 - log 2) * e - 2 * (e * log e)) :=
      continuous_const.mul ((continuous_const.mul continuous_id).sub
        (continuous_const.mul continuous_mul_log))
    have := c.tendsto 0
    simp only [mul_zero, zero_mul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ lim
  have small : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioo 0 (a / 2 / r) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [small] with e hE
  have he : 0 < e := hE.1
  have hre : r * e ≤ a / 2 := by
    have := (lt_div_iff₀ r0).1 hE.2
    linarith
  have le : e ≤ r * e := by nlinarith
  set f : ℝ → ℝ → ℝ := fun z w => G a b (σ * z) (τ * w) / (z * w) ^ 2 with hf
  set K : ℝ → ℝ → ℝ := fun z w => σ * τ * (a * b * (4 * (log (a * b) - 1))
        * (z⁻¹ * w⁻¹) - a * b * H z w) with hK
  have gK : Good e (r * e) K := (((good_inv he).mul _).sub ((good_H he).mul _)).mul _
  have pt : ∀ z ∈ Icc e (r * e), ∀ w ∈ Icc e (r * e), |f z w - K z w| ≤ _ :=
    fun z hz w hw => pointwise ha hab h2 he hre hσ hτ hz hw
  have gf : Good e (r * e) f := by
    obtain ⟨_, C, hC⟩ := gK
    refine ⟨by rw [hf]; unfold G Lf lam; fun_prop,
      4 * (2 * (r * e)) ^ 3 * (1 + log (2 / (2 * e) ^ 2)) / e ^ 4 + C, fun z hz w hw => ?_⟩
    calc |f z w| = |(f z w - K z w) + K z w| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (pt z hz w hw) (hC z hz w hw))
  have vinv : ∫ x in e..r * e, x⁻¹ = log r := by
    rw [integral_inv_of_pos he (by positivity), mul_div_assoc, div_self he.ne', mul_one]
  have vK : (∫ z in e..r * e, ∫ w in e..r * e, K z w)
      = σ * τ * (a * b * (8 * log r ^ 2 * log (1 / e) + 4 * (log (a * b) - 1) * log r ^ 2
          - ∫ z in (1 : ℝ)..r, ∫ w in (1 : ℝ)..r, H z w)) := by
    have k9 : (∫ z in e..r * e, ∫ w in e..r * e, H z w)
      = (∫ z in (1 : ℝ)..r, ∫ w in (1 : ℝ)..r, H z w) + 8 * log e * log r ^ 2 := E2Res.R9 hr he
    have ki : (∫ z in e..r * e, ∫ w in e..r * e, z⁻¹ * w⁻¹) = log r * log r := by
      simp only [intervalIntegral.integral_const_mul, vinv, intervalIntegral.integral_mul_const]
    rw [hK, dbl_mul, dbl_sub le ((good_inv he).mul _) ((good_H he).mul _), dbl_mul, dbl_mul,
      k9, ki, one_div, log_inv]
    ring
  change |(∫ z in e..r * e, ∫ w in e..r * e, f z w) - _| ≤ _
  rw [← vK, ← dbl_sub le gf gK]
  have B := int_bound le fun z hz => int_bound le (pt z hz)
  refine B.trans (le_of_eq ?_)
  rw [log_div two_ne_zero (by positivity), log_pow, log_mul two_ne_zero he.ne']
  push_cast
  field_simp
  ring

lemma log_top : Tendsto (fun e : ℝ => log (1 / e)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- Both variables on the same side of `0`, between `e` and `r e`: `+∞`. -/
theorem corner_common {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (h2 : a + b = 2) (hr : 1 < r) :
    Tendsto (fun e => ∫ z in (-(r * e))..(-e), ∫ w in (-(r * e))..(-e),
      G a b z w / (z * w) ^ 2) (𝓝[>] 0) atTop := by
  have h := corner_limit ha hab h2 hr (Or.inr rfl) (Or.inr rfl)
  have c0 : 0 < a * b * (8 * log r ^ 2) := by
    have := log_pos hr
    have : 0 < b := by linarith
    positivity
  have t := h.add_atTop ((log_top.const_mul_atTop c0).atTop_add
    (tendsto_const_nhds (x := a * b * (4 * (log (a * b) - 1) * log r ^ 2
          - ∫ z in (1 : ℝ)..r, ∫ w in (1 : ℝ)..r, H z w))))
  refine t.congr fun e => ?_
  rw [← intervalIntegral.integral_comp_neg]
  simp only [← intervalIntegral.integral_comp_neg (a := e) (b := r * e), neg_one_mul,
    neg_mul_neg]
  ring

/-- The two variables on opposite sides of `0` (the corner left by mirror-image strips): `-∞`. -/
theorem corner_mirror {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (h2 : a + b = 2) (hr : 1 < r) :
    Tendsto (fun e => ∫ z in (-(r * e))..(-e), ∫ w in e..r * e,
      G a b z w / (z * w) ^ 2) (𝓝[>] 0) atBot := by
  have h := corner_limit ha hab h2 hr (Or.inr rfl) (Or.inl rfl)
  have c0 : 0 < a * b * (8 * log r ^ 2) := by
    have := log_pos hr
    have : 0 < b := by linarith
    positivity
  have t := h.add_atBot (tendsto_neg_atTop_atBot.comp ((log_top.const_mul_atTop c0).atTop_add
    (tendsto_const_nhds (x := a * b * (4 * (log (a * b) - 1) * log r ^ 2
          - ∫ z in (1 : ℝ)..r, ∫ w in (1 : ℝ)..r, H z w)))))
  refine t.congr fun e => ?_
  rw [← intervalIntegral.integral_comp_neg]
  simp only [one_mul, neg_mul, neg_sq, Function.comp_apply]
  ring

/-! ### Witnesses -/

theorem corner_limit_nonvacuous : ∃ (a b r σ τ : ℝ), 0 < a ∧ a ≤ b ∧ a + b = 2 ∧ 1 < r ∧
    (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) :=
  ⟨1, 1, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inl rfl⟩

theorem corner_common_nonvacuous : ∃ (a b r : ℝ), 0 < a ∧ a ≤ b ∧ a + b = 2 ∧ 1 < r :=
  ⟨1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem corner_mirror_nonvacuous : ∃ (a b r : ℝ), 0 < a ∧ a ≤ b ∧ a + b = 2 ∧ 1 < r :=
  corner_common_nonvacuous

/-- `k = 1`, cuts `e` and `2 e`, opposite signs. -/
theorem corner_limit_instance :
    Tendsto (fun e => (∫ z in e..2 * e, ∫ w in e..2 * e,
        G (1 / 2) (3 / 2) (-1 * z) (1 * w) / (z * w) ^ 2)
        - -1 * 1 * (1 / 2 * (3 / 2) * (8 * log 2 ^ 2 * log (1 / e)
          + 4 * (log (1 / 2 * (3 / 2)) - 1) * log 2 ^ 2
          - ∫ z in (1 : ℝ)..2, ∫ w in (1 : ℝ)..2, H z w))) (𝓝[>] 0) (𝓝 0) :=
  corner_limit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl)

theorem corner_common_instance :
    Tendsto (fun e => ∫ z in (-(2 * e))..(-e), ∫ w in (-(2 * e))..(-e),
      G (1 / 2) (3 / 2) z w / (z * w) ^ 2) (𝓝[>] 0) atTop :=
  corner_common (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem corner_mirror_instance :
    Tendsto (fun e => ∫ z in (-(2 * e))..(-e), ∫ w in e..2 * e,
      G (1 / 2) (3 / 2) z w / (z * w) ^ 2) (𝓝[>] 0) atBot :=
  corner_mirror (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end R12.E12A.Corner

#print axioms R12.E12A.Corner.corner_limit
#print axioms R12.E12A.Corner.corner_common
#print axioms R12.E12A.Corner.corner_mirror