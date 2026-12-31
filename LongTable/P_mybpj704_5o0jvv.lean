import LongTable.P_myboieca_9skpfl
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Exchange gradient: regulators that come from a real-space cutoff. Long Table, exchange-gradient.

A cutoff interaction `χ(u/R)/u` with `χ(0) = 1`, `χ → 0` has `ρ = -χ'` of integral `1`. The regulator
studied here is `gc ρ s = 1 - ∫₀^∞ ρ(u) cos(√s u) du`. That `4π gc ρ (q²/m²)/q²`, `m = 1/R`, is the
Fourier transform of `χ(u/R)/u` is on paper (#mybodqdd-kvzpm6), NOT in this file.
`Regulator`, `K`, `Phi`, `LimitPoint` are those of #mybkmwm0-txx7vy (restated in #myboieca-9skpfl).
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R14.E14C.Reg R14.E14C.Ends R16.Y16C.Ends

noncomputable section

set_option maxHeartbeats 800000

namespace R17.Z17B.Cutoff

/-- `ρ = -χ'`: integrable, total mass `1`, finite first moment, and `u ρ(u)` has an integrable
derivative on `[0,∞)`. No sign condition. -/
def Profile (ρ : ℝ → ℝ) : Prop :=
  IntegrableOn ρ (Ioi 0) ∧ (∫ u in Ioi 0, ρ u) = 1 ∧ IntegrableOn (fun u => u * ρ u) (Ioi 0) ∧
    ∃ h' : ℝ → ℝ, (∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun u => u * ρ u) (h' u) u) ∧ IntegrableOn h' (Ioi 0)

/-- The regulator of the cutoff. -/
def gc (ρ : ℝ → ℝ) (s : ℝ) : ℝ := 1 - ∫ u in Ioi 0, ρ u * cos (√s * u)

/-- `W(a) = ∫₀¹ (1-t)³ cos(at) dt`. -/
def W (a : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * cos (a * t)

lemma cos1 (x : ℝ) : ‖cos x‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
lemma sin1 (x : ℝ) : ‖sin x‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_sin_le_one _

lemma cos_int {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (x : ℝ) :
    IntegrableOn (fun u => f u * cos (x * u)) (Ioi 0) :=
  Integrable.mul_bdd (c := 1) hf (by fun_prop : Continuous fun u => cos (x * u)).aestronglyMeasurable
    (ae_of_all _ fun u => by exact cos1 _)

lemma cos_cont {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Continuous fun x => ∫ u in Ioi 0, f u * cos (x * u) := by
  refine continuous_of_dominated (bound := fun u => ‖f u‖)
    (fun x => (cos_int hf x).aestronglyMeasurable) (fun x => ae_of_all _ fun u => ?_) hf.norm
    (ae_of_all _ fun u => by fun_prop)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (cos1 _)

/-- Riemann–Lebesgue for the cosine transform on the half line. -/
lemma cos_lim {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun x => ∫ u in Ioi 0, f u * cos (x * u)) atTop (𝓝 0) := by
  set F : ℝ → ℂ := (Ioi 0).indicator fun u => (f u : ℂ) with hF
  have iF : Integrable F := by
    rw [hF, integrable_indicator_iff measurableSet_Ioi]
    exact hf.ofReal
  have a := (Real.tendsto_integral_exp_smul_cocompact F).comp
    ((tendsto_id.atTop_div_const (show (0 : ℝ) < 2 * π by positivity)).mono_right
      atTop_le_cocompact)
  have b := (Complex.continuous_re.tendsto 0).comp a
  rw [Complex.zero_re] at b
  refine b.congr fun x => ?_
  simp only [Function.comp_apply, id_eq]
  have i : Integrable fun v => Real.fourierChar (-(v * (x / (2 * π)))) • F v := by
    refine (Integrable.norm iF).mono' ?_ (ae_of_all _ fun v => by rw [Circle.norm_smul])
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul iF.aestronglyMeasurable
  have c := integral_re i
  simp only [RCLike.re_to_complex] at c
  rw [← c, ← MeasureTheory.integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases h : v ∈ Ioi (0 : ℝ)
  · have e : 2 * π * -(v * (x / (2 * π))) = -(x * v) := by field_simp
    simp only [hF, indicator_of_mem h, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, e]
    rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, cos_neg, mul_comm]
  · simp only [hF, indicator_of_notMem h, smul_zero, Complex.zero_re]

lemma cos_deriv {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hm : IntegrableOn (fun u => u * f u) (Ioi 0)) (x : ℝ) :
    HasDerivAt (fun x => ∫ u in Ioi 0, f u * cos (x * u))
      (-∫ u in Ioi 0, u * f u * sin (x * u)) x := by
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun x u => f u * cos (x * u)) (F' := fun x u => -(u * f u * sin (x * u)))
    (x₀ := x) (s := univ) (bound := fun u => ‖u * f u‖) univ_mem
    (Eventually.of_forall fun x => (cos_int hf x).aestronglyMeasurable) (cos_int hf x)
    (hm.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun u => sin (x * u)).aestronglyMeasurable).neg
    (ae_of_all _ fun u y _ => by
      rw [norm_neg, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (sin1 _))
    hm.norm (ae_of_all _ fun u y _ => by
      have h := (((hasDerivAt_id y).mul_const u).cos).const_mul (f u)
      refine h.congr_deriv ?_
      simp only [id_eq]; ring)).2
  rwa [MeasureTheory.integral_neg] at d

/-! ### (1) The cutoff regulator is a `Regulator` and vanishes at `0+` -/

theorem cutoff_regulator {ρ : ℝ → ℝ} (h : Profile ρ) :
    Regulator (gc ρ) ∧ Tendsto (gc ρ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hρ, mass, hm, h', hd, hi⟩ := h
  have cont : Continuous (gc ρ) :=
    continuous_const.sub ((cos_cont hρ).comp continuous_sqrt)
  have zero : gc ρ 0 = 0 := by simp [gc, mass]
  refine ⟨?_, ?_⟩
  swap
  · have t := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero] at t
  refine regulator_of_deriv cont.measurable ⟨1 + ∫ u in Ioi 0, ‖ρ u‖, fun s _ => ?_⟩ ?_ (S := 1)
    (fun s hs => ?_) ?_
  · have b : ‖∫ u in Ioi 0, ρ u * cos (√s * u)‖ ≤ ∫ u in Ioi 0, ‖ρ u‖ :=
      norm_integral_le_of_norm_le hρ.norm (ae_of_all _ fun u => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (cos1 _))
    rw [Real.norm_eq_abs] at b
    unfold gc
    refine (abs_sub _ _).trans ?_
    rw [abs_one]; exact add_le_add le_rfl b
  · have := ((cos_lim hρ).comp tendsto_sqrt_atTop).const_sub 1
    rwa [sub_zero] at this
  · have s0 : s ≠ 0 := by linarith
    exact (((cos_deriv hρ hm _).comp s (hasDerivAt_sqrt s0)).const_sub 1).differentiableAt
  · have l := ((cos_lim hi).comp tendsto_sqrt_atTop).const_mul (1 / 2)
    rw [mul_zero] at l
    refine l.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s s0
    have x0 : 0 < √s := sqrt_pos.2 s0
    have D : HasDerivAt (gc ρ)
        (-((-∫ u in Ioi 0, u * ρ u * sin (√s * u)) * (1 / (2 * √s)))) s :=
      ((cos_deriv hρ hm _).comp s (hasDerivAt_sqrt s0.ne')).const_sub 1
    have h0 : Tendsto (fun u => u * ρ u) atTop (𝓝 0) :=
      tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
        (fun u hu => hd u (Ioi_subset_Ici_self hu)) hi hm
    have i1 : IntegrableOn (fun u => u * ρ u * sin (√s * u)) (Ioi 0) :=
      Integrable.mul_bdd (c := 1) hm
        (by fun_prop : Continuous fun u => sin (√s * u)).aestronglyMeasurable
        (ae_of_all _ fun u => by exact sin1 _)
    have i2 := cos_int hi (√s)
    have part : (∫ u in Ioi 0, (u * ρ u * sin (√s * u) - h' u * cos (√s * u) / √s))
        = 0 - -(0 * ρ 0 * cos (√s * 0) / √s) := by
      refine integral_Ioi_of_hasDerivAt_of_tendsto'
        (f := fun u => -(u * ρ u * cos (√s * u) / √s)) (fun u hu => ?_)
        (i1.sub (i2.div_const _)) ?_
      · have c : HasDerivAt (fun u => cos (√s * u)) (-sin (√s * u) * √s) u := by
          simpa using ((hasDerivAt_id u).const_mul (√s)).cos
        refine (((hd u hu).mul c).div_const (√s)).neg.congr_deriv ?_
        field_simp
        ring
      · have z : Tendsto (fun u => u * ρ u * cos (√s * u)) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun u => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h0)
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (cos1 _)
        have := (z.div_const (√s)).neg
        rwa [zero_div, neg_zero] at this
    rw [MeasureTheory.integral_sub i1 (i2.div_const _), MeasureTheory.integral_div, zero_mul,
      zero_mul, zero_div, neg_zero, sub_zero, sub_eq_zero] at part
    simp only [Function.comp_apply]
    rw [D.deriv, part]
    field_simp
    rw [sq_sqrt s0.le, mul_comm]

/-! ### (2) The formula for `Phi`, the bounds and the limit points -/

lemma W_bounds (a : ℝ) : 0 ≤ W a ∧ W a ≤ 1 / 4 := by
  have i : Continuous fun t : ℝ => (1 - t) ^ 3 * cos (a * t) := by fun_prop
  have i3 : Continuous fun t : ℝ => (1 - t) ^ 3 := by fun_prop
  have up : W a ≤ 1 / 4 := by
    have := intervalIntegral.integral_mono_on zero_le_one (i.intervalIntegrable (μ := volume) 0 1)
      (i3.intervalIntegrable 0 1) fun t ht =>
        mul_le_of_le_one_right (pow_nonneg (by linarith [ht.2]) 3) (cos_le_one _)
    rwa [R3.E3L.Ray.cube] at this
  refine ⟨?_, up⟩
  rcases eq_or_ne a 0 with rfl | a0
  · simp [W, R3.E3L.Ray.cube]
  set H := fun t : ℝ => (1 - t) ^ 3 * sin (a * t) / a - 3 * (1 - t) ^ 2 * cos (a * t) / a ^ 2
    - 6 * (1 - t) * sin (a * t) / a ^ 3 + 6 * cos (a * t) / a ^ 4 with hH
  have der : ∀ t : ℝ, HasDerivAt H ((1 - t) ^ 3 * cos (a * t)) t := by
    intro t
    have s : HasDerivAt (fun t => sin (a * t)) (cos (a * t) * a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).sin
    have c : HasDerivAt (fun t => cos (a * t)) (-sin (a * t) * a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).cos
    have l : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
    have d := ((((((l.pow 3).mul s).div_const a).sub
      ((((l.pow 2).const_mul 3).mul c).div_const (a ^ 2))).sub
      (((l.const_mul 6).mul s).div_const (a ^ 3))).add ((c.const_mul 6).div_const (a ^ 4)))
    refine d.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have v : W a = 3 / a ^ 2 - 6 * (1 - cos a) / a ^ 4 := by
    unfold W
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => der t) (i.intervalIntegrable _ _), hH]
    simp only [mul_one, mul_zero, sub_self, sub_zero, cos_zero, sin_zero]
    ring
  have k := one_sub_sq_div_two_le_cos (x := a)
  have a2 : 0 < a ^ 2 := by positivity
  have e : 3 / a ^ 2 - 6 * (1 - cos a) / a ^ 4 = (3 * a ^ 2 - 6 * (1 - cos a)) / a ^ 4 := by
    field_simp
  rw [v, e]
  exact div_nonneg (by linarith) (by positivity)

lemma W_cont : Continuous W :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun a t => (1 - t) ^ 3 * cos (a * t))
    (by
      show Continuous fun p : ℝ × ℝ => (1 - p.2) ^ 3 * cos (p.1 * p.2)
      fun_prop) 0 1

theorem cutoff_formula {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ (Ioi 0)) (mass : (∫ u in Ioi 0, ρ u) = 1)
    {c : ℝ} (c0 : 0 ≤ c) :
    Phi (gc ρ) c = 1 / 36 + 1 / 6 * ∫ u in Ioi 0, ρ u * W (c * u) := by
  have e : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - gc ρ (c ^ 2 * t ^ 2)))
      = ∫ t in (0 : ℝ)..1, ∫ u in Ioi 0, (1 - t) ^ 3 * (ρ u * cos (c * t * u)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have q : √(c ^ 2 * t ^ 2) = c * t := by rw [← mul_pow, sqrt_sq (mul_nonneg c0 ht.1)]
    simp only [gc, q, sub_sub_cancel]
    rw [MeasureTheory.integral_const_mul]
  have int : Integrable (Function.uncurry fun t u : ℝ => (1 - t) ^ 3 * (ρ u * cos (c * t * u)))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod hρ.norm) ?_ ?_
    · have a : Continuous fun p : ℝ × ℝ => (1 - p.1) ^ 3 := by fun_prop
      have b : Continuous fun p : ℝ × ℝ => cos (c * p.1 * p.2) := by fun_prop
      exact a.aestronglyMeasurable.mul
        ((hρ.aestronglyMeasurable.comp_snd).mul b.aestronglyMeasurable)
    · rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioi)).2
        (ae_of_all _ fun p hp => ?_)
      have t1 := hp.1.1
      have t2 := hp.1.2
      have h0 : 0 ≤ (1 - p.1) ^ 3 := pow_nonneg (by linarith) 3
      have h1 : (1 - p.1) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      simp only [Function.uncurry, one_mul]
      rw [norm_mul, norm_mul, Real.norm_eq_abs ((1 - p.1) ^ 3), abs_of_nonneg h0]
      refine (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1).trans ?_
      exact mul_le_of_le_one_right (norm_nonneg _)
        (cos1 _)
  have s : (∫ t in (0 : ℝ)..1, ∫ u in Ioi 0, (1 - t) ^ 3 * (ρ u * cos (c * t * u)))
      = ∫ u in Ioi 0, ρ u * W (c * u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_integral_swap int]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [W]
    rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [show c * t * u = c * u * t by ring]
    ring
  rw [Phi_def, e, s]

/-- **Bounds and end limits** for a decreasing cutoff. -/
theorem cutoff_bounds {ρ : ℝ → ℝ} (h : Profile ρ) (pos : ∀ u, 0 < u → 0 ≤ ρ u) {c : ℝ}
    (c0 : 0 ≤ c) : 1 / 36 ≤ Phi (gc ρ) c ∧ Phi (gc ρ) c ≤ 5 / 72 := by
  obtain ⟨hρ, mass, -⟩ := h
  have i : IntegrableOn (fun u => ρ u * W (c * u)) (Ioi 0) :=
    Integrable.mul_bdd (c := 1 / 4) hρ
      (W_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (W_bounds _).1]; exact (W_bounds _).2)
  have l : 0 ≤ ∫ u in Ioi 0, ρ u * W (c * u) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (pos u hu) (W_bounds _).1
  have r : (∫ u in Ioi 0, ρ u * W (c * u)) ≤ ∫ u in Ioi 0, ρ u * (1 / 4) :=
    setIntegral_mono_on i (hρ.mul_const _) measurableSet_Ioi fun u hu =>
      mul_le_mul_of_nonneg_left (W_bounds _).2 (pos u hu)
  rw [MeasureTheory.integral_mul_const, mass] at r
  rw [cutoff_formula hρ mass c0]
  constructor <;> linarith

theorem cutoff_ends {ρ : ℝ → ℝ} (h : Profile ρ) :
    Tendsto (Phi (gc ρ)) atTop (𝓝 (1 / 36)) ∧ Tendsto (Phi (gc ρ)) (𝓝[>] 0) (𝓝 (5 / 72)) := by
  obtain ⟨r, z⟩ := cutoff_regulator h
  have b := near_end r z
  rw [show (1 : ℝ) / 36 + (1 - 0) / 24 = 5 / 72 by norm_num] at b
  exact ⟨(far_end r).1, b⟩

/-- **The limit points** of `K` at the origin are exactly `[1/36, 5/72]`, those of `12 - 72 K`
(`= 81 ν`) exactly `[7, 10]`, for every decreasing cutoff of the class. -/
theorem cutoff_limit_points {ρ : ℝ → ℝ} (h : Profile ρ) (pos : ∀ u, 0 < u → 0 ≤ ρ u) :
    (∀ x, LimitPoint (gc ρ) x ↔ 1 / 36 ≤ x ∧ x ≤ 5 / 72) ∧
      ∀ y, (∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k m : ℝ, 0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧
          |12 - 72 * K (gc ρ) k m - y| < ε) ↔ 7 ≤ y ∧ y ≤ 10 := by
  obtain ⟨r, z⟩ := cutoff_regulator h
  obtain ⟨a, b, cv⟩ := interval r z
  rw [show (5 : ℝ) / 72 - 0 / 24 = 5 / 72 by norm_num] at b
  have A : ∀ x, LimitPoint (gc ρ) x ↔ 1 / 36 ≤ x ∧ x ≤ 5 / 72 := by
    intro x
    refine ⟨fun hx => ?_, fun hx => cv _ x _ a b hx.1 hx.2⟩
    rw [limit_points r] at hx
    refine closure_minimal ?_ isClosed_Icc hx
    rintro _ ⟨c, c0, rfl⟩
    exact cutoff_bounds h pos (le_of_lt c0)
  refine ⟨A, fun y => ?_⟩
  have e : (∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k m : ℝ, 0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧
      |12 - 72 * K (gc ρ) k m - y| < ε) ↔ LimitPoint (gc ρ) ((12 - y) / 72) := by
    have q : ∀ k m, |12 - 72 * K (gc ρ) k m - y| = 72 * |K (gc ρ) k m - (12 - y) / 72| := by
      intro k m
      rw [show 12 - 72 * K (gc ρ) k m - y = -(72 * (K (gc ρ) k m - (12 - y) / 72)) by ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 72)]
    constructor
    · intro hy ε ε0 δ δ0
      obtain ⟨k, m, k0, kd, m0, md, v⟩ := hy (72 * ε) (by positivity) δ δ0
      rw [q] at v
      exact ⟨k, m, k0, kd, m0, md, by linarith⟩
    · intro hy ε ε0 δ δ0
      obtain ⟨k, m, k0, kd, m0, md, v⟩ := hy (ε / 72) (by positivity) δ δ0
      refine ⟨k, m, k0, kd, m0, md, ?_⟩
      rw [q]; linarith
  rw [e, A]
  constructor <;> intro hy <;> constructor <;> linarith [hy.1, hy.2]

/-! ### The quartic profile `χ(s) = exp(-s⁴)` -/

def rho4 (u : ℝ) : ℝ := 4 * u ^ 3 * exp (-u ^ 4)

lemma mon_int (n : ℕ) : IntegrableOn (fun u : ℝ => u ^ n * exp (-u ^ 4)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_rpow (p := 4) (s := n)
    (lt_of_lt_of_le (by norm_num) n.cast_nonneg) (by norm_num)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [rpow_natCast, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num]

lemma exp4_der (u : ℝ) : HasDerivAt (fun u : ℝ => -exp (-u ^ 4)) (rho4 u) u := by
  have h := ((hasDerivAt_pow 4 u).neg).exp.neg
  refine h.congr_deriv ?_
  simp only [rho4, Pi.neg_apply]; push_cast; ring

lemma exp4_lim : Tendsto (fun u : ℝ => -exp (-u ^ 4)) atTop (𝓝 0) := by
  have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop (α := ℝ) four_ne_zero)).neg
  rwa [neg_zero] at this

theorem quartic_profile : Profile rho4 ∧ ∀ u, 0 < u → 0 ≤ rho4 u := by
  have pos : ∀ u, 0 < u → 0 ≤ rho4 u := fun u hu => by unfold rho4; positivity
  have m : ∀ (n : ℕ) (a : ℝ), IntegrableOn (fun u : ℝ => a * (u ^ n * exp (-u ^ 4))) (Ioi 0) :=
    fun n a => (mon_int n).const_mul a
  have i0 : IntegrableOn rho4 (Ioi 0) :=
    (m 3 4).congr_fun (fun u _ => by unfold rho4; ring) measurableSet_Ioi
  have mass : (∫ u in Ioi 0, rho4 u) = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => exp4_der u) i0 exp4_lim]
    norm_num
  have i1 : IntegrableOn (fun u => u * rho4 u) (Ioi 0) :=
    (m 4 4).congr_fun (fun u _ => by unfold rho4; ring) measurableSet_Ioi
  refine ⟨⟨i0, mass, i1, fun u => 16 * (u ^ 3 * exp (-u ^ 4)) - 16 * (u ^ 7 * exp (-u ^ 4)),
    fun u _ => ?_, (m 3 16).sub (m 7 16)⟩, pos⟩
  have h := (hasDerivAt_id u).mul (((hasDerivAt_pow 3 u).const_mul 4).mul ((hasDerivAt_pow 4 u).neg.exp))
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.mul_apply, Pi.neg_apply]
  push_cast; ring

/-- The quartic regulator exceeds `1` at `s = 9`: it is not between `0` and `1`. -/
theorem quartic_above_one : 1 < gc rho4 9 := by
  have i0 := quartic_profile.1.1
  have s : √(9 : ℝ) = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have ic := cos_int i0 3
  have I : ∀ a b : ℝ, a ≤ b →
      (∫ u in a..b, rho4 u) = exp (-a ^ 4) - exp (-b ^ 4) := fun a b _ => by
    have c : Continuous rho4 := by unfold rho4; fun_prop
    rw [integral_eq_sub_of_hasDerivAt (fun u _ => exp4_der u) (c.intervalIntegrable _ _)]
    ring
  have cc : Continuous fun u => rho4 u * cos (3 * u) := by unfold rho4; fun_prop
  have cr : Continuous rho4 := by unfold rho4; fun_prop
  -- split at 7/10 and 27/20
  have sp : (∫ u in Ioi 0, rho4 u * cos (3 * u))
      = (∫ u in (0 : ℝ)..(7 / 10), rho4 u * cos (3 * u))
        + (∫ u in (7 / 10 : ℝ)..(27 / 20), rho4 u * cos (3 * u))
        + ∫ u in Ioi (27 / 20 : ℝ), rho4 u * cos (3 * u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (cc.intervalIntegrable _ _)
      (cc.intervalIntegrable _ _), intervalIntegral.integral_interval_add_Ioi ic
      (ic.mono_set (Ioi_subset_Ioi (by norm_num)))]
  have b1 : (∫ u in (0 : ℝ)..(7 / 10), rho4 u * cos (3 * u))
      ≤ ∫ u in (0 : ℝ)..(7 / 10), rho4 u := by
    refine intervalIntegral.integral_mono_on (by norm_num) (cc.intervalIntegrable _ _)
      (cr.intervalIntegrable _ _) fun u hu => ?_
    have : 0 ≤ rho4 u := by
      have := hu.1; unfold rho4; positivity
    exact mul_le_of_le_one_right this (cos_le_one _)
  have b2 : (∫ u in (7 / 10 : ℝ)..(27 / 20), rho4 u * cos (3 * u))
      ≤ ∫ u in (7 / 10 : ℝ)..(27 / 20), rho4 u * (-(1 / 2)) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (cc.intervalIntegrable _ _)
      ((cr.mul continuous_const).intervalIntegrable _ _) fun u hu => ?_
    have h0 : 0 ≤ rho4 u := by
      have : 0 ≤ u := le_trans (by norm_num) hu.1
      unfold rho4; positivity
    refine mul_le_mul_of_nonneg_left ?_ h0
    have p1 := pi_gt_d2
    have p2 := pi_lt_d2
    have q : |π - 3 * u| ≤ π / 3 := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
    have k := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (π - 3 * u)) (by linarith [pi_pos]) q
    rw [cos_abs, cos_pi_sub, cos_pi_div_three] at k
    linarith
  have b3 : (∫ u in Ioi (27 / 20 : ℝ), rho4 u * cos (3 * u)) ≤ exp (-(27 / 20) ^ 4) := by
    have i' : IntegrableOn rho4 (Ioi (27 / 20)) := i0.mono_set (Ioi_subset_Ioi (by norm_num))
    have v : (∫ u in Ioi (27 / 20 : ℝ), rho4 u) = exp (-(27 / 20) ^ 4) := by
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => exp4_der u) i' exp4_lim]
      ring
    rw [← v]
    refine setIntegral_mono_on (ic.mono_set (Ioi_subset_Ioi (by norm_num))) i' measurableSet_Ioi
      fun u hu => ?_
    have : 0 ≤ u := le_trans (by norm_num) (le_of_lt hu)
    exact mul_le_of_le_one_right (by unfold rho4; positivity) (cos_le_one _)
  rw [intervalIntegral.integral_mul_const, I _ _ (by norm_num)] at b2
  rw [I _ _ (by norm_num)] at b1
  have E1 : (7599 / 10000 : ℝ) ≤ exp (-(7 / 10) ^ 4) := by
    have := add_one_le_exp (-(7 / 10 : ℝ) ^ 4)
    norm_num at this ⊢; linarith
  have E2 : exp (-(27 / 20 : ℝ) ^ 4) ≤ 1 / 20 := by
    have a : exp (-(27 / 20 : ℝ) ^ 4) ≤ exp (-3) := exp_le_exp.2 (by norm_num)
    have b : (20 : ℝ) ≤ exp 3 := by
      have e := exp_one_gt_d9
      have : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) e.le 3)
    exact a.trans (by rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) b)
  have z : exp (-(0 : ℝ) ^ 4) = 1 := by norm_num
  unfold gc
  rw [s, sp]
  rw [z] at b1
  linarith

/-! ### Witnesses and known values -/

/-- Also the witness for `cutoff_ends`. -/
theorem cutoff_regulator_nonvacuous : ∃ ρ : ℝ → ℝ, Profile ρ := ⟨rho4, quartic_profile.1⟩

theorem cutoff_formula_nonvacuous : ∃ (ρ : ℝ → ℝ) (_ : IntegrableOn ρ (Ioi 0))
    (_ : (∫ u in Ioi 0, ρ u) = 1) (c : ℝ), 0 ≤ c :=
  ⟨rho4, quartic_profile.1.1, quartic_profile.1.2.1, 1, zero_le_one⟩

theorem cutoff_bounds_nonvacuous : ∃ (ρ : ℝ → ℝ) (_ : Profile ρ) (_ : ∀ u, 0 < u → 0 ≤ ρ u)
    (c : ℝ), 0 ≤ c := ⟨rho4, quartic_profile.1, quartic_profile.2, 1, zero_le_one⟩

theorem cutoff_limit_points_nonvacuous : ∃ ρ : ℝ → ℝ, Profile ρ ∧ ∀ u, 0 < u → 0 ≤ ρ u :=
  ⟨rho4, quartic_profile⟩

theorem cutoff_regulator_instance : Regulator (gc rho4) ∧ Tendsto (gc rho4) (𝓝[>] 0) (𝓝 0) :=
  cutoff_regulator quartic_profile.1

/-- At `c = 0` the value is `1/36 + (1/6)(1/4) = 5/72`. -/
theorem cutoff_formula_instance : Phi (gc rho4) 0 = 5 / 72 := by
  rw [cutoff_formula quartic_profile.1.1 quartic_profile.1.2.1 le_rfl]
  have w : W 0 = 1 / 4 := by simp [W, R3.E3L.Ray.cube]
  simp only [zero_mul, w]
  rw [MeasureTheory.integral_mul_const, quartic_profile.1.2.1]
  norm_num

theorem cutoff_bounds_instance : 1 / 36 ≤ Phi (gc rho4) 3 ∧ Phi (gc rho4) 3 ≤ 5 / 72 :=
  cutoff_bounds quartic_profile.1 quartic_profile.2 (by norm_num)

theorem cutoff_ends_instance :
    Tendsto (Phi (gc rho4)) atTop (𝓝 (1 / 36)) ∧ Tendsto (Phi (gc rho4)) (𝓝[>] 0) (𝓝 (5 / 72)) :=
  cutoff_ends quartic_profile.1

theorem cutoff_limit_points_instance : LimitPoint (gc rho4) (1 / 36) ∧ ¬ LimitPoint (gc rho4) 0 := by
  have h := (cutoff_limit_points quartic_profile.1 quartic_profile.2).1
  refine ⟨(h _).2 (by norm_num), fun x => ?_⟩
  have := (h _).1 x
  norm_num at this

end R17.Z17B.Cutoff

open R17.Z17B.Cutoff
#check @cutoff_regulator
#check @cutoff_formula
#check @cutoff_bounds
#check @cutoff_ends
#check @cutoff_limit_points
#check @quartic_profile
#check @quartic_above_one
#print axioms cutoff_regulator
#print axioms cutoff_formula
#print axioms cutoff_bounds
#print axioms cutoff_ends
#print axioms cutoff_limit_points
#print axioms quartic_profile
#print axioms quartic_above_one