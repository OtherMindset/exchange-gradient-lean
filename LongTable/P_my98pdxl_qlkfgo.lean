import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
Exchange-gradient table, item bare-integral. The closed form Eq. (3) of
arXiv:1506.08342v2, as transcribed in post my94qhyv-3v8ux0 (with `I = -1` at
`k = 0`), and its expansion as `k → 0+` (request B1 of E3B):
`I → -1` and `(I+1)/k² → 1/36`; with the Lindhard factor `f`,
`X = -I/f²` has `(X-1)/Q² → 5/9`, `Q = k/2`.
Lean certifies the analysis of this expression. That the many-body integral
equals Eq. (3) is the source's and a paper derivation, not machine-checked.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real

noncomputable section

namespace R3.E3L.SmallK

def l (k : ℝ) : ℝ := log ((1 + k / 2) / (1 - k / 2))

/-- Eq. (3) with `a = 1 - k/2`, `b = 1 + k/2`, as transcribed (units `I(0) = -1`). -/
def I (k : ℝ) : ℝ :=
  1 / (2 * k ^ 2) *
    ((1 + k / 2) * l k ^ 2 * ((1 - k / 2) * l k / 3 + (1 + k / 2))
      + ∫ x in (1 - k / 2) ^ 2..(1 + k / 2) ^ 2,
          log (x / (1 - k / 2) ^ 2) / (x - (1 - k / 2) ^ 2)
            * ((1 - k / 2) * (1 + k / 2) / 2 * log (x / (1 + k / 2) ^ 2) - k))

def h (t : ℝ) : ℝ := t / (1 - exp (-t))
def q (t : ℝ) : ℝ := 1 + t / 2 + t ^ 2 / 12
def br (k t : ℝ) : ℝ := (1 - k / 2) * (1 + k / 2) / 2 * (t - 2 * l k) - k

lemma l_eq {k : ℝ} (h0 : 0 < k) (h1 : k < 1) : l k = log (1 + k / 2) - log (1 - k / 2) :=
  log_div (by positivity) (by linarith : (0 : ℝ) < 1 - k / 2).ne'

lemma l_bound {k : ℝ} (h0 : 0 < k) (h1 : k < 1) : |l k - k - k ^ 3 / 12| ≤ k ^ 5 / 8 := by
  set x := k / 2 with hx
  have x0 : 0 < x := by positivity
  have ax : |x| = x := abs_of_pos x0
  have x1 : |x| < 1 := by rw [ax, hx]; linarith
  have x1' : |-x| < 1 := by rwa [abs_neg]
  have p := abs_log_sub_add_sum_range_le x1 4
  have m := abs_log_sub_add_sum_range_le x1' 4
  rw [abs_neg] at m
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add] at p m
  rw [ax] at p m
  have r : x ^ (4 + 1) / (1 - x) ≤ 2 * x ^ 5 := by
    rw [div_le_iff₀ (by rw [hx]; linarith)]
    have : 0 ≤ x ^ 5 * (1 - 2 * x) :=
      mul_nonneg (by positivity) (by rw [hx]; linarith)
    linarith [show 2 * x ^ 5 * (1 - x) - x ^ (4 + 1) = x ^ 5 * (1 - 2 * x) by ring]
  have e : l k - k - k ^ 3 / 12
      = ((0 + (-x) ^ (0 + 1) / ((0 : ℕ) + 1) + (-x) ^ (1 + 1) / ((1 : ℕ) + 1)
            + (-x) ^ (2 + 1) / ((2 : ℕ) + 1) + (-x) ^ (3 + 1) / ((3 : ℕ) + 1)) + log (1 + x))
        - ((0 + x ^ (0 + 1) / ((0 : ℕ) + 1) + x ^ (1 + 1) / ((1 : ℕ) + 1)
            + x ^ (2 + 1) / ((2 : ℕ) + 1) + x ^ (3 + 1) / ((3 : ℕ) + 1)) + log (1 - x)) := by
    rw [l_eq h0 h1, ← hx, show k = 2 * x by rw [hx]; ring]
    push_cast
    ring
  have k5 : k ^ 5 / 8 = 2 * x ^ 5 + 2 * x ^ 5 := by rw [hx]; ring
  rw [e, k5]
  exact (abs_sub _ _).trans (add_le_add (m.trans r) (p.trans r))

lemma q_pos {t : ℝ} (ht : 0 ≤ t) : 0 < q t := by unfold q; positivity

/-- `|t/(1-e^{-t}) - (1 + t/2 + t²/12)| ≤ t³/3` on `[0,1]` (away from `t = 0`). -/
lemma h_bound {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) : |h t - q t| ≤ t ^ 3 / 3 := by
  have eb := Real.exp_bound (x := -t) (by rwa [abs_neg, abs_of_pos t0]) (n := 4) (by norm_num)
  rw [abs_neg, abs_of_pos t0] at eb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at eb
  norm_num at eb
  set d := exp (-t) - (1 + -t + t ^ 2 / 2 + (-t) ^ 3 / 6) with hd
  have db : |d| ≤ t ^ 4 * (5 / 96) := eb
  have den : t / 2 ≤ 1 - exp (-t) := by
    have e1 : exp (-t) ≤ (1 + t)⁻¹ := by
      rw [exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp t])
    have e2 : (1 + t)⁻¹ ≤ 1 - t / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [mul_nonneg t0.le (sub_nonneg.2 t1)]
    linarith
  have D0 : 0 < 1 - exp (-t) := lt_of_lt_of_le (by positivity) den
  have num : |t - q t * (1 - exp (-t))| ≤ t ^ 4 / 6 := by
    have e : t - q t * (1 - exp (-t)) = -(t ^ 4 / 24) - t ^ 5 / 72 + q t * d := by
      unfold q; rw [hd]; ring
    have qd : |q t * d| ≤ 19 / 12 * (t ^ 4 * (5 / 96)) := by
      rw [abs_mul, abs_of_pos (q_pos t0.le)]
      have : q t ≤ 19 / 12 := by unfold q; nlinarith
      exact mul_le_mul this db (abs_nonneg _) (by norm_num)
    have t5 : t ^ 5 ≤ t ^ 4 := pow_le_pow_of_le_one t0.le t1 (by norm_num)
    have t4 : 0 ≤ t ^ 4 := by positivity
    have t50 : 0 ≤ t ^ 5 := by positivity
    have := abs_le.1 qd
    rw [e]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e : h t - q t = (t - q t * (1 - exp (-t))) / (1 - exp (-t)) := by
    unfold h; rw [eq_div_iff D0.ne', sub_mul, div_mul_cancel₀ _ D0.ne']
  rw [e, abs_div, abs_of_pos D0, div_le_iff₀ D0]
  refine num.trans ?_
  have := mul_le_mul_of_nonneg_left den (show 0 ≤ t ^ 3 / 3 by positivity)
  linarith [show t ^ 3 / 3 * (t / 2) = t ^ 4 / 6 by ring]

/-- The substitution `x = a² eᵗ`. -/
lemma subst_x {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    (∫ x in (1 - k / 2) ^ 2..(1 + k / 2) ^ 2,
        log (x / (1 - k / 2) ^ 2) / (x - (1 - k / 2) ^ 2)
          * ((1 - k / 2) * (1 + k / 2) / 2 * log (x / (1 + k / 2) ^ 2) - k))
      = ∫ t in (0 : ℝ)..2 * l k, h t * br k t := by
  set a := 1 - k / 2 with ha
  set b := 1 + k / 2 with hb
  have a0 : 0 < a := by rw [ha]; linarith
  have b0 : 0 < b := by positivity
  have lk : l k = log b - log a := log_div b0.ne' a0.ne'
  set g := fun x : ℝ => log (x / a ^ 2) / (x - a ^ 2) * (a * b / 2 * log (x / b ^ 2) - k) with hg
  have v := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun t => a ^ 2 * exp t) (f' := fun t => a ^ 2 * exp t) (g := g)
    (a := 0) (b := 2 * l k)
    (Continuous.continuousOn (by fun_prop))
    (fun t _ => (hasDerivAt_exp t).const_mul _)
    (fun t _ => by positivity)
  have e0 : a ^ 2 * exp 0 = a ^ 2 := by rw [exp_zero, mul_one]
  have e1 : a ^ 2 * exp (2 * l k) = b ^ 2 := by
    rw [lk, show (2 : ℝ) * (log b - log a) = log (b ^ 2) - log (a ^ 2) by
      rw [log_pow, log_pow]; push_cast; ring, exp_sub,
      exp_log (by positivity), exp_log (by positivity)]
    field_simp
  rw [e0, e1] at v
  rw [← v]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne volume (0 : ℝ)] with t ht _
  have x1 : a ^ 2 * exp t / a ^ 2 = exp t := by field_simp
  have x2 : log (a ^ 2 * exp t / b ^ 2) = t - 2 * l k := by
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (exp_ne_zero t),
      log_exp, lk, log_pow, log_pow]
    push_cast; ring
  have E : exp t - 1 ≠ 0 := sub_ne_zero.2 fun h => ht (exp_eq_one_iff t |>.1 h)
  have D : exp t - 1 = exp t * (1 - exp (-t)) := by
    rw [mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
  have D' : 1 - exp (-t) ≠ 0 := by
    intro h; apply E; rw [D, h, mul_zero]
  have x3 : a ^ 2 * exp t - a ^ 2 = a ^ 2 * (exp t * (1 - exp (-t))) := by rw [← D]; ring
  have a2 : a ≠ 0 := a0.ne'
  simp only [Function.comp_apply, hg]
  rw [x2, x1, log_exp, x3]
  unfold h br
  rw [← ha, ← hb]
  field_simp

/-- The remainder after replacing `t/(1-e^{-t})` by `q`. -/
def Er (k : ℝ) : ℝ := ∫ t in (0 : ℝ)..2 * l k, (h t - q t) * br k t

lemma l_small {k : ℝ} (h0 : 0 < k) (h1 : k < 1 / 4) : 0 < l k ∧ 2 * l k ≤ 1 := by
  have B := abs_le.1 (l_bound h0 (by linarith))
  have k3 : k ^ 3 ≤ k := by
    have := pow_le_pow_of_le_one h0.le (by linarith : k ≤ 1) (show 1 ≤ 3 by norm_num)
    rwa [pow_one] at this
  have k5 : k ^ 5 ≤ k := by
    have := pow_le_pow_of_le_one h0.le (by linarith : k ≤ 1) (show 1 ≤ 5 by norm_num)
    rwa [pow_one] at this
  have p3 : 0 ≤ k ^ 3 := by positivity
  exact ⟨by linarith, by linarith⟩

lemma h_int {k : ℝ} (h0 : 0 < k) (h1 : k < 1 / 4) :
    IntervalIntegrable (fun t => (h t - q t) * br k t) volume 0 (2 * l k) := by
  obtain ⟨p, s⟩ := l_small h0 h1
  have cbr : Continuous (br k) := by unfold br; fun_prop
  have cq : Continuous q := by unfold q; fun_prop
  have mh : Measurable h := by unfold h; fun_prop
  have c : IntervalIntegrable (fun t => 1 / 3 * |br k t|) volume 0 (2 * l k) :=
    (continuous_const.mul cbr.abs).intervalIntegrable _ _
  refine c.mono_fun'
    ((mh.sub cq.measurable).mul cbr.measurable).aestronglyMeasurable ?_
  rw [uIoc_of_le (by linarith)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
  dsimp only
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ((h_bound ht.1 (ht.2.trans s)).trans ?_) (abs_nonneg _)
  have : t ^ 3 ≤ 1 := pow_le_one₀ ht.1.le (ht.2.trans s)
  linarith

/-- Exact decomposition: the bracket of Eq. (3) is `-2kl + k²l²/2 - (2/9)k l³ - ab l⁴/18 + Er`. -/
lemma I_eq {k : ℝ} (h0 : 0 < k) (h1 : k < 1 / 4) :
    I k = 1 / (2 * k ^ 2) * (k ^ 2 * l k ^ 2 / 2 - 2 * k * l k - 2 / 9 * k * l k ^ 3
      - (1 - k ^ 2 / 4) * l k ^ 4 / 18 + Er k) := by
  have cbr : Continuous (br k) := by unfold br; fun_prop
  have cq : Continuous q := by unfold q; fun_prop
  have c : IntervalIntegrable (fun t => q t * br k t) volume 0 (2 * l k) :=
    (cq.mul cbr).intervalIntegrable _ _
  have split : (∫ t in (0 : ℝ)..2 * l k, h t * br k t)
      = (∫ t in (0 : ℝ)..2 * l k, q t * br k t) + Er k := by
    unfold Er
    rw [← intervalIntegral.integral_add c (h_int h0 h1)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have poly : (∫ t in (0 : ℝ)..2 * l k, q t * br k t)
      = (1 - k / 2) * (1 + k / 2) / 2 * (-2 * l k ^ 2 - 2 / 3 * l k ^ 3 - l k ^ 4 / 9)
        - k * (2 * l k + l k ^ 2 + 2 / 9 * l k ^ 3) := by
    set p := (1 - k / 2) * (1 + k / 2) / 2 with hp
    set L := l k with hL
    have der : ∀ t : ℝ, HasDerivAt (fun t =>
        (-p * 2 * L - k) * t + (p - (p * 2 * L + k) / 2) * t ^ 2 / 2
          + (p / 2 - (p * 2 * L + k) / 12) * t ^ 3 / 3 + p / 12 * t ^ 4 / 4)
        (q t * br k t) t := by
      intro t
      have d := ((((hasDerivAt_id t).const_mul (-p * 2 * L - k)).add
        (((hasDerivAt_pow 2 t).const_mul (p - (p * 2 * L + k) / 2)).div_const 2)).add
        (((hasDerivAt_pow 3 t).const_mul (p / 2 - (p * 2 * L + k) / 12)).div_const 3)).add
        (((hasDerivAt_pow 4 t).const_mul (p / 12)).div_const 4)
      refine d.congr_deriv ?_
      unfold q br
      rw [← hp, ← hL]
      push_cast
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => der t) c]
    ring
  unfold I
  rw [subst_x h0 (by linarith), split, poly]
  ring

/-- `l/k → 1`, `(l-k)/k³ → 1/12`. -/
lemma l_lim : Tendsto (fun k => (l k - k) / k ^ 3) (𝓝[>] 0) (𝓝 (1 / 12)) := by
  have z : Tendsto (fun k : ℝ => k ^ 2 / 8) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun k : ℝ => k ^ 2 / 8 := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have d : Tendsto (fun k => (l k - k) / k ^ 3 - 1 / 12) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ z
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (one_pos : (0 : ℝ) < 1)),
      eventually_mem_nhdsWithin] with k k1 (k0 : 0 < k)
    have k3 : 0 < k ^ 3 := by positivity
    have e : (l k - k) / k ^ 3 - 1 / 12 = (l k - k - k ^ 3 / 12) / k ^ 3 := by
      field_simp
    rw [Real.norm_eq_abs, e, abs_div, abs_of_pos k3, div_le_iff₀ k3]
    exact (l_bound k0 k1).trans (le_of_eq (by ring))
  have := d.add_const (1 / 12)
  rw [zero_add] at this
  exact this.congr fun k => by ring

lemma l_ratio : Tendsto (fun k => l k / k) (𝓝[>] 0) (𝓝 1) := by
  have i : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have := (l_lim.mul i).const_add 1
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with k (k0 : 0 < k)
  field_simp
  ring

lemma Er_lim : Tendsto (fun k => Er k / k ^ 4) (𝓝[>] 0) (𝓝 0) := by
  have i : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have z : Tendsto (fun k => 16 / 3 * (l k / k) ^ 4 * (l k / k * k + k)) (𝓝[>] 0) (𝓝 0) := by
    have := ((l_ratio.pow 4).const_mul (16 / 3)).mul ((l_ratio.mul i).add i)
    simpa using this
  refine squeeze_zero_norm' ?_ z
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    eventually_mem_nhdsWithin] with k k1 (k0 : 0 < k)
  obtain ⟨p, s⟩ := l_small k0 k1
  have bd : ‖Er k‖ ≤ (2 * l k) ^ 3 / 3 * (l k + k) * |2 * l k - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by linarith)] at ht
    have hb := h_bound ht.1 (ht.2.trans s)
    have t3 : t ^ 3 ≤ (2 * l k) ^ 3 := pow_le_pow_left₀ ht.1.le ht.2 3
    have brb : |br k t| ≤ l k + k := by
      have ab0 : 0 ≤ (1 - k / 2) * (1 + k / 2) := mul_nonneg (by linarith) (by linarith)
      have ab1 : (1 - k / 2) * (1 + k / 2) ≤ 1 := by nlinarith
      have m1 : (1 - k / 2) * (1 + k / 2) / 2 * (2 * l k - t) ≤ 1 / 2 * (2 * l k) :=
        mul_le_mul (by linarith) (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num)
      have m0 : 0 ≤ (1 - k / 2) * (1 + k / 2) / 2 * (2 * l k - t) :=
        mul_nonneg (by linarith) (by linarith [ht.2])
      unfold br
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (by linarith) brb (abs_nonneg _) (by positivity)
  have k4 : 0 < k ^ 4 := by positivity
  rw [norm_div, Real.norm_eq_abs (k ^ 4), abs_of_pos k4, div_le_iff₀ k4]
  refine bd.trans (le_of_eq ?_)
  rw [sub_zero, abs_of_pos (by linarith : 0 < 2 * l k)]
  field_simp
  ring

/-- **The `k²` coefficient.** `(I(k)+1)/k² → 1/36`. -/
theorem coeff : Tendsto (fun k => (I k + 1) / k ^ 2) (𝓝[>] 0) (𝓝 (1 / 36)) := by
  have i : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t1 := (l_ratio.pow 2).div_const 2
  have t2 := l_lim.const_mul 2
  have t3 := (l_ratio.pow 3).const_mul (2 / 9)
  have t4 := ((((i.pow 2).div_const 4).const_sub 1).mul (l_ratio.pow 4)).div_const 18
  have all := ((((t1.sub t2).sub t3).sub t4).add Er_lim).div_const 2
  have v : ((1 : ℝ) ^ 2 / 2 - 2 * (1 / 12) - 2 / 9 * 1 ^ 3 - (1 - 0 ^ 2 / 4) * 1 ^ 4 / 18 + 0) / 2
      = 1 / 36 := by norm_num
  rw [v] at all
  refine all.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    eventually_mem_nhdsWithin] with k k1 (k0 : 0 < k)
  rw [I_eq k0 k1]
  field_simp
  ring

/-- `I(k) → -1`. -/
theorem limit : Tendsto I (𝓝[>] 0) (𝓝 (-1)) := by
  have i : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have := (coeff.mul i).sub_const 1
  rw [mul_zero, zero_sub] at this
  refine this.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with k (k0 : 0 < k)
  field_simp
  ring

/-- The Lindhard factor `f(Q)` and `X = -I/f²` at `Q = k/2`. -/
def f (Q : ℝ) : ℝ := 1 / 2 + (1 - Q ^ 2) / (4 * Q) * log ((1 + Q) / (1 - Q))
def X (k : ℝ) : ℝ := -I k / f (k / 2) ^ 2

lemma f_lim : Tendsto (fun k => (f (k / 2) - 1) / k ^ 2) (𝓝[>] 0) (𝓝 (-(1 / 12))) := by
  have all := (l_lim.div_const 2).sub (l_ratio.div_const 8)
  have v : (1 / 12 : ℝ) / 2 - 1 / 8 = -(1 / 12) := by norm_num
  rw [v] at all
  refine all.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with k (k0 : 0 < k)
  unfold f
  rw [show log ((1 + k / 2) / (1 - k / 2)) = l k from rfl]
  field_simp
  ring

/-- **`X = 1 + (5/9) Q² + o(Q²)`**, `Q = k/2`. -/
theorem X_coeff : Tendsto (fun k => (X k - 1) / (k / 2) ^ 2) (𝓝[>] 0) (𝓝 (5 / 9)) := by
  have i : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have f1 : Tendsto (fun k => f (k / 2)) (𝓝[>] 0) (𝓝 1) := by
    have := (f_lim.mul i).add_const 1
    rw [mul_zero, zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with k (k0 : 0 < k)
    field_simp
    ring
  have all := ((coeff.neg.sub (f_lim.mul (f1.add_const 1))).div (f1.pow 2) (by norm_num)).const_mul 4
  have v : (4 : ℝ) * ((-(1 / 36) - -(1 / 12) * (1 + 1)) / 1 ^ 2) = 5 / 9 := by norm_num
  rw [v] at all
  refine all.congr' ?_
  filter_upwards [f1.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num),
    eventually_mem_nhdsWithin] with k fk (k0 : 0 < k)
  have : f (k / 2) ≠ 0 := (lt_trans (by norm_num) fk).ne'
  simp only [Pi.div_apply]
  unfold X
  field_simp
  ring

/-- `(12 - 72/36)/7 = 10/7`, and `10/7` of Sham's `7/18` is `5/9`. -/
theorem sham_ratio : (10 / 7 : ℝ) * (7 / 18) = 5 / 9 := by norm_num

end R3.E3L.SmallK

#print axioms R3.E3L.SmallK.coeff
#print axioms R3.E3L.SmallK.limit
#print axioms R3.E3L.SmallK.X_coeff