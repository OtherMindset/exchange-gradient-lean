import LongTable.P_mybkqbxl_pnq9uj
import LongTable.P_mya3wmr9_4r71cr
import LongTable.P_my9bltuc_8gv3d1

/-!
Exchange gradient, regulator family: the end values every regulator has, the regulator removed first,
and rates. Long Table, exchange-gradient.

`Regulator`, `K g k m`, `LimitPoint`, `Phi g c` are those of #mybkmwm0-txx7vy / #mybkqbxl-pnq9uj:
interaction `4π g(q²/m²)/q²`, k_F = 1, wave number `k`; the response for `g` is DEFINED there from the
density `T` (= `R5.E5L.Sum.T`), and `Phi g c` is the limit of `K g` along `k = c m`. `I` is the file's
transcription of Eq. (3) of arXiv:1506.08342v2. `K`, `Phi`, `I` are restated below as equalities.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R14.E14C.Reg R14.E14C.Ends R3.E3L.Ray

noncomputable section

set_option maxHeartbeats 800000

namespace R16.Y16C.Ends

/-! ### Reader's form -/

theorem K_def (g : ℝ → ℝ) (k m : ℝ) : K g k m
    = ((∫ y in (0 : ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y * g (y / m ^ 2) / y)
        - -(1 / 4) * ∫ y in (0 : ℝ)..4, g (y / m ^ 2)) / k ^ 2 := rfl

theorem Phi_def (g : ℝ → ℝ) (c : ℝ) : Phi g c
    = 1 / 36 + 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - g (c ^ 2 * t ^ 2)) := rfl

theorem I_def (k : ℝ) : R3.E3L.SmallK.I k = 1 / (2 * k ^ 2) *
    ((1 + k / 2) * log ((1 + k / 2) / (1 - k / 2)) ^ 2
        * ((1 - k / 2) * log ((1 + k / 2) / (1 - k / 2)) / 3 + (1 + k / 2))
      + ∫ x in (1 - k / 2) ^ 2..(1 + k / 2) ^ 2,
          log (x / (1 - k / 2) ^ 2) / (x - (1 - k / 2) ^ 2)
            * ((1 - k / 2) * (1 + k / 2) / 2 * log (x / (1 + k / 2) ^ 2) - k)) := rfl

/-! ### (1) The ends of `Phi g` -/

/-- **`1/36` for every regulator**, with no condition near `0`. -/
theorem far_end {g : ℝ → ℝ} (hg : Regulator g) :
    Tendsto (Phi g) atTop (𝓝 (1 / 36)) ∧ LimitPoint g (1 / 36) := by
  have a : Tendsto (Phi g) atTop (𝓝 (1 / 36)) := by
    obtain ⟨mg, ⟨B, hB⟩, lim, -⟩ := hg
    have h := FW_tendsto (W := fun x => g (x ^ 2)) (mg.comp (measurable_id.pow_const 2))
      (fun x _ => sq_bd hB x) (eventually_gt_atTop 0) (w := 1)
      (fun t ht => (lim.comp (tendsto_pow_atTop two_ne_zero)).comp (tendsto_id.atTop_mul_const ht))
    rw [← Phi_eq mg hB, show (5 : ℝ) / 72 - 1 / 24 = 1 / 36 by norm_num] at h
    exact h
  refine ⟨a, (limit_points hg _).2 (mem_closure_of_tendsto a ?_)⟩
  filter_upwards [eventually_gt_atTop 0] with c hc using ⟨c, hc, rfl⟩

/-- The other end depends on `g` only through `g(0+)`. -/
theorem near_end {g : ℝ → ℝ} (hg : Regulator g) {g0 : ℝ} (h0 : Tendsto g (𝓝[>] 0) (𝓝 g0)) :
    Tendsto (Phi g) (𝓝[>] 0) (𝓝 (1 / 36 + (1 - g0) / 24)) := by
  rw [show (1 : ℝ) / 36 + (1 - g0) / 24 = 5 / 72 - g0 / 24 by ring]
  exact (Phi_ends hg h0).2

/-! ### (2) The regulator removed first -/

lemma sq0 : Tendsto (fun m : ℝ => m ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun m : ℝ => m ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := Continuous.tendsto (by fun_prop) 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with m hm
    exact pow_pos (mem_Ioi.1 hm) 2

lemma weight_lim {g : ℝ → ℝ} (mg : Measurable g) {B : ℝ} (hB : ∀ s, 0 ≤ s → |g s| ≤ B)
    (lim : Tendsto g atTop (𝓝 1)) {f : ℝ → ℝ} {Y : ℝ} (Y0 : 0 ≤ Y)
    (hf : IntervalIntegrable f volume 0 Y) :
    Tendsto (fun m => ∫ y in (0 : ℝ)..Y, f y * g (y / m ^ 2)) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..Y, f y)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖ * B)
    (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ae_of_all _ fun y hy => ?_)
    (hf.norm.mul_const B) (ae_of_all _ fun y hy => ?_)
  · exact hf.def'.aestronglyMeasurable.mul
      (mg.comp (measurable_id.div_const _)).aestronglyMeasurable
  · rw [uIoc_of_le Y0] at hy
    have y0 := hy.1.le
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _ (by positivity)) (norm_nonneg _)
  · rw [uIoc_of_le Y0] at hy
    have i : Tendsto (fun m : ℝ => y / m ^ 2) (𝓝[>] 0) atTop :=
      (sq0.inv_tendsto_nhdsGT_zero).const_mul_atTop hy.1
    have := (lim.comp i).const_mul (f y)
    rwa [mul_one] at this

/-- **The regulator removed first** (`m → 0+` at fixed `k`): the limit is the bare value, the same for
every regulator, and it is within `k²/15` of `1/36`. -/
theorem regulator_first {g : ℝ → ℝ} (hg : Regulator g) {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    Tendsto (fun m => K g k m) (𝓝[>] 0) (𝓝 ((R3.E3L.SmallK.I k + 1) / k ^ 2)) ∧
      |(R3.E3L.SmallK.I k + 1) / k ^ 2 - 1 / 36| ≤ k ^ 2 / 15 := by
  have rate := R4.E4L.Final.eq3_rate k0 k1
  have k20 : 0 < k ^ 2 := by positivity
  constructor
  · obtain ⟨mg, ⟨B, hB⟩, lim, -⟩ := hg
    have v := R6.E6LA.Third.first k0 k1
    have ne : R3.E3L.SmallK.I k ≠ 0 := by
      intro h
      rw [h] at rate
      have a := (abs_le.1 rate).2
      have b : k ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have int : IntervalIntegrable (fun y => R5.E5L.Sum.T k y / y) volume 0 ((2 + k) ^ 2) := by
      by_contra h
      exact ne (v.symm.trans (intervalIntegral.integral_undef h))
    have a := weight_lim mg hB lim (sq_nonneg _) int
    rw [v] at a
    have b := weight_lim mg hB lim (f := fun _ => (1 : ℝ)) (Y := 4) (by norm_num)
      intervalIntegrable_const
    simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at b
    have c := (a.sub (b.const_mul (-(1 / 4)))).div_const (k ^ 2)
    rw [show R3.E3L.SmallK.I k - -(1 / 4) * 4 = R3.E3L.SmallK.I k + 1 by ring] at c
    refine c.congr fun m => ?_
    have e : (∫ y in (0 : ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y / y * g (y / m ^ 2))
        = ∫ y in (0 : ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y * g (y / m ^ 2) / y :=
      intervalIntegral.integral_congr fun y _ => div_mul_eq_mul_div _ _ _
    rw [K_def, e]
  · have e : (R3.E3L.SmallK.I k + 1) / k ^ 2 - 1 / 36
        = (R3.E3L.SmallK.I k + 1 - k ^ 2 / 36) / k ^ 2 := by field_simp
    rw [e, abs_div, abs_of_pos k20, div_le_iff₀ k20]
    exact rate.trans_eq (by ring)

/-! ### (3) Rates for a general regulator -/

lemma e_int {g : ℝ → ℝ} (mg : Measurable g) {B : ℝ} (hB : ∀ s, 0 ≤ s → |g s| ≤ B) (w c : ℝ) :
    IntervalIntegrable (fun t => (1 - t) ^ 3 * (w - g (c ^ 2 * t ^ 2))) volume 0 1 :=
  R14.E14C.Est.prod_int le_rfl zero_le_one
    ((by fun_prop : Continuous fun t : ℝ => (1 - t) ^ 3).intervalIntegrable 0 1)
    (η := fun t => w - g (c ^ 2 * t ^ 2)) (H := |w| + B)
    (measurable_const.sub (mg.comp ((measurable_id.pow_const 2).const_mul _)))
    (fun t _ => (abs_sub _ _).trans (add_le_add le_rfl (hB _ (by positivity))))

lemma den_int {c : ℝ} (c0 : c ≠ 0) :
    (∫ t in (0 : ℝ)..1, 1 / (1 + c ^ 2 * t ^ 2)) = arctan c / c := by
  have der : ∀ t : ℝ, HasDerivAt (fun t => arctan (c * t) / c) (1 / (1 + c ^ 2 * t ^ 2)) t := by
    intro t
    have a : HasDerivAt (fun t : ℝ => arctan (c * t)) (1 / (1 + (c * t) ^ 2) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).arctan
    refine (a.div_const c).congr_deriv ?_
    rw [mul_pow]; field_simp
  have i : Continuous fun t : ℝ => 1 / (1 + c ^ 2 * t ^ 2) :=
    continuous_const.div (by fun_prop) fun t => (den c t).ne'
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => der t) (i.intervalIntegrable _ _)]
  simp

lemma lin_int {c : ℝ} (c0 : c ≠ 0) :
    (∫ t in (0 : ℝ)..1, t / (1 + c ^ 2 * t ^ 2)) = log (1 + c ^ 2) / (2 * c ^ 2) := by
  have der : ∀ t : ℝ, HasDerivAt (fun t => log (1 + c ^ 2 * t ^ 2) / (2 * c ^ 2))
      (t / (1 + c ^ 2 * t ^ 2)) t := by
    intro t
    have p : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have l := ((p.const_mul (c ^ 2)).const_add 1).log (den c t).ne'
    refine (l.div_const (2 * c ^ 2)).congr_deriv ?_
    have := (den c t).ne'
    field_simp
  have i : Continuous fun t : ℝ => t / (1 + c ^ 2 * t ^ 2) :=
    continuous_id.div (by fun_prop) fun t => (den c t).ne'
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => der t) (i.intervalIntegrable _ _)]
  simp

/-- **Rate at the `1/36` end** for every regulator with `|1 - g s| ≤ A/(1+s)`. -/
theorem far_rate {g : ℝ → ℝ} {A : ℝ} (h : ∀ s, 0 < s → |1 - g s| ≤ A / (1 + s))
    {c : ℝ} (c0 : 0 < c) : |Phi g c - 1 / 36| ≤ A * π / (12 * c) := by
  have A0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (h 1 one_pos)
    linarith
  have i : Continuous fun t : ℝ => 1 / (1 + c ^ 2 * t ^ 2) :=
    continuous_const.div (by fun_prop) fun t => (den c t).ne'
  have b := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (f := fun t => (1 - t) ^ 3 * (1 - g (c ^ 2 * t ^ 2)))
    (g := fun t => A * (1 / (1 + c ^ 2 * t ^ 2)))
    (ae_of_all _ fun t ht => by
      have h0 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith [ht.2]) 3
      have h1 : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, mul_one_div]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans
        (h _ (mul_pos (pow_pos c0 2) (pow_pos ht.1 2))))
    ((i.intervalIntegrable 0 1).const_mul A)
  rw [intervalIntegral.integral_const_mul, den_int c0.ne', Real.norm_eq_abs] at b
  have q : arctan c / c ≤ (π / 2) / c := div_le_div_of_nonneg_right (arctan_lt_pi_div_two c).le c0.le
  have r := b.trans (mul_le_mul_of_nonneg_left q A0)
  rw [Phi_def, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  refine (mul_le_mul_of_nonneg_left r (by norm_num)).trans_eq ?_
  field_simp
  ring

lemma sq_int : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * t ^ 2) = 1 / 60 := by
  have e : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * t ^ 2)
      = ∫ t in (0 : ℝ)..1, (t ^ 2 - 3 * t ^ 3 + 3 * t ^ 4 - t ^ 5) :=
    intervalIntegral.integral_congr fun t _ => by ring
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_sub] <;>
    first
      | (apply Continuous.intervalIntegrable; fun_prop)
      | (simp only [intervalIntegral.integral_const_mul, integral_pow]; norm_num)

lemma four_int : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * t ^ 4) = 1 / 280 := by
  have e : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * t ^ 4)
      = ∫ t in (0 : ℝ)..1, (t ^ 4 - 3 * t ^ 5 + 3 * t ^ 6 - t ^ 7) :=
    intervalIntegral.integral_congr fun t _ => by ring
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_sub] <;>
    first
      | (apply Continuous.intervalIntegrable; fun_prop)
      | (simp only [intervalIntegral.integral_const_mul, integral_pow]; norm_num)

/-- **Rate at the other end** for every regulator with `|g s - g0| ≤ B s`. -/
theorem near_rate {g : ℝ → ℝ} (hg : Regulator g) {g0 B : ℝ} (h : ∀ s, 0 < s → |g s - g0| ≤ B * s)
    {c : ℝ} (c0 : 0 < c) : |Phi g c - (1 / 36 + (1 - g0) / 24)| ≤ B * c ^ 2 / 360 := by
  obtain ⟨mg, ⟨M, hM⟩, -⟩ := hg
  have i1 := e_int mg hM 1 c
  have i0 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ 3 * (1 - g0)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ 3 * (1 - g0)).intervalIntegrable _ _
  have e : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (g0 - g (c ^ 2 * t ^ 2)))
      = (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - g (c ^ 2 * t ^ 2))) - (1 - g0) / 4 := by
    have v : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - g0)) = (1 - g0) / 4 := by
      rw [intervalIntegral.integral_mul_const, cube]; ring
    rw [← v, ← intervalIntegral.integral_sub i1 i0]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have d : Phi g c - (1 / 36 + (1 - g0) / 24)
      = 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (g0 - g (c ^ 2 * t ^ 2)) := by
    rw [Phi_def, e]; ring
  have b := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (f := fun t => (1 - t) ^ 3 * (g0 - g (c ^ 2 * t ^ 2)))
    (g := fun t => B * c ^ 2 * ((1 - t) ^ 3 * t ^ 2))
    (ae_of_all _ fun t ht => by
      have h0 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith [ht.2]) 3
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (h _ (mul_pos (pow_pos c0 2) (pow_pos ht.1 2))) h0).trans_eq
        (by ring))
    ((by fun_prop : Continuous fun t : ℝ => B * c ^ 2 * ((1 - t) ^ 3 * t ^ 2)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul, sq_int, Real.norm_eq_abs] at b
  rw [d, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  exact (mul_le_mul_of_nonneg_left b (by norm_num)).trans_eq (by ring)

/-! ### Witnesses and known values (Yukawa) -/

lemma yuk_far_bound : ∀ s : ℝ, 0 < s → |1 - yuk s| ≤ 1 / (1 + s) := by
  intro s s0
  have e : 1 - yuk s = 1 / (1 + s) := by unfold yuk; field_simp; ring
  rw [e, abs_of_nonneg (by positivity)]

lemma yuk_near_bound : ∀ s : ℝ, 0 < s → |yuk s - 0| ≤ 1 * s := by
  intro s s0
  unfold yuk
  rw [sub_zero, one_mul, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

lemma yuk_zero : Tendsto yuk (𝓝[>] 0) (𝓝 0) := by
  have c : ContinuousAt yuk 0 := by
    unfold yuk
    exact continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
  have e : yuk 0 = 0 := by simp [yuk]
  have := c.tendsto
  rw [e] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem far_end_nonvacuous : ∃ g : ℝ → ℝ, Regulator g := ⟨yuk, yuk_regulator⟩

theorem near_end_nonvacuous : ∃ (g : ℝ → ℝ) (g0 : ℝ), Regulator g ∧ Tendsto g (𝓝[>] 0) (𝓝 g0) :=
  ⟨yuk, 0, yuk_regulator, yuk_zero⟩

theorem regulator_first_nonvacuous : ∃ (g : ℝ → ℝ) (k : ℝ), Regulator g ∧ 0 < k ∧ k ≤ 1 / 2 :=
  ⟨yuk, 1 / 2, yuk_regulator, by norm_num, le_rfl⟩

theorem far_rate_nonvacuous : ∃ (g : ℝ → ℝ) (A c : ℝ),
    (∀ s, 0 < s → |1 - g s| ≤ A / (1 + s)) ∧ 0 < c :=
  ⟨yuk, 1, 1, yuk_far_bound, one_pos⟩

theorem near_rate_nonvacuous : ∃ (g : ℝ → ℝ) (g0 B c : ℝ), Regulator g ∧
    (∀ s, 0 < s → |g s - g0| ≤ B * s) ∧ 0 < c :=
  ⟨yuk, 0, 1, 1, yuk_regulator, yuk_near_bound, one_pos⟩

theorem far_end_instance : Tendsto (Phi yuk) atTop (𝓝 (1 / 36)) ∧ LimitPoint yuk (1 / 36) :=
  far_end yuk_regulator

/-- Yukawa, `g(0+) = 0`: the other end is `1/36 + 1/24 = 5/72`. -/
theorem near_end_instance : Tendsto (Phi yuk) (𝓝[>] 0) (𝓝 (5 / 72)) := by
  have h := near_end yuk_regulator yuk_zero
  rwa [show (1 : ℝ) / 36 + (1 - 0) / 24 = 5 / 72 by norm_num] at h

theorem regulator_first_instance :
    Tendsto (fun m => K yuk (1 / 2) m) (𝓝[>] 0) (𝓝 ((R3.E3L.SmallK.I (1 / 2) + 1) / (1 / 2) ^ 2)) ∧
      |(R3.E3L.SmallK.I (1 / 2) + 1) / (1 / 2) ^ 2 - 1 / 36| ≤ (1 / 2) ^ 2 / 15 :=
  regulator_first yuk_regulator (by norm_num) le_rfl

theorem far_rate_instance : |Phi yuk 100 - 1 / 36| ≤ 1 * π / (12 * 100) :=
  far_rate yuk_far_bound (by norm_num)

theorem near_rate_instance :
    |Phi yuk (1 / 10) - (1 / 36 + (1 - 0) / 24)| ≤ 1 * (1 / 10) ^ 2 / 360 :=
  near_rate yuk_regulator yuk_near_bound (by norm_num)

end R16.Y16C.Ends

open R16.Y16C.Ends
#check @far_end
#check @near_end
#check @regulator_first
#check @far_rate
#check @near_rate
#print axioms far_end
#print axioms near_end
#print axioms regulator_first
#print axioms far_rate
#print axioms near_rate