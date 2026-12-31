import LongTable.P_mybkhvmm_52lr9t
import LongTable.P_myb43i2l_d2o0wy

/-!
Exchange gradient, regulator family, file 2 of 4: which values the exchange gradient coefficient takes
when the Coulomb interaction is regularized by an arbitrary function `g`.

Interaction: `4π g(q²/m²)/q²`, with `g → 1` at infinity (Coulomb at distances short against `1/m`).
Yukawa screening is `g(s) = s/(1+s)`. The first-order exchange response is linear in the interaction, and
`T(k,y)`, `y = q²`, is its density in the squared momentum transfer (k_F = 1). So the response for `g` is
DEFINED here as `resp g k m = ∫ T(k,y) g(y/m²)/y dy`. For the Yukawa `g` it equals the limit of the
integral of Eq. (4) of arXiv:1506.08342v2 (`yukawa_resp`, from myb43i2l-d2o0wy); for other `g` the
identification with that integral is not machine-checked.

Everything in the statements is written out below; the imports serve the proofs, except that
`yukawa_resp` and `yukawa_ray` name `R11.E11.Final.resp` and `R11.E11.Final.Iloc` of myb43i2l-d2o0wy.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real

noncomputable section

set_option maxHeartbeats 800000
set_option linter.dupNamespace false

namespace R14.E14C.Reg

/-! ### The density, written out -/

def ell (k : ℝ) : ℝ := log ((2 + k) / (2 - k))

def G (s Q : ℝ) : ℝ := 1 / 4 * max 0 (min 1 ((s + Q) ^ 2) - (s - Q) ^ 2)

def TA (k Q : ℝ) : ℝ :=
  1 / k ^ 2 * (k * ell k * G 1 Q
    + (∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
    - (∫ s in (1 - k)..(1:ℝ), G s Q / (s + k / 2))
    + ∫ s in (1:ℝ)..(1 + k), G s Q / (s - k / 2))

def R (k x : ℝ) : ℝ := √(1 - (k / 2) ^ 2 + x ^ 2)

def kap (k x x' Q : ℝ) : ℝ :=
  max 0 (min (R k x + |x - x'|) (R k x' + Q) - max (R k x - |x - x'|) |R k x' - Q|)
    / (2 * |x - x'|)

def TB (k Q : ℝ) : ℝ :=
  -(1 / (2 * k ^ 2)) * ∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), kap k x x' Q

/-- The density of the static first-order exchange response, in `y = q²`. -/
def T (k y : ℝ) : ℝ := TA k (√y) + TB k (√y)

theorem T_eq : T = R5.E5L.Sum.T := rfl

/-! ### The regulators, the response, its local term and the coefficient -/

/-- The class of regulators: measurable, bounded, tending to `1` at infinity, and slowly varying there:
for every `ε > 0`, `|g(s') - g(s)| ≤ ε (s'/s - 1)` for all large `s ≤ s'`. No condition near `0`. -/
def Regulator (g : ℝ → ℝ) : Prop :=
  Measurable g ∧ (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ Tendsto g atTop (𝓝 1) ∧
    ∀ ε > (0 : ℝ), ∃ S > (0 : ℝ), ∀ s s' : ℝ, S ≤ s → s ≤ s' → |g s' - g s| ≤ ε * (s' / s - 1)

/-- The response with interaction `4π g(q²/m²)/q²`. -/
def resp (g : ℝ → ℝ) (k m : ℝ) : ℝ := ∫ y in (0 : ℝ)..(2 + k) ^ 2, T k y * g (y / m ^ 2) / y

/-- The local term. -/
def loc (g : ℝ → ℝ) (m : ℝ) : ℝ := -(1 / 4) * ∫ y in (0 : ℝ)..4, g (y / m ^ 2)

/-- The gradient coefficient. -/
def K (g : ℝ → ℝ) (k m : ℝ) : ℝ := (resp g k m - loc g m) / k ^ 2

/-- The limit along `k = c m`. -/
def Phi (g : ℝ → ℝ) (c : ℝ) : ℝ :=
  1 / 36 + 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - g (c ^ 2 * t ^ 2))

/-- `x` is a limit point of `K g` at the origin from the quadrant `k > 0`, `m > 0`. -/
def LimitPoint (g : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k m : ℝ, 0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧ |K g k m - x| < ε

/-! ### Reduction to `D = T + ind` -/

open R4.E4L.Setup R14.E14C.Est

lemma resp_sub_loc {g : ℝ → ℝ} {B k m : ℝ} (mg : Measurable g) (hB : ∀ s, 0 ≤ s → |g s| ≤ B)
    (hk : k ∈ Ioo (0 : ℝ) (1 / 2)) :
    resp g k m - loc g m = ∫ y in (0 : ℝ)..(2 + k) ^ 2, D k y / y * g (y / m ^ 2) := by
  have mη : Measurable fun y => g (y / m ^ 2) := mg.comp (measurable_id.div_const _)
  have bη : ∀ y, 0 < y → |g (y / m ^ 2)| ≤ B := fun y hy => hB _ (by positivity)
  have Y4 : (4 : ℝ) ≤ (2 + k) ^ 2 := by nlinarith [hk.1]
  have ei : ∀ y ∈ uIoc (0 : ℝ) 4, 1 / 4 * g (y / m ^ 2) = y / 4 * (y⁻¹ * g (y / m ^ 2)) := by
    intro y hy
    rw [uIoc_of_le (by norm_num)] at hy
    have := hy.1.ne'
    field_simp
  have hg : IntervalIntegrable (fun y => y / 4 * (y⁻¹ * g (y / m ^ 2))) volume 0 4 :=
    (prod_int le_rfl (by norm_num) (intervalIntegrable_const (c := (1 / 4 : ℝ))) mη bη).congr ei
  obtain ⟨a, b⟩ := ind_int (fun y => y⁻¹ * g (y / m ^ 2)) Y4 hg
  have l : loc g m = -∫ y in (0 : ℝ)..(2 + k) ^ 2, ind y * (y⁻¹ * g (y / m ^ 2)) := by
    rw [b, ← intervalIntegral.integral_congr_ae (ae_of_all _ ei),
      intervalIntegral.integral_const_mul, loc]
    ring
  have d := prod_int le_rfl (sq_nonneg _) (data.int k hk) mη bη
  have t : IntervalIntegrable (fun y => T k y * g (y / m ^ 2) / y) volume 0 ((2 + k) ^ 2) := by
    refine (d.sub a).congr fun y _ => ?_
    show D k y / y * g (y / m ^ 2) - ind y * (y⁻¹ * g (y / m ^ 2)) = T k y * g (y / m ^ 2) / y
    rw [T_eq]; unfold D; ring
  rw [l, resp, sub_neg_eq_add, ← intervalIntegral.integral_add t a]
  refine intervalIntegral.integral_congr fun y _ => ?_
  show T k y * g (y / m ^ 2) / y + ind y * (y⁻¹ * g (y / m ^ 2)) = D k y / y * g (y / m ^ 2)
  rw [T_eq]; unfold D; ring

/-- **The local term.** For a bounded measurable `g` and fixed `m > 0`, the response tends to `loc g m`
as `k → 0+`. -/
theorem local_term {g : ℝ → ℝ} (mg : Measurable g) (hB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B)
    {m : ℝ} (m0 : 0 < m) : Tendsto (fun k => resp g k m) (𝓝[>] 0) (𝓝 (loc g m)) := by
  obtain ⟨B, hB⟩ := hB
  have z : Tendsto (fun k : ℝ => 1000 * B * k) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun k : ℝ => 1000 * B * k) (𝓝 0) (𝓝 (1000 * B * 0)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with k hk
  rw [resp_sub_loc mg hB hk, Real.norm_eq_abs]
  exact crude hk (mg.comp (measurable_id.div_const _)) fun y hy => hB _ (by positivity)

lemma defect_small {g : ℝ → ℝ} (hg : Regulator g) :
    Tendsto (fun m : ℝ => ∫ y in (0 : ℝ)..4, |1 - g (y / m ^ 2)|) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨mg, ⟨B, hB⟩, lim, -⟩ := hg
  have h : Tendsto (fun m : ℝ => ∫ y in (0 : ℝ)..4, |1 - g (y / m ^ 2)|) (𝓝[>] 0)
      (𝓝 (∫ _ in (0 : ℝ)..4, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1 + B)
      (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ae_of_all _ fun y hy => ?_)
      intervalIntegrable_const (ae_of_all _ fun y hy => ?_)
    · exact (continuous_abs.measurable.comp
        (measurable_const.sub (mg.comp (measurable_id.div_const _)))).aestronglyMeasurable
    · rw [uIoc_of_le (by norm_num)] at hy
      have y0 := hy.1.le
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_one]
      exact add_le_add le_rfl (hB _ (by positivity))
    · rw [uIoc_of_le (by norm_num)] at hy
      have i : Tendsto (fun m : ℝ => y / m ^ 2) (𝓝[>] 0) atTop := by
        have p : Tendsto (fun m : ℝ => m ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Tendsto (fun m : ℝ => m ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) :=
              Continuous.tendsto (by fun_prop) 0
            rw [zero_pow two_ne_zero] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with m hm
            exact pow_pos (mem_Ioi.1 hm) 2
        exact (p.inv_tendsto_nhdsGT_zero).const_mul_atTop hy.1
      have := ((lim.comp i).const_sub 1).abs
      rwa [sub_self, abs_zero] at this
  rwa [intervalIntegral.integral_zero] at h

/-- **Uniform asymptotics.** `K g k m` and `Phi g (k/m)` differ by less than any `ε` near the origin. -/
theorem uniform {g : ℝ → ℝ} (hg : Regulator g) : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k m : ℝ,
    0 < k → k < δ → 0 < m → m < δ → |K g k m - Phi g (k / m)| < ε := by
  intro ε ε0
  have ds := defect_small hg
  obtain ⟨mg, ⟨B, hB⟩, lim, tail⟩ := hg
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl)
  obtain ⟨S, S0, hS⟩ := tail (ε / 16000) (by positivity)
  obtain ⟨S', hS'⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 lim (ε / 4000) (by positivity))
  obtain ⟨δ1, δ10, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (ds.eventually_lt_const
    (show 0 < ε / 4 by positivity))
  set W := max 1 (max S S') with hW
  have W1 : 1 ≤ W := le_max_left _ _
  have WS : S ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have WS' : S' ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  set c := 644 + 700 * (1 + B) with hc
  have c0 : 0 < c := by positivity
  refine ⟨min (1 / 2) (min δ1 (min (1 / W) (ε / (4 * c)))), ?_, ?_⟩
  · have : 0 < δ1 := δ10
    positivity
  intro k m k0 kd m0 md
  simp only [lt_min_iff] at kd md
  obtain ⟨k1, -, -, k2⟩ := kd
  obtain ⟨m1, m2, m3, -⟩ := md
  have hk : k ∈ Ioo (0 : ℝ) (1 / 2) := ⟨k0, k1⟩
  have w0 : 0 < m ^ 2 := by positivity
  have big : ∀ y : ℝ, 1 ≤ y → W ≤ y / m ^ 2 := by
    intro y hy
    rw [lt_div_iff₀ (by linarith)] at m3
    rw [le_div_iff₀ w0]
    have : W * m ^ 2 ≤ 1 * 1 := by
      calc W * m ^ 2 = (m * W) * m := by ring
        _ ≤ 1 * 1 := mul_le_mul m3.le (by linarith) m0.le zero_le_one
    linarith
  set η : ℝ → ℝ := fun y => 1 - g (y / m ^ 2) with hη
  have mη : Measurable η := measurable_const.sub (mg.comp (measurable_id.div_const _))
  have bη : ∀ y, 0 < y → |η y| ≤ 1 + B := fun y hy => by
    refine (abs_sub _ _).trans ?_
    rw [abs_one]; exact add_le_add le_rfl (hB _ (by positivity))
  have e4 : |η 4| ≤ ε / 4000 := by
    have := hS' (4 / m ^ 2) (WS'.trans (big 4 (by norm_num)))
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  have osc : ∀ y ∈ Icc ((2 - k) ^ 2) ((2 + k) ^ 2), |η y - η 4| ≤ ε / 4000 * k := by
    intro y hy
    have y2 : 9 / 4 ≤ y := by nlinarith [hy.1]
    have rat : ∀ a b : ℝ, 9 / 4 ≤ a → a ≤ b → b - a ≤ 9 * k →
        |g (b / m ^ 2) - g (a / m ^ 2)| ≤ ε / 4000 * k := by
      intro a b a2 ab h
      refine (hS _ _ (WS.trans (big a (by linarith))) (by gcongr)).trans ?_
      have : b / m ^ 2 / (a / m ^ 2) - 1 = (b - a) / a := by field_simp
      rw [this]
      have : (b - a) / a ≤ 4 * k := by rw [div_le_iff₀ (by linarith)]; nlinarith
      nlinarith
    simp only [hη]
    rw [sub_sub_sub_cancel_left]
    rcases le_total y 4 with h | h
    · exact rat y 4 y2 h (by nlinarith [hy.1])
    · rw [abs_sub_comm]
      exact rat 4 y (by norm_num) h (by nlinarith [hy.2])
  have F := fine hk mη bη e4 osc
  have t := total hk
  have d := h1 ⟨m0, m2⟩
  have d' : (∫ y in (0 : ℝ)..4, |η y|) < ε / 4 := d
  -- assemble
  have i1 := data.int k hk
  have i2 := prod_int le_rfl (sq_nonneg _) i1 mη bη
  have sp : resp g k m - loc g m = (∫ y in (0 : ℝ)..(2 + k) ^ 2, D k y / y)
      - ∫ y in (0 : ℝ)..(2 + k) ^ 2, D k y / y * η y := by
    rw [resp_sub_loc mg hB hk, ← intervalIntegral.integral_sub i1 i2]
    exact intervalIntegral.integral_congr fun y _ => by simp only [hη]; ring
  have J : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * η ((k * t) ^ 2))
      = ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - g ((k / m) ^ 2 * t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hη]
    rw [show (k * t) ^ 2 / m ^ 2 = (k / m) ^ 2 * t ^ 2 by field_simp]
  have k20 : 0 < k ^ 2 := by positivity
  have e : K g k m - Phi g (k / m) = ((∫ y in (0 : ℝ)..(2 + k) ^ 2, D k y / y) - k ^ 2 / 36
      - ((∫ y in (0 : ℝ)..(2 + k) ^ 2, D k y / y * η y)
        + k ^ 2 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * η ((k * t) ^ 2))) / k ^ 2 := by
    unfold K Phi
    rw [sp, J]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos k20, div_lt_iff₀ k20]
  refine ((abs_sub _ _).trans (add_le_add t F)).trans_lt ?_
  have ck : c * k < ε / 4 := by
    rw [lt_div_iff₀ (by positivity)] at k2
    linarith
  have : 644 * k ^ 3 + k ^ 2 * (700 * (1 + B) * k + (∫ y in (0 : ℝ)..4, |η y|)
      + 1000 * (ε / 4000)) = (c * k + (∫ y in (0 : ℝ)..4, |η y|) + ε / 4) * k ^ 2 := by
    rw [hc]; ring
  rw [this]
  exact mul_lt_mul_of_pos_right (by linarith) k20

/-- **(1) The limit along `k = c m`.** -/
theorem ray_limit {g : ℝ → ℝ} (hg : Regulator g) {c : ℝ} (c0 : 0 < c) :
    Tendsto (fun m => K g (c * m) m) (𝓝[>] 0) (𝓝 (Phi g c)) := by
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  obtain ⟨δ, δ0, h⟩ := uniform hg ε ε0
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min δ (δ / c) by positivity)] with m hm
  have a := h (c * m) m (mul_pos c0 hm.1) ?_ hm.1 (hm.2.trans_le (min_le_left _ _))
  · rwa [mul_div_cancel_right₀ c hm.1.ne'] at a
  · have := hm.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ c0] at this
    linarith

/-- **(2) The limit points at the origin are the closure of the values of `Phi g` on `(0, ∞)`.** -/
theorem limit_points {g : ℝ → ℝ} (hg : Regulator g) (x : ℝ) :
    LimitPoint g x ↔ x ∈ closure (Phi g '' Ioi 0) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε ε0
    obtain ⟨δ, δ0, u⟩ := uniform hg (ε / 2) (by positivity)
    obtain ⟨k, m, k0, kd, m0, md, hx⟩ := h (ε / 2) (by positivity) δ δ0
    refine ⟨_, ⟨k / m, div_pos k0 m0, rfl⟩, ?_⟩
    have := u k m k0 kd m0 md
    rw [Real.dist_eq]
    have a := abs_lt.1 this
    have b := abs_lt.1 hx
    rw [abs_lt]; constructor <;> linarith
  · intro h ε ε0 δ δ0
    obtain ⟨_, ⟨c, c0, rfl⟩, hc⟩ := h (ε / 2) (by positivity)
    obtain ⟨m, hm, m1, m2⟩ := ((Metric.tendsto_nhds.1 (ray_limit hg c0) (ε / 2)
      (by positivity)).and (Ioo_mem_nhdsGT (show 0 < min δ (δ / c) from
        lt_min δ0 (div_pos δ0 c0)))).exists
    have q := m2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ c0] at q
    refine ⟨c * m, m, mul_pos c0 m1, by linarith, m1, m2.trans_le (min_le_left _ _), ?_⟩
    rw [Real.dist_eq] at hm hc
    have a := abs_lt.1 hm
    have b := abs_lt.1 hc
    rw [abs_lt]; constructor <;> linarith

/-! ### Yukawa screening -/

/-- Yukawa screening: `4π g(q²/m²)/q² = 4π/(q²+m²)`. -/
def yuk (s : ℝ) : ℝ := s / (1 + s)

theorem yuk_regulator : Regulator yuk := by
  refine ⟨measurable_id.div (measurable_const.add measurable_id), ⟨1, fun s hs => ?_⟩, ?_,
    fun ε ε0 => ⟨1 / ε, by positivity, fun s s' h1 h2 => ?_⟩⟩
  · unfold yuk
    rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]; linarith
  · have h : Tendsto (fun s : ℝ => 1 - 1 / (1 + s)) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)).const_sub 1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    unfold yuk; field_simp; ring
  · have s0 : 0 < s := lt_of_lt_of_le (by positivity) h1
    have s0' : 0 < s' := s0.trans_le h2
    have e : yuk s' - yuk s = s / ((1 + s) * (1 + s')) * (s' / s - 1) := by
      unfold yuk; field_simp; ring
    have r : 0 ≤ s' / s - 1 := by rw [sub_nonneg, one_le_div s0]; exact h2
    rw [e, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ r
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ ε0] at h1
    nlinarith [mul_pos s0 ε0, mul_pos s0' ε0, mul_pos s0 s0', mul_pos (mul_pos s0 s0') ε0]

/-- For Yukawa screening `resp` is the static limit of the integral of Eq. (4) and `loc` its local
term, both of myb43i2l-d2o0wy. -/
theorem yukawa_resp {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    resp yuk k m = R11.E11.Final.resp k m ∧ loc yuk m = R11.E11.Final.Iloc m := by
  have w0 : 0 < m ^ 2 := by positivity
  constructor
  · rw [R11.E11.Final.response_eq k0 k1 m0]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
    rw [uIoc_of_le (sq_nonneg _)] at hy
    have y0 := hy.1
    show T k y * yuk (y / m ^ 2) / y = T k y / (y + m ^ 2)
    have : m ^ 2 + y ≠ 0 := by positivity
    have : y + m ^ 2 ≠ 0 := by positivity
    unfold yuk
    field_simp
    ring
  · have hg : IntervalIntegrable (fun y => y / 4 * (y + m ^ 2)⁻¹) volume 0 4 := by
      refine ContinuousOn.intervalIntegrable ((continuousOn_id.div_const 4).mul
        ((continuousOn_id.add continuousOn_const).inv₀ fun y hy => ?_))
      rw [uIcc_of_le (by norm_num)] at hy
      have := hy.1
      exact (show 0 < y + m ^ 2 by positivity).ne'
    have a := (ind_screen w0 le_rfl).2
    have b := (ind_int (fun y => (y + m ^ 2)⁻¹) le_rfl hg).2
    simp only [← div_eq_mul_inv] at b
    rw [b] at a
    have i : R11.E11.Final.Iloc m = I0 (m ^ 2) := rfl
    rw [i, ← neg_neg (I0 (m ^ 2)), ← a, loc, neg_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by norm_num)] at hy
    have y0 := hy.1
    show 1 / 4 * yuk (y / m ^ 2) = y / 4 / (y + m ^ 2)
    have : m ^ 2 + y ≠ 0 := by positivity
    have : y + m ^ 2 ≠ 0 := by positivity
    unfold yuk
    field_simp
    ring

lemma Phi_yuk (c : ℝ) : Phi yuk c
    = 1 / 36 + 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 / (1 + c ^ 2 * t ^ 2) := by
  unfold Phi
  congr 2
  refine intervalIntegral.integral_congr fun t _ => ?_
  have : 0 < 1 + c ^ 2 * t ^ 2 := by positivity
  show (1 - t) ^ 3 * (1 - yuk (c ^ 2 * t ^ 2)) = (1 - t) ^ 3 / (1 + c ^ 2 * t ^ 2)
  unfold yuk
  field_simp
  ring

/-- The Yukawa case along `k = c m`, for the response of myb43i2l-d2o0wy. -/
theorem yukawa_ray {c : ℝ} (c0 : 0 < c) :
    Tendsto (fun m => (R11.E11.Final.resp (c * m) m - R11.E11.Final.Iloc m) / (c * m) ^ 2) (𝓝[>] 0)
      (𝓝 (1 / 36 + 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 / (1 + c ^ 2 * t ^ 2))) := by
  rw [← Phi_yuk]
  refine (ray_limit yuk_regulator c0).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / (2 * c) by positivity)] with m hm
  have h := hm.2
  rw [lt_div_iff₀ (by positivity)] at h
  obtain ⟨a, b⟩ := yukawa_resp (mul_pos c0 hm.1) (by linarith) hm.1
  unfold K; rw [a, b]

/-! ### Witnesses -/

lemma Phi_yuk_one : Phi yuk 1 = 1 / 36 + (5 / 2 - π / 2 - log 2) / 6 := by
  have h := R3.E3L.Ray.F_closed one_pos
  rw [Phi_yuk]
  show R3.E3L.Ray.F 1 = _
  rw [h, arctan_one]; norm_num; ring

theorem local_term_nonvacuous : ∃ (g : ℝ → ℝ) (m : ℝ), Measurable g ∧
    (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ 0 < m :=
  ⟨yuk, 1, yuk_regulator.1, yuk_regulator.2.1, one_pos⟩

theorem uniform_nonvacuous : ∃ (g : ℝ → ℝ) (ε : ℝ), Regulator g ∧ ε > 0 :=
  ⟨yuk, 1, yuk_regulator, one_pos⟩

theorem ray_limit_nonvacuous : ∃ (g : ℝ → ℝ) (c : ℝ), Regulator g ∧ 0 < c :=
  ⟨yuk, 1, yuk_regulator, one_pos⟩

theorem limit_points_nonvacuous : ∃ (g : ℝ → ℝ) (_ : ℝ), Regulator g := ⟨yuk, 0, yuk_regulator⟩

theorem yukawa_resp_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m :=
  ⟨1 / 2, 1, by norm_num, le_rfl, one_pos⟩

theorem yukawa_ray_nonvacuous : ∃ c : ℝ, 0 < c := ⟨1, one_pos⟩

/-- The local term at screening `1/2` is `-1 + (ln 17)/16`. -/
theorem local_term_instance :
    Tendsto (fun k => resp yuk k (1 / 2)) (𝓝[>] 0) (𝓝 (-1 + log 17 / 16)) := by
  have h := local_term yuk_regulator.1 yuk_regulator.2.1 (m := 1 / 2) (by norm_num)
  have e : R11.E11.Final.Iloc (1 / 2) = -1 + log 17 / 16 := by
    unfold R11.E11.Final.Iloc; norm_num; ring
  rwa [(yukawa_resp (k := 1 / 2) (by norm_num) le_rfl (m := 1 / 2) (by norm_num)).2, e] at h

theorem uniform_instance : ∃ δ > (0 : ℝ), ∀ k m : ℝ, 0 < k → k < δ → 0 < m → m < δ →
    |K yuk k m - Phi yuk (k / m)| < 1 / 1000 := uniform yuk_regulator _ (by norm_num)

/-- Yukawa, `k = m`: the limit is `1/36 + (5/2 - π/2 - ln 2)/6`. -/
theorem ray_limit_instance : Tendsto (fun m => K yuk (1 * m) m) (𝓝[>] 0)
    (𝓝 (1 / 36 + (5 / 2 - π / 2 - log 2) / 6)) :=
  Phi_yuk_one ▸ ray_limit yuk_regulator one_pos

theorem limit_points_instance : LimitPoint yuk (1 / 36 + (5 / 2 - π / 2 - log 2) / 6) :=
  (limit_points yuk_regulator _).2 (subset_closure ⟨1, mem_Ioi.2 one_pos, Phi_yuk_one⟩)

theorem yukawa_resp_instance : resp yuk (1 / 2) 1 = R11.E11.Final.resp (1 / 2) 1 ∧
    loc yuk 1 = R11.E11.Final.Iloc 1 := yukawa_resp (by norm_num) le_rfl one_pos

theorem yukawa_ray_instance :
    Tendsto (fun m => (R11.E11.Final.resp (1 * m) m - R11.E11.Final.Iloc m) / (1 * m) ^ 2) (𝓝[>] 0)
      (𝓝 (1 / 36 + (5 / 2 - π / 2 - log 2) / 6)) := by
  have h := yukawa_ray one_pos
  rwa [← Phi_yuk, Phi_yuk_one] at h

end R14.E14C.Reg

#print axioms R14.E14C.Reg.local_term
#print axioms R14.E14C.Reg.uniform
#print axioms R14.E14C.Reg.ray_limit
#print axioms R14.E14C.Reg.limit_points
#print axioms R14.E14C.Reg.yukawa_resp
#print axioms R14.E14C.Reg.yukawa_ray