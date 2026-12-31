import LongTable.P_mybkmwm0_txx7vy

/-!
Exchange gradient, regulator family, file 3 of 4: the set of limit points as an interval; which end
values are common to all regulators.

`Regulator`, `resp`, `loc`, `K`, `LimitPoint` are those of file 2 (namespace R14.E14C.Reg); the
section "Reader's form" restates in full the ones the statements use.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R14.E14C.Est R14.E14C.Reg

noncomputable section

set_option maxHeartbeats 800000

namespace R14.E14C.Ends

/-! ### Reader's form: what the names of file 2 stand for. First the density `T`, written out. -/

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

theorem T_eq (k y : ℝ) : Reg.T k y = T k y := rfl

theorem regulator_iff (g : ℝ → ℝ) : Regulator g ↔
    (Measurable g ∧ (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ Tendsto g atTop (𝓝 1) ∧
      ∀ ε > (0 : ℝ), ∃ S > (0 : ℝ), ∀ s s' : ℝ, S ≤ s → s ≤ s' →
        |g s' - g s| ≤ ε * (s' / s - 1)) := Iff.rfl

theorem K_def (g : ℝ → ℝ) (k m : ℝ) : K g k m
    = ((∫ y in (0 : ℝ)..(2 + k) ^ 2, T k y * g (y / m ^ 2) / y)
        - -(1 / 4) * ∫ y in (0 : ℝ)..4, g (y / m ^ 2)) / k ^ 2 := rfl

theorem limitPoint_iff (g : ℝ → ℝ) (x : ℝ) : LimitPoint g x ↔
    ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k m : ℝ, 0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧ |K g k m - x| < ε :=
  Iff.rfl

/-! ### The function `Phi g` -/

lemma sq_bd {g : ℝ → ℝ} {B : ℝ} (hB : ∀ s, 0 ≤ s → |g s| ≤ B) (x : ℝ) : |g (x ^ 2)| ≤ B :=
  hB _ (sq_nonneg x)

lemma Phi_eq {g : ℝ → ℝ} {B : ℝ} (mg : Measurable g) (hB : ∀ s, 0 ≤ s → |g s| ≤ B) :
    Phi g = R3.E3L.Ray.FW fun x => g (x ^ 2) := by
  funext c
  have i1 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ 3).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => (1 - t) ^ 3 * g ((c * t) ^ 2)) volume 0 1 :=
    prod_int le_rfl zero_le_one i1 (η := fun t => g ((c * t) ^ 2)) (H := B)
      (mg.comp ((measurable_id.const_mul c).pow_const 2)) (fun t _ => sq_bd hB _)
  have e : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - g (c ^ 2 * t ^ 2)))
      = (∫ t in (0 : ℝ)..1, (1 - t) ^ 3) - ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * g ((c * t) ^ 2) := by
    rw [← intervalIntegral.integral_sub i1 i2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [mul_pow]; ring
  unfold Phi R3.E3L.Ray.FW
  rw [e, R3.E3L.Ray.cube]; ring

lemma Phi_cont {g : ℝ → ℝ} {B : ℝ} (mg : Measurable g) (hB : ∀ s, 0 ≤ s → |g s| ≤ B) :
    ContinuousOn (Phi g) (Ioi 0) := by
  set W : ℝ → ℝ := fun x => g (x ^ 2) with hW
  have mW : Measurable W := mg.comp (measurable_id.pow_const 2)
  have int : ∀ (n : ℕ) (a b : ℝ), IntervalIntegrable (fun u : ℝ => u ^ n * W u) volume a b := by
    intro n a b
    have c : IntervalIntegrable (fun u : ℝ => u ^ n) volume a b :=
      (continuous_pow n).intervalIntegrable _ _
    have q : ∀ᵐ u : ℝ, ‖W u‖ ≤ B := ae_of_all _ fun u => sq_bd hB u
    exact ⟨Integrable.mul_bdd c.1 mW.aestronglyMeasurable (ae_restrict_of_ae q),
      Integrable.mul_bdd c.2 mW.aestronglyMeasurable (ae_restrict_of_ae q)⟩
  have pr : ∀ n : ℕ, Continuous fun c : ℝ => ∫ u in (0 : ℝ)..c, u ^ n * W u := fun n =>
    intervalIntegral.continuous_primitive (int n) 0
  have e : EqOn (Phi g) (fun c => 5 / 72 - 1 / 6 * (c⁻¹ * ((∫ u in (0 : ℝ)..c, u ^ 0 * W u)
      - 3 * c⁻¹ * (∫ u in (0 : ℝ)..c, u ^ 1 * W u) + 3 * c⁻¹ ^ 2 * (∫ u in (0 : ℝ)..c, u ^ 2 * W u)
      - c⁻¹ ^ 3 * ∫ u in (0 : ℝ)..c, u ^ 3 * W u))) (Ioi 0) := by
    intro c hc
    have c0 : c ≠ 0 := ne_of_gt hc
    have s := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun u => (1 - c⁻¹ * u) ^ 3 * W u) c0
    rw [mul_zero, mul_one, smul_eq_mul] at s
    have s' : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * W (c * t))
        = c⁻¹ * ∫ u in (0 : ℝ)..c, (1 - c⁻¹ * u) ^ 3 * W u := by
      rw [← s]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [inv_mul_cancel_left₀ c0]
    have x : (∫ u in (0 : ℝ)..c, (1 - c⁻¹ * u) ^ 3 * W u)
        = ∫ u in (0 : ℝ)..c, (u ^ 0 * W u - 3 * c⁻¹ * (u ^ 1 * W u)
          + 3 * c⁻¹ ^ 2 * (u ^ 2 * W u) - c⁻¹ ^ 3 * (u ^ 3 * W u)) :=
      intervalIntegral.integral_congr fun u _ => by ring
    have j := fun n => int n 0 c
    rw [Phi_eq mg hB]
    show R3.E3L.Ray.FW W c = _
    unfold R3.E3L.Ray.FW
    rw [s', x, intervalIntegral.integral_sub ((((j 0).sub ((j 1).const_mul _))).add
      ((j 2).const_mul _)) ((j 3).const_mul _), intervalIntegral.integral_add
      ((j 0).sub ((j 1).const_mul _)) ((j 2).const_mul _),
      intervalIntegral.integral_sub (j 0) ((j 1).const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
  have ci : ContinuousOn (fun c : ℝ => c⁻¹) (Ioi 0) :=
    continuousOn_id.inv₀ fun c hc => ne_of_gt hc
  refine ContinuousOn.congr ?_ e
  have h0 := (pr 0).continuousOn (s := Ioi 0)
  have h1 := (pr 1).continuousOn (s := Ioi 0)
  have h2 := (pr 2).continuousOn (s := Ioi 0)
  have h3 := (pr 3).continuousOn (s := Ioi 0)
  exact continuousOn_const.sub (continuousOn_const.mul (ci.mul (((h0.sub
    ((continuousOn_const.mul ci).mul h1)).add ((continuousOn_const.mul (ci.pow 2)).mul h2)).sub
    ((ci.pow 3).mul h3))))

lemma Phi_ends {g : ℝ → ℝ} (hg : Regulator g) {g0 : ℝ} (h0 : Tendsto g (𝓝[>] 0) (𝓝 g0)) :
    Tendsto (Phi g) atTop (𝓝 (1 / 36)) ∧ Tendsto (Phi g) (𝓝[>] 0) (𝓝 (5 / 72 - g0 / 24)) := by
  obtain ⟨mg, ⟨B, hB⟩, lim, -⟩ := hg
  have sq0 : Tendsto (fun x : ℝ => g (x ^ 2)) (𝓝[>] 0) (𝓝 g0) := by
    refine h0.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun m : ℝ => m ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := Continuous.tendsto (by fun_prop) 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact pow_pos (mem_Ioi.1 hm) 2
  obtain ⟨a, b⟩ := R3.E3L.Ray.FW_limits (W := fun x => g (x ^ 2)) (mg.comp (measurable_id.pow_const 2))
    (fun x _ => sq_bd hB x) (lim.comp (tendsto_pow_atTop two_ne_zero)) sq0
  rw [← Phi_eq mg hB] at a b
  exact ⟨a, b⟩

/-- **The limit points form an interval**, and for a regulator with a limit `g0` at `0+` it contains
`1/36` and `5/72 - g0/24`. -/
theorem interval {g : ℝ → ℝ} (hg : Regulator g) {g0 : ℝ} (h0 : Tendsto g (𝓝[>] 0) (𝓝 g0)) :
    LimitPoint g (1 / 36) ∧ LimitPoint g (5 / 72 - g0 / 24) ∧
      ∀ x y z : ℝ, LimitPoint g x → LimitPoint g z → x ≤ y → y ≤ z → LimitPoint g y := by
  have L := limit_points hg
  obtain ⟨a, b⟩ := Phi_ends hg h0
  obtain ⟨mg, ⟨B, hB⟩, -⟩ := hg
  simp only [L]
  refine ⟨mem_closure_of_tendsto a ?_, mem_closure_of_tendsto b ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with c hc using ⟨c, hc, rfl⟩
  · filter_upwards [self_mem_nhdsWithin] with c hc using ⟨c, hc, rfl⟩
  · intro x y z hx hz xy yz
    exact ((isPreconnected_Ioi.image _ (Phi_cont mg hB)).closure).ordConnected.out hx hz ⟨xy, yz⟩

lemma Phi_mem {g : ℝ → ℝ} (mg : Measurable g) {a b : ℝ} (h : ∀ s, 0 < s → a ≤ g s ∧ g s ≤ b)
    {c : ℝ} (c0 : 0 < c) : 5 / 72 - b / 24 ≤ Phi g c ∧ Phi g c ≤ 5 / 72 - a / 24 := by
  have i1 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ 3).intervalIntegrable _ _
  have pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (1 - t) ^ 3 ∧ 0 < c ^ 2 * t ^ 2 := fun t ht =>
    ⟨pow_nonneg (by linarith [ht.2]) 3, mul_pos (pow_pos c0 2) (pow_pos ht.1 2)⟩
  have i2 : IntervalIntegrable (fun t => (1 - t) ^ 3 * (1 - g (c ^ 2 * t ^ 2))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at i1 ⊢
    refine Integrable.mul_bdd (c := |1 - a| + |1 - b|) i1 (measurable_const.sub
      (mg.comp ((measurable_id.pow_const 2).const_mul _))).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_))
    have q := h _ (mul_pos (pow_pos c0 2) (pow_pos ht.1 2))
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (1 - b), le_abs_self (1 - a), abs_nonneg (1 - a),
      abs_nonneg (1 - b)]
  have u := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one i2 (i1.mul_const (1 - a))
    fun t ht => mul_le_mul_of_nonneg_left (by linarith [(h _ (pos t ht).2).1]) (pos t ht).1
  have l := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (i1.mul_const (1 - b)) i2
    fun t ht => mul_le_mul_of_nonneg_left (by linarith [(h _ (pos t ht).2).2]) (pos t ht).1
  rw [intervalIntegral.integral_mul_const, R3.E3L.Ray.cube] at u l
  unfold Phi
  constructor <;> linarith

/-- If `a ≤ g ≤ b` on `(0, ∞)`, every limit point lies in `[5/72 - b/24, 5/72 - a/24]`. -/
theorem enclosure {g : ℝ → ℝ} (hg : Regulator g) {a b : ℝ} (h : ∀ s, 0 < s → a ≤ g s ∧ g s ≤ b)
    {x : ℝ} (hx : LimitPoint g x) : 5 / 72 - b / 24 ≤ x ∧ x ≤ 5 / 72 - a / 24 := by
  rw [limit_points hg] at hx
  refine closure_minimal ?_ isClosed_Icc hx
  rintro _ ⟨c, c0, rfl⟩
  exact Phi_mem hg.1 h c0

/-- **(3) Regulators between their value at `0+` and `1`**: the limit points are exactly
`[1/36, 5/72 - g0/24]`. -/
theorem limit_points_between {g : ℝ → ℝ} (hg : Regulator g) {g0 : ℝ}
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 g0)) (h : ∀ s, 0 < s → g0 ≤ g s ∧ g s ≤ 1) (x : ℝ) :
    LimitPoint g x ↔ 1 / 36 ≤ x ∧ x ≤ 5 / 72 - g0 / 24 := by
  obtain ⟨a, b, c⟩ := interval hg h0
  refine ⟨fun hx => ?_, fun hx => c _ x _ a b hx.1 hx.2⟩
  have := enclosure hg h hx
  exact ⟨by linarith [this.1], this.2⟩

/-- **The two end values do not depend on the regulator**: `0 ≤ g ≤ 1` and `g(0+) = 0` give exactly
`[1/36, 5/72]`. -/
theorem same_ends {g : ℝ → ℝ} (hg : Regulator g) (h0 : Tendsto g (𝓝[>] 0) (𝓝 0))
    (h : ∀ s, 0 < s → 0 ≤ g s ∧ g s ≤ 1) (x : ℝ) :
    LimitPoint g x ↔ 1 / 36 ≤ x ∧ x ≤ 5 / 72 := by
  simpa using limit_points_between hg h0 h x

/-! ### Two ways to be a regulator -/

/-- Constant `1` from some point on (a sharp or smooth cut-off at long distance). -/
theorem regulator_of_eventually_one {g : ℝ → ℝ} (mg : Measurable g)
    (hB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) {S : ℝ} (h : ∀ s, S ≤ s → g s = 1) : Regulator g := by
  refine ⟨mg, hB, tendsto_const_nhds.congr' ?_, fun ε ε0 => ⟨max 1 S, by positivity, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop S] with s hs using (h s hs).symm
  · intro s s' h1 h2
    have s0 : 0 < s := one_pos.trans_le ((le_max_left _ _).trans h1)
    rw [h s ((le_max_right _ _).trans h1), h s' (((le_max_right _ _).trans h1).trans h2), sub_self,
      abs_zero]
    exact mul_nonneg ε0.le (by rw [sub_nonneg, one_le_div s0]; exact h2)

/-- Differentiable near infinity with `s g'(s) → 0`. -/
theorem regulator_of_deriv {g : ℝ → ℝ} (mg : Measurable g)
    (hB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) (h1 : Tendsto g atTop (𝓝 1)) {S : ℝ}
    (hd : ∀ s, S ≤ s → DifferentiableAt ℝ g s)
    (h : Tendsto (fun s => s * deriv g s) atTop (𝓝 0)) : Regulator g := by
  refine ⟨mg, hB, h1, fun ε ε0 => ?_⟩
  obtain ⟨S', hS'⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h ε ε0)
  refine ⟨max 1 (max S S'), by positivity, fun s s' a b => ?_⟩
  have s0 : 0 < s := one_pos.trans_le ((le_max_left _ _).trans a)
  have aS : S ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans a
  have aS' : S' ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans a
  have q := (convex_Icc s s').norm_image_sub_le_of_norm_deriv_le (f := g) (C := ε / s)
    (fun u hu => hd u (aS.trans hu.1)) (fun u hu => by
      have u0 : 0 < u := s0.trans_le hu.1
      have := hS' u (aS'.trans hu.1)
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos u0] at this
      rw [Real.norm_eq_abs, le_div_iff₀ s0]
      nlinarith [abs_nonneg (deriv g u), mul_le_mul_of_nonneg_right hu.1 (abs_nonneg (deriv g u))])
    (left_mem_Icc.2 b) (right_mem_Icc.2 b)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 b)] at q
  refine q.trans (le_of_eq ?_)
  field_simp

/-! ### Witnesses -/

/-- The sharp cut-off: no interaction at `q² ≤ m²`, Coulomb beyond. -/
def cut (s : ℝ) : ℝ := if s ≤ 1 then 0 else 1

lemma cut_meas : Measurable cut := Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma cut_regulator : Regulator cut := by
  refine regulator_of_eventually_one cut_meas ⟨1, fun s _ => ?_⟩ (S := 2) fun s hs => ?_
  · unfold cut; split_ifs <;> norm_num
  · unfold cut; rw [ite_eq_right (by linarith)]

lemma cut_zero : Tendsto cut (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
  unfold cut; rw [ite_eq_left hs.2.le]

lemma cut_mem : ∀ s : ℝ, 0 < s → 0 ≤ cut s ∧ cut s ≤ 1 := by
  intro s _
  unfold cut; split_ifs <;> norm_num

theorem same_ends_nonvacuous : ∃ (g : ℝ → ℝ) (_ : ℝ), Regulator g ∧ Tendsto g (𝓝[>] 0) (𝓝 0) ∧
    ∀ s, 0 < s → 0 ≤ g s ∧ g s ≤ 1 := ⟨cut, 0, cut_regulator, cut_zero, cut_mem⟩

/-- The sharp cut-off has the same limit points as Yukawa screening. -/
theorem same_ends_instance :
    LimitPoint cut (1 / 36) ∧ LimitPoint cut (5 / 72) ∧ ¬ LimitPoint cut 0 := by
  have h := same_ends cut_regulator cut_zero cut_mem
  refine ⟨(h _).2 (by norm_num), (h _).2 (by norm_num), fun x => ?_⟩
  have := (h _).1 x; norm_num at this

theorem interval_nonvacuous : ∃ (g : ℝ → ℝ) (g0 : ℝ), Regulator g ∧ Tendsto g (𝓝[>] 0) (𝓝 g0) :=
  ⟨cut, 0, cut_regulator, cut_zero⟩

theorem interval_instance : LimitPoint cut (5 / 72 - 0 / 24) := (interval cut_regulator cut_zero).2.1

theorem enclosure_nonvacuous : ∃ (g : ℝ → ℝ) (a b x : ℝ), Regulator g ∧
    (∀ s, 0 < s → a ≤ g s ∧ g s ≤ b) ∧ LimitPoint g x :=
  ⟨cut, 0, 1, _, cut_regulator, cut_mem, interval_instance⟩

theorem enclosure_instance : ¬ LimitPoint cut (1 / 10) := fun h => by
  have := (enclosure cut_regulator cut_mem h).2; norm_num at this

theorem limit_points_between_nonvacuous : ∃ (g : ℝ → ℝ) (g0 _x : ℝ), Regulator g ∧
    Tendsto g (𝓝[>] 0) (𝓝 g0) ∧ ∀ s, 0 < s → g0 ≤ g s ∧ g s ≤ 1 :=
  ⟨cut, 0, 0, cut_regulator, cut_zero, cut_mem⟩

/-- No regularization at all, `g = 1`: the only limit point is `1/36`. -/
theorem limit_points_between_instance :
    LimitPoint (fun _ => 1) (1 / 36) ∧ ¬ LimitPoint (fun _ => 1) (5 / 72) := by
  have r : Regulator fun _ => 1 := regulator_of_eventually_one measurable_const
    ⟨1, fun _ _ => by norm_num⟩ (S := 0) fun _ _ => rfl
  have h := limit_points_between r tendsto_const_nhds fun _ _ => ⟨le_rfl, le_rfl⟩
  refine ⟨(h _).2 (by norm_num), fun x => ?_⟩
  have := (h _).1 x; norm_num at this

theorem regulator_of_eventually_one_nonvacuous : ∃ (g : ℝ → ℝ) (S : ℝ), Measurable g ∧
    (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ ∀ s, S ≤ s → g s = 1 :=
  ⟨fun _ => 1, 0, measurable_const, ⟨1, fun _ _ => by norm_num⟩, fun _ _ => rfl⟩

theorem regulator_of_eventually_one_instance : Regulator fun _ => 1 :=
  regulator_of_eventually_one measurable_const ⟨1, fun _ _ => by norm_num⟩ (S := 0) fun _ _ => rfl

theorem regulator_of_deriv_nonvacuous : ∃ (g : ℝ → ℝ) (S : ℝ), Measurable g ∧
    (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ Tendsto g atTop (𝓝 1) ∧
    (∀ s, S ≤ s → DifferentiableAt ℝ g s) ∧ Tendsto (fun s => s * deriv g s) atTop (𝓝 0) :=
  ⟨fun _ => 1, 0, measurable_const, ⟨1, fun _ _ => by norm_num⟩, tendsto_const_nhds,
    fun _ _ => differentiableAt_const _, by simp⟩

theorem regulator_of_deriv_instance : Regulator fun _ => 1 :=
  regulator_of_deriv measurable_const ⟨1, fun _ _ => by norm_num⟩ tendsto_const_nhds (S := 0)
    (fun _ _ => differentiableAt_const _) (by simp)

end R14.E14C.Ends

#print axioms R14.E14C.Ends.interval
#print axioms R14.E14C.Ends.enclosure
#print axioms R14.E14C.Ends.limit_points_between
#print axioms R14.E14C.Ends.same_ends
#print axioms R14.E14C.Ends.regulator_of_eventually_one
#print axioms R14.E14C.Ends.regulator_of_deriv