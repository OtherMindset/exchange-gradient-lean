import LongTable.P_myb3rv25_mpctjv

/-!
Exchange gradient, file 4 of 6 (supporting): the potential of `f`, its bound by the height, and
the first part of the response reduced to an integral over the height and the squared distance from
the axis (`first_split`). `J`, `fk`, `occ`, `dist2` are in files 2 and 3.
-/

open intervalIntegral MeasureTheory Set Real Filter Topology
open scoped ENNReal
open R5.E5L.Sum (R G kap)

noncomputable section

set_option maxHeartbeats 800000

namespace R11.E11.Geo

instance : (volume : Measure ((ℝ × ℝ) × ℝ)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; infer_instance

/-- `r` times the screened potential of the unit ball at distance `r ≤ 1 + k`. -/
def hh (k m s : ℝ) : ℝ := ∫ y in (0:ℝ)..(2 + k) ^ 2, 2 * π * G s (√y) / (y + m ^ 2)

lemma sqrt_le_five {k y : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (hy : y ≤ (2 + k) ^ 2) : √y ≤ 5 / 2 := by
  rw [sqrt_le_left (by norm_num)]; nlinarith

lemma G_meas' (s : ℝ) : Measurable fun y => G s (√y) :=
  R5.E5L.Sum.G_cont.measurable.comp (by fun_prop : Measurable fun y : ℝ => (s, √y))

lemma hh_int {k m : ℝ} (m0 : 0 < m) (s : ℝ) :
    IntervalIntegrable (fun y => 2 * π * G s (√y) / (y + m ^ 2)) volume 0 ((2 + k) ^ 2) := by
  have m2 : 0 < m ^ 2 := by positivity
  have pp := pi_pos
  refine R5.E5L.Sum.ii_bdd (C := 2 * π * (1 / 4) / m ^ 2)
    (((G_meas' s).const_mul _).div (by fun_prop)) fun y hy => ?_
  rw [uIoc_of_le (sq_nonneg _)] at hy
  have g0 := R5.E5L.Sum.G_nonneg s (√y)
  rw [abs_of_nonneg (div_nonneg (by positivity) (by linarith [hy.1]))]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (R5.E5L.Sum.G_le _ _)
    (by positivity)) m2 (by linarith [hy.1])

lemma hh_nonneg {k m : ℝ} (m0 : 0 < m) (s : ℝ) : 0 ≤ hh k m s :=
  intervalIntegral.integral_nonneg (sq_nonneg _) fun y hy =>
    div_nonneg (mul_nonneg (by positivity) (R5.E5L.Sum.G_nonneg _ _))
      (by have := hy.1; positivity)

lemma len {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) : |(2 + k) ^ 2 - 0| ≤ 7 := by
  rw [sub_zero, abs_of_nonneg (sq_nonneg _)]; nlinarith

lemma hh_le {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) (s : ℝ) :
    hh k m s ≤ 2 * π * (1 / 4) / m ^ 2 * 7 := by
  have m2 : 0 < m ^ 2 := by positivity
  have pp := pi_pos
  have h := norm_integral_le_of_norm_le_const (a := 0) (b := (2 + k) ^ 2)
    (C := 2 * π * (1 / 4) / m ^ 2) (f := fun y => 2 * π * G s (√y) / (y + m ^ 2)) (fun y hy => by
      rw [uIoc_of_le (sq_nonneg _)] at hy
      have g0 := R5.E5L.Sum.G_nonneg s (√y)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (by linarith [hy.1]))]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (R5.E5L.Sum.G_le _ _)
        (by positivity)) m2 (by linarith [hy.1]))
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left (len k0 k1) (by positivity)))

lemma hh_lip {k m s t : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) (s0 : 0 ≤ s)
    (s1 : s ≤ 3 / 2) (t0 : 0 ≤ t) (t1 : t ≤ 3 / 2) :
    |hh k m s - hh k m t| ≤ 56 * π / m ^ 2 * |s - t| := by
  have m2 : 0 < m ^ 2 := by positivity
  have pp := pi_pos
  unfold hh
  rw [← intervalIntegral.integral_sub (hh_int m0 s) (hh_int m0 t)]
  have h := norm_integral_le_of_norm_le_const (a := 0) (b := (2 + k) ^ 2)
    (C := 8 * π / m ^ 2 * |s - t|)
    (f := fun y => 2 * π * G s (√y) / (y + m ^ 2) - 2 * π * G t (√y) / (y + m ^ 2)) (fun y hy => by
      rw [uIoc_of_le (sq_nonneg _)] at hy
      have g := R5.E5L.Sum.G_lip s0 s1 t0 t1 (sqrt_nonneg y) (sqrt_le_five k0 k1 hy.2)
      have p : 0 < y + m ^ 2 := by linarith [hy.1]
      rw [Real.norm_eq_abs, ← sub_div, ← mul_sub, abs_div, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * π), abs_of_pos p]
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left g (by positivity)) m2
        (by linarith [hy.1])).trans (le_of_eq (by ring)))
  refine h.trans ((mul_le_mul_of_nonneg_left (len k0 k1) (by positivity)).trans
    (le_of_eq (by ring)))

/-- The potential itself is Lipschitz in the squared distance. -/
lemma w_lip {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) : ∃ C, 0 ≤ C ∧
    ∀ a ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ b ∈ Icc (1 / 2 : ℝ) (3 / 2),
      |hh k m a / a - hh k m b / b| ≤ C * |a ^ 2 - b ^ 2| := by
  have pp := pi_pos
  refine ⟨56 * π / m ^ 2 * 2 + 2 * π * (1 / 4) / m ^ 2 * 7 * 4, by positivity, ?_⟩
  intro a ha b hb
  have a0 : 0 < a := by linarith [ha.1]
  have b0 : 0 < b := by linarith [hb.1]
  have l := hh_lip k0 k1 m0 a0.le ha.2 b0.le hb.2
  have e : hh k m a / a - hh k m b / b = (hh k m a - hh k m b) * a⁻¹
      + hh k m b * ((b - a) * (a⁻¹ * b⁻¹)) := by field_simp; ring
  have ia : a⁻¹ ≤ 2 := by rw [inv_le_comm₀ a0 two_pos]; linarith [ha.1]
  have ib : b⁻¹ ≤ 2 := by rw [inv_le_comm₀ b0 two_pos]; linarith [hb.1]
  have sq : |a - b| ≤ |a ^ 2 - b ^ 2| := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_pos (add_pos a0 b0)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [ha.1, hb.1])
  have i4 : a⁻¹ * b⁻¹ ≤ 4 := by
    have := mul_le_mul ia ib (inv_pos.2 b0).le two_pos.le; linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 a0), abs_of_nonneg (hh_nonneg m0 b),
    abs_of_pos (mul_pos (inv_pos.2 a0) (inv_pos.2 b0)), abs_sub_comm b a]
  have h1 := mul_le_mul l ia (inv_pos.2 a0).le (by positivity)
  have h2 := mul_le_mul (hh_le k0 k1 m0 b) (mul_le_mul_of_nonneg_left i4 (abs_nonneg (a - b)))
    (by positivity) (by positivity)
  calc _ ≤ _ := add_le_add h1 h2
    _ = (56 * π / m ^ 2 * 2 + 2 * π * (1 / 4) / m ^ 2 * 7 * 4) * |a - b| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sq (by positivity)

lemma occ_int : Integrable occ := by
  have b : Integrable (indicator (Icc ((-1, -1), -1) ((1, 1), 1) : Set ((ℝ × ℝ) × ℝ))
      fun _ => (1:ℝ)) := by
    refine (integrable_indicator_iff measurableSet_Icc).2 ?_
    exact integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  refine b.mono' occ_meas.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (occ_nonneg q)]
  by_cases h : q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2 < 1
  · rw [indicator_of_mem]
    · exact occ_le q
    · have x1 := abs_le_of_sq_le_sq' (show q.1.1 ^ 2 ≤ 1 ^ 2 by nlinarith [sq_nonneg q.1.2, sq_nonneg q.2]) zero_le_one
      have x2 := abs_le_of_sq_le_sq' (show q.1.2 ^ 2 ≤ 1 ^ 2 by nlinarith [sq_nonneg q.1.1, sq_nonneg q.2]) zero_le_one
      have x3 := abs_le_of_sq_le_sq' (show q.2 ^ 2 ≤ 1 ^ 2 by nlinarith [sq_nonneg q.1.1, sq_nonneg q.1.2]) zero_le_one
      exact ⟨⟨⟨x1.1, x2.1⟩, x3.1⟩, ⟨⟨x1.2, x2.2⟩, x3.2⟩⟩
  · unfold occ; rw [ite_eq_right h]; exact indicator_nonneg (fun _ _ => zero_le_one) _

/-- The real potential of the ball. -/
lemma ball_val {k m r : ℝ} {p : (ℝ × ℝ) × ℝ} (m0 : 0 < m)
    (h : 0 < p.1.1 ^ 2 + p.1.2 ^ 2) (r0 : 0 < r) (r1 : r ≤ 1 + k)
    (hr : r ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2) :
    ∫ q, occ q * (1 / (dist2 q p + m ^ 2)) = hh k m r / r := by
  have m2 : 0 < m ^ 2 := by positivity
  have pp := pi_pos
  have pos : ∀ q, 0 ≤ 1 / (dist2 q p + m ^ 2) := fun q => by
    have := dist2_nonneg q p; positivity
  have dm : Measurable fun q => dist2 q p := by unfold dist2; fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => mul_nonneg (occ_nonneg q) (pos q))
    (occ_meas.mul (by fun_prop)).aestronglyMeasurable]
  have e : (∫⁻ q, ENNReal.ofReal (occ q * (1 / (dist2 q p + m ^ 2))))
      = ∫⁻ q, ENNReal.ofReal (occ q) * V m (dist2 q p) :=
    lintegral_congr fun q => ENNReal.ofReal_mul (occ_nonneg q)
  rw [e, ball_pot m0 h r0 hr, cut (Y := (2 + k) ^ 2)]
  · have q : (∫⁻ y in Ioo 0 ((2 + k) ^ 2), V m y * ENNReal.ofReal (2 * π / r * G r (√y)))
        = ENNReal.ofReal (hh k m r / r) := by
      have h2 : hh k m r / r = ∫ y in (0:ℝ)..(2 + k) ^ 2, 2 * π * G r (√y) / (y + m ^ 2) / r := by
        unfold hh; rw [intervalIntegral.integral_div]
      have i := (hh_int (k := k) m0 r).div_const r
      rw [h2, intervalIntegral.integral_of_le (sq_nonneg _), integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg _)).1 i).mono_set
            Ioo_subset_Ioc_self)
          ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy =>
            div_nonneg (div_nonneg (mul_nonneg (by positivity) (R5.E5L.Sum.G_nonneg _ _))
              (by have := hy.1; positivity)) r0.le))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      have y0 := hy.1
      rw [V, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    rw [q, ENNReal.toReal_ofReal (div_nonneg (hh_nonneg m0 r) r0.le)]
  · intro y hy
    have Q : 2 + k ≤ √y := le_sqrt_of_sq_le hy
    have z : G r (√y) = 0 := by
      unfold G
      rw [max_eq_left, mul_zero]
      have : 1 ≤ (r - √y) ^ 2 := by nlinarith
      linarith [min_le_left (1 : ℝ) ((r + √y) ^ 2)]
    rw [z, mul_zero, ENNReal.ofReal_zero, mul_zero]

/-- The potential of `f`. -/
def Fk (k m : ℝ) (q : (ℝ × ℝ) × ℝ) : ℝ := ∫ q', fk k q' * (1 / (dist2 q' q + m ^ 2))

lemma pot_int {m : ℝ} (m0 : 0 < m) {g : (ℝ × ℝ) × ℝ → ℝ} (gi : Integrable g) (q) :
    Integrable fun q' => g q' * (1 / (dist2 q' q + m ^ 2)) := by
  have m2 : 0 < m ^ 2 := by positivity
  have dm : Measurable fun q' => dist2 q' q := by unfold dist2; fun_prop
  refine gi.mul_bdd (c := 1 / m ^ 2) (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun q' => ?_)
  have := dist2_nonneg q' q
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le m2 (by linarith)

lemma Fk_eq {k m : ℝ} (m0 : 0 < m) (q : (ℝ × ℝ) × ℝ) : Fk k m q
    = (∫ p, occ p * (1 / (dist2 p (q.1, q.2 - k / 2) + m ^ 2)))
      - ∫ p, occ p * (1 / (dist2 p (q.1, q.2 + k / 2) + m ^ 2)) := by
  have t : ∀ c : ℝ, Integrable (fun p : (ℝ × ℝ) × ℝ => occ (p.1, p.2 + c)) ∧
      ∫ p, occ (p.1, p.2 + c) * (1 / (dist2 p q + m ^ 2))
        = ∫ p, occ p * (1 / (dist2 p (q.1, q.2 + c) + m ^ 2)) := by
    intro c
    constructor
    · have := occ_int.comp_add_right (((0:ℝ), (0:ℝ)), c)
      refine this.congr (ae_of_all _ fun p => ?_)
      simp only [Prod.add_def, add_zero]
    · rw [← integral_add_right_eq_self
        (fun p => occ p * (1 / (dist2 p (q.1, q.2 + c) + m ^ 2))) (((0:ℝ), (0:ℝ)), c)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [Prod.add_def, add_zero, dist2, add_sub_add_right_eq_sub]
  obtain ⟨i1, e1⟩ := t (-(k / 2))
  obtain ⟨i2, e2⟩ := t (k / 2)
  simp only [← sub_eq_add_neg] at i1 e1
  rw [← e1, ← e2, ← integral_sub (pot_int m0 i1 q) (pot_int m0 i2 q)]
  unfold Fk fk
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only; ring

lemma fk_int (k : ℝ) : Integrable (fk k) := by
  have a := occ_int.comp_add_right (((0:ℝ), (0:ℝ)), -(k / 2))
  have b := occ_int.comp_add_right (((0:ℝ), (0:ℝ)), k / 2)
  refine (a.sub b).congr (ae_of_all _ fun p => ?_)
  simp only [fk, Pi.sub_apply, Prod.add_def, add_zero, sub_eq_add_neg]

/-! ### Height and squared distance from the axis -/

def Ps (q : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (q.2, q.1.1 ^ 2 + q.1.2 ^ 2)

lemma Ps_meas : Measurable Ps := by unfold Ps; fun_prop

lemma Ps_map : Measure.map Ps volume
    = ENNReal.ofReal π • (volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ))) := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply Ps_meas hS, Measure.smul_apply, ← lintegral_indicator_one (Ps_meas hS),
    cyl (H := (Ps ⁻¹' S).indicator 1) (measurable_one.indicator (Ps_meas hS)),
    Measure.prod_apply hS, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  have Sz : MeasurableSet (Prod.mk z ⁻¹' S) := measurable_prodMk_left hS
  rw [← lintegral_indicator_one Sz, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have e : ∀ t, (Ps ⁻¹' S).indicator (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) (pt s t z)
      = (Prod.mk z ⁻¹' S).indicator (1 : ℝ → ℝ≥0∞) s := by
    intro t
    have : Ps (pt s t z) = (z, s) := by unfold Ps pt; simp only [pt_sq (le_of_lt hs)]
    by_cases h : (z, s) ∈ S
    · rw [indicator_of_mem (show pt s t z ∈ Ps ⁻¹' S by rw [mem_preimage, this]; exact h),
        indicator_of_mem (show s ∈ Prod.mk z ⁻¹' S from h)]; rfl
    · rw [indicator_of_notMem (show pt s t z ∉ Ps ⁻¹' S by rw [mem_preimage, this]; exact h),
        indicator_of_notMem (show s ∉ Prod.mk z ⁻¹' S from h)]
  show (∫⁻ t in Ioo (-π) π, ENNReal.ofReal (1 / 2) * (Ps ⁻¹' S).indicator 1 (pt s t z)) = _
  rw [lintegral_congr fun t => by rw [e t]]
  rw [setLIntegral_const, Real.volume_Ioo, mul_right_comm, ← ENNReal.ofReal_mul (by norm_num)]
  congr 2; ring

/-- The ball potential as a function of the squared distance. -/
def W (k m σ : ℝ) : ℝ := hh k m (√σ) / √σ

lemma hh_meas (k m : ℝ) : Measurable (hh k m) := by
  unfold hh
  simp_rw [intervalIntegral.integral_of_le (sq_nonneg (2 + k))]
  refine (StronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 ((2 + k) ^ 2)))
    (f := fun w : ℝ × ℝ => 2 * π * G w.1 (√w.2) / (w.2 + m ^ 2)) ?_).measurable
  have : Measurable fun w : ℝ × ℝ => G w.1 (√w.2) :=
    R5.E5L.Sum.G_cont.measurable.comp (by fun_prop : Measurable fun w : ℝ × ℝ => (w.1, √w.2))
  exact ((this.const_mul _).div (by fun_prop)).stronglyMeasurable

lemma W_meas (k m : ℝ) : Measurable (W k m) := by
  unfold W; exact ((hh_meas k m).comp (by fun_prop)).div (by fun_prop)

/-- `f/z` in the variables height, squared distance from the axis. -/
def jj (k : ℝ) (w : ℝ × ℝ) : ℝ := ((if w.2 + (w.1 - k / 2) ^ 2 < 1 then 1 else 0)
  - (if w.2 + (w.1 + k / 2) ^ 2 < 1 then 1 else 0)) / w.1

lemma J_Ps (k : ℝ) (q) : J k q = jj k (Ps q) := rfl

lemma jj_meas (k : ℝ) : Measurable (jj k) := by
  unfold jj
  refine ((Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
    measurable_const).sub (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    measurable_const measurable_const)).div measurable_fst

/-- Where the weight does not vanish both distances are near `1`, on either side of it. -/
lemma near {k z s : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (s0 : 0 < s) (h : jj k (z, s) ≠ 0) :
    (√(s + (z - k / 2) ^ 2) ∈ Icc (1 / 2) (1 + k) ∧ √(s + (z + k / 2) ^ 2) ∈ Icc (1 / 2) (1 + k))
    ∧ |s + (z - k / 2) ^ 2 - 1| ≤ 2 * k * |z| ∧ |s + (z + k / 2) ^ 2 - 1| ≤ 2 * k * |z| := by
  have pa : 0 ≤ s + (z - k / 2) ^ 2 := by positivity
  have pb : 0 ≤ s + (z + k / 2) ^ 2 := by positivity
  have a2 := sq_sqrt pa
  have b2 := sq_sqrt pb
  have a0 := sqrt_nonneg (s + (z - k / 2) ^ 2)
  have b0 := sqrt_nonneg (s + (z + k / 2) ^ 2)
  have za : |z - k / 2| ≤ √(s + (z - k / 2) ^ 2) := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith)
  have zb : |z + k / 2| ≤ √(s + (z + k / 2) ^ 2) := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith)
  set a := √(s + (z - k / 2) ^ 2)
  set b := √(s + (z + k / 2) ^ 2)
  have ba : b ≤ a + k := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by linarith))
    nlinarith [(abs_le.1 za).2]
  have ab : a ≤ b + k := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by linarith))
    nlinarith [(abs_le.1 zb).1]
  have dif : s + (z + k / 2) ^ 2 = s + (z - k / 2) ^ 2 + 2 * k * z := by ring
  unfold jj at h
  simp only at h
  have zl := le_abs_self z
  have zl' := neg_abs_le z
  by_cases h1 : s + (z - k / 2) ^ 2 < 1 <;> by_cases h2 : s + (z + k / 2) ^ 2 < 1
  · simp [h1, h2] at h
  · have x1 : a < 1 := by nlinarith
    have x2 : 1 ≤ b := by nlinarith
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, abs_le.2 ⟨?_, ?_⟩,
      abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith
  · have x1 : b < 1 := by nlinarith
    have x2 : 1 ≤ a := by nlinarith
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, abs_le.2 ⟨?_, ?_⟩,
      abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith
  · simp [h1, h2] at h

lemma ae_off : ∀ᵐ q : (ℝ × ℝ) × ℝ, 0 < q.1.1 ^ 2 + q.1.2 ^ 2 := by
  have h : ∀ᵐ w ∂(Measure.map Ps volume), 0 < w.2 := by
    rw [Ps_map]
    refine Measure.ae_smul_measure ?_ _
    refine (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := volume.restrict (Ioi (0:ℝ)))).ae ?_
    exact ae_restrict_mem measurableSet_Ioi
  exact ae_of_ae_map Ps_meas.aemeasurable h

/-- The potential of `f` in closed form, and its bound. -/
lemma Fk_ae {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    ∀ᵐ q, J k q ≠ 0 → Fk k m q
      = W k m ((Ps q).2 + ((Ps q).1 - k / 2) ^ 2) - W k m ((Ps q).2 + ((Ps q).1 + k / 2) ^ 2) := by
  filter_upwards [ae_off] with q hq hJ
  have s0 : 0 < (Ps q).2 := hq
  obtain ⟨⟨h1, h2⟩, -⟩ := near k0 k1 s0 (show jj k ((Ps q).1, (Ps q).2) ≠ 0 from hJ)
  rw [Fk_eq m0, ball_val m0 (p := (q.1, q.2 - k / 2)) hq (by linarith [h1.1]) h1.2
    (sq_sqrt (by positivity)), ball_val m0 (p := (q.1, q.2 + k / 2)) hq (by linarith [h2.1]) h2.2
    (sq_sqrt (by positivity))]
  rfl

/-- One of the two halves: `u(σ) = W(σ) - W(1)` divided by `z`, weighted. -/
def gg (k m c : ℝ) (w : ℝ × ℝ) : ℝ := jj k w * ((W k m (w.2 + (w.1 + c) ^ 2) - W k m 1) / w.1)

lemma gg_meas (k m c : ℝ) : Measurable (gg k m c) := by
  unfold gg
  exact (jj_meas k).mul ((((W_meas k m).comp (by fun_prop)).sub_const _).div measurable_fst)

/-- The measure on (height, squared distance from the axis). -/
abbrev μ₂ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ)))

lemma jj_int {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) : Integrable (jj k) μ₂ := by
  have h : Integrable (jj k) (Measure.map Ps volume) :=
    (integrable_map_measure (jj_meas k).aestronglyMeasurable Ps_meas.aemeasurable).2 (J_int k0 k1)
  rw [Ps_map] at h
  exact (integrable_smul_measure (ENNReal.ofReal_pos.2 pi_pos).ne' ENNReal.ofReal_ne_top).1 h

lemma W_bd {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) : ∃ C, 0 ≤ C ∧
    ∀ z s, 0 < s → jj k (z, s) ≠ 0 →
      |(W k m (s + (z - k / 2) ^ 2) - W k m 1) / z| ≤ C ∧
      |(W k m (s + (z + k / 2) ^ 2) - W k m 1) / z| ≤ C := by
  obtain ⟨C, C0, hC⟩ := w_lip k0 k1 m0
  refine ⟨C * (2 * k), by positivity, fun z s s0 h => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := near k0 k1 s0 h
  have z0 : z ≠ 0 := by rintro rfl; simp [jj] at h
  have fin : ∀ σ, 0 ≤ σ → √σ ∈ Icc (1 / 2) (1 + k) → |σ - 1| ≤ 2 * k * |z| →
      |(W k m σ - W k m 1) / z| ≤ C * (2 * k) := by
    intro σ σ0 a b
    have := hC (√σ) ⟨a.1, a.2.trans (by linarith)⟩ 1 ⟨by norm_num, by norm_num⟩
    rw [sq_sqrt σ0, one_pow] at this
    rw [abs_div, div_le_iff₀ (abs_pos.2 z0)]
    unfold W
    rw [sqrt_one]
    calc _ ≤ _ := this
      _ ≤ C * (2 * k * |z|) := mul_le_mul_of_nonneg_left b C0
      _ = _ := by ring
  exact ⟨fin _ (by positivity) h1 h3, fin _ (by positivity) h2 h4⟩

lemma ae_pos : ∀ᵐ w ∂μ₂, 0 < w.2 :=
  (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := volume.restrict (Ioi (0:ℝ)))).ae (ae_restrict_mem measurableSet_Ioi)

lemma gg_int {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    Integrable (gg k m (-(k / 2))) μ₂ ∧ Integrable (gg k m (k / 2)) μ₂ := by
  obtain ⟨C, C0, hC⟩ := W_bd k0 k1 m0
  have gen : ∀ c, (∀ z s, 0 < s → jj k (z, s) ≠ 0 →
      |(W k m (s + (z + c) ^ 2) - W k m 1) / z| ≤ C) → Integrable (gg k m c) μ₂ := by
    intro c h
    refine ((jj_int k0 k1).norm.const_mul C).mono' (gg_meas k m c).aestronglyMeasurable ?_
    filter_upwards [ae_pos] with w hw
    unfold gg
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
    by_cases j : jj k w = 0
    · rw [j, abs_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (h w.1 w.2 hw j) (abs_nonneg _)
  exact ⟨gen _ fun z s s0 h => by rw [← sub_eq_add_neg]; exact (hC z s s0 h).1,
    gen _ fun z s s0 h => (hC z s s0 h).2⟩

/-- Shear: `σ = s + φ(z)`. -/
lemma shear {φ : ℝ → ℝ} (hφ : Measurable φ) {K : ℝ × ℝ → ℝ} (hK : Measurable K) :
    (Integrable (fun w : ℝ × ℝ => K (w.1, w.2 + φ w.1)) → Integrable K) ∧
    ∫ w : ℝ × ℝ, K (w.1, w.2 + φ w.1) = ∫ w, K w := by
  have mp : MeasurePreserving (fun w : ℝ × ℝ => (w.1, w.2 + φ w.1)) volume volume := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun z s => s + φ z) (by fun_prop) (ae_of_all _ fun z => ?_)
    exact map_add_right_eq_self volume (φ z)
  constructor
  · intro h
    exact (mp.integrable_comp hK.aestronglyMeasurable).1 h
  · conv_rhs => rw [← mp.map_eq]
    rw [integral_map mp.measurable.aemeasurable hK.aestronglyMeasurable]

/-- **The first part of the response, before the angular integral is reordered.** -/
lemma first_split {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    ∫ q, J k q * (Fk k m q / q.2)
      = 2 * π * ((∫ w in Ioi 0 ×ˢ Ioi 0, gg k m (-(k / 2)) w)
          - ∫ w in Ioi 0 ×ˢ Ioi 0, gg k m (k / 2) w) := by
  obtain ⟨i1, i2⟩ := gg_int k0 k1 m0
  set g : ℝ × ℝ → ℝ := fun w => gg k m (-(k / 2)) w - gg k m (k / 2) w with hg
  have gi : Integrable g μ₂ := i1.sub i2
  have gm : Measurable g := (gg_meas _ _ _).sub (gg_meas _ _ _)
  have e1 : ∫ q, J k q * (Fk k m q / q.2) = ∫ q, g (Ps q) := by
    refine integral_congr_ae ?_
    filter_upwards [Fk_ae k0 k1 m0] with q hq
    simp only [hg, gg, ← J_Ps, ← mul_sub]
    by_cases j : J k q = 0
    · rw [j, zero_mul, zero_mul]
    · rw [hq j, ← sub_eq_add_neg]
      show _ = J k q * (_ / q.2 - _ / q.2)
      ring
  rw [e1, ← integral_map (φ := Ps) Ps_meas.aemeasurable gm.aestronglyMeasurable, Ps_map,
    MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal pi_pos.le, smul_eq_mul, integral_prod _ gi]
  have even : ∀ z s, g (-z, s) = g (z, s) := by
    intro z s
    have a1 : (-z - k / 2) ^ 2 = (z + k / 2) ^ 2 := by ring
    have a2 : (-z + k / 2) ^ 2 = (z - k / 2) ^ 2 := by ring
    simp only [hg, gg, jj, ← sub_eq_add_neg, a1, a2]
    by_cases z0 : z = 0
    · simp [z0]
    field_simp
    ring
  have e2 : (∫ z, ∫ s in Ioi (0:ℝ), g (z, s)) = 2 * ∫ z in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), g (z, s) := by
    rw [← integral_comp_abs (f := fun z => ∫ s in Ioi (0:ℝ), g (z, s))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    rcases abs_choice z with h | h
    · simp only [h]
    · simp only [h, even]
  have res : ∀ {f : ℝ × ℝ → ℝ}, Integrable f μ₂ → IntegrableOn f (Ioi 0 ×ˢ Ioi 0) := by
    intro f hf
    have := hf.integrableOn (s := Ioi (0:ℝ) ×ˢ univ)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict,
      ← Measure.volume_eq_prod] at this
  rw [e2, ← integral_sub (res i1) (res i2)]
  have := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) g
    (s := Ioi 0) (t := Ioi 0) (res gi)
  rw [← Measure.volume_eq_prod] at this
  rw [← this]
  ring

theorem first_split_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m :=
  ⟨1 / 2, 1, by norm_num, le_rfl, one_pos⟩

end R11.E11.Geo

#print axioms R11.E11.Geo.first_split