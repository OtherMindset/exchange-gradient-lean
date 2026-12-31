import LongTable.P_myb3nq2p_dclhz6

/-!
Exchange gradient, file 3 of 6 (supporting): the cross term of the response, as the integral of
the sphere overlap `kap` against `1/(y+m²)` (`cross_real`, `E2_val`). `lune`, `occ`, `fk`, `V`,
`dist2` are in file 2; `R`, `G`, `kap`, `TB` are the definitions of my9kwrr2-gbc57d.
-/

open intervalIntegral MeasureTheory Set Real Filter Topology
open scoped ENNReal
open R5.E5L.Sum (R G kap)

noncomputable section

set_option maxHeartbeats 800000

namespace R11.E11.Geo

lemma shiftI (c A : ℝ) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ z in Ioo (c - A) (c + A), φ z = ∫⁻ w in Ioo (-A) A, φ (w + c) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_add_right_eq_self _ c]
  refine lintegral_congr fun w => ?_
  have i : w + c ∈ Ioo (c - A) (c + A) ↔ w ∈ Ioo (-A) A := by
    simp only [mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [indicator_apply, i]

/-- The potential of a sphere whose centre is at height `c`. -/
lemma sphere_pot {c A r m : ℝ} {p : (ℝ × ℝ) × ℝ} (A0 : 0 < A) (m0 : 0 < m)
    (h : 0 < p.1.1 ^ 2 + p.1.2 ^ 2) (r0 : 0 < r)
    (hr : r ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 + (p.2 - c) ^ 2) :
    (∫⁻ z in Ioo (c - A) (c + A), ∫⁻ t in Ioo (-π) π, V m (dist2 (pt (A ^ 2 - (z - c) ^ 2) t z) p))
      = ENNReal.ofReal (π / r) * ∫⁻ y in Ioo ((A - r) ^ 2) ((A + r) ^ 2), V m y := by
  rw [shiftI]
  unfold V
  rw [← sph A0 h r0 hr m0]
  unfold dsq dist2 pt
  simp only [add_sub_cancel_right]
  refine lintegral_congr fun w => lintegral_congr fun t => ?_
  rw [show w + c - p.2 = w - (p.2 - c) by ring]

/-- Two spheres, centres `x`, `x'` on the axis: the potential between them, as an integral over
the squared distance. -/
lemma pair {k m x x' : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m)
    (hx : x ∈ Ioo (-(k / 2)) (k / 2)) (hx' : x' ∈ Ioo (-(k / 2)) (k / 2)) (ne : x ≠ x') :
    (∫⁻ z in Ioo (x - R k x) (x + R k x), ∫⁻ t in Ioo (-π) π,
      ∫⁻ z' in Ioo (x' - R k x') (x' + R k x'), ∫⁻ t' in Ioo (-π) π,
        V m (dist2 (pt (R k x' ^ 2 - (z' - x') ^ 2) t' z') (pt (R k x ^ 2 - (z - x) ^ 2) t z)))
      = ENNReal.ofReal (4 * π ^ 2) * ∫⁻ y in Ioi (0:ℝ), V m y * ENNReal.ofReal (kap k x x' (√y)) := by
  have Vm := V_meas m
  have pp := pi_pos
  set A := R k x with hA
  set B := R k x' with hB
  have A0 : 0 < A := R_pos k0 k1 x
  have B0 : 0 < B := R_pos k0 k1 x'
  set d := x - x' with hd
  have d0 : d ≠ 0 := sub_ne_zero.2 ne
  have ad := abs_pos.2 d0
  have dA : |d| < A := by
    refine lt_of_lt_of_le (b := 1 / 2) (abs_lt.2 ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩) ?_
    linarith [(R5.E5L.Sum.R_bounds k0 k1 hx.1.le hx.2.le).1]
  set r : ℝ → ℝ := fun w => √(A ^ 2 + d ^ 2 + 2 * w * d) with hr
  have rm : Measurable r := by rw [hr]; fun_prop
  have pos : ∀ w ∈ Ioo (-A) A, 0 < A ^ 2 + d ^ 2 + 2 * w * d := by
    intro w hw
    have : |w * d| ≤ A * |d| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_lt.2 hw).le ad.le
    have := (abs_le.1 this).1
    nlinarith [mul_pos (sub_pos.2 dA) (sub_pos.2 dA), sq_abs d]
  rw [shiftI]
  have e : ∀ w ∈ Ioo (-A) A, (∫⁻ t in Ioo (-π) π,
      ∫⁻ z' in Ioo (x' - B) (x' + B), ∫⁻ t' in Ioo (-π) π,
        V m (dist2 (pt (B ^ 2 - (z' - x') ^ 2) t' z') (pt (A ^ 2 - (w + x - x) ^ 2) t (w + x))))
      = ENNReal.ofReal (2 * π ^ 2) * ∫⁻ y, (if y ∈ Ioo ((B - r w) ^ 2) ((B + r w) ^ 2) then
          V m y * ENNReal.ofReal (1 / r w) else 0) := by
    intro w hw
    have r0 : 0 < r w := sqrt_pos.2 (pos w hw)
    have r2 : r w ^ 2 = A ^ 2 + d ^ 2 + 2 * w * d := sq_sqrt (pos w hw).le
    have w2 : 0 < A ^ 2 - w ^ 2 := by nlinarith [hw.1, hw.2]
    have c : ∀ t, (∫⁻ z' in Ioo (x' - B) (x' + B), ∫⁻ t' in Ioo (-π) π,
        V m (dist2 (pt (B ^ 2 - (z' - x') ^ 2) t' z') (pt (A ^ 2 - (w + x - x) ^ 2) t (w + x))))
        = ENNReal.ofReal (π / r w) * ∫⁻ y in Ioo ((B - r w) ^ 2) ((B + r w) ^ 2), V m y := by
      intro t
      rw [add_sub_cancel_right]
      have q := pt_sq w2.le t
      refine sphere_pot B0 m0 ?_ r0 ?_
      · unfold pt; simp only; rw [q]; exact w2
      · unfold pt; simp only; rw [q, r2, show w + x - x' = w + d by rw [hd]; ring]; ring
    simp_rw [c]
    rw [setLIntegral_const, Real.volume_Ioo, mul_comm _ (ENNReal.ofReal (π - -π)), ← mul_assoc,
      ← ENNReal.ofReal_mul (by linarith), show (π - -π) * (π / r w) = 2 * π ^ 2 * (1 / r w) by ring,
      ENNReal.ofReal_mul (by positivity), mul_assoc, ← lintegral_const_mul _ Vm,
      ← lintegral_indicator measurableSet_Ioo]
    congr 1
    refine lintegral_congr fun y => ?_
    simp only [indicator_apply, mul_comm]
  have Fm : Measurable fun q : ℝ × ℝ => (if q.2 ∈ Ioo ((B - r q.1) ^ 2) ((B + r q.1) ^ 2) then
          V m q.2 * ENNReal.ofReal (1 / r q.1) else 0) := by
    refine Measurable.ite ?_ ((Vm.comp measurable_snd).mul (by fun_prop)) measurable_const
    exact (measurableSet_lt (f := fun w : ℝ × ℝ => (B - r w.1) ^ 2) (by fun_prop)
      measurable_snd).inter (measurableSet_lt (g := fun w : ℝ × ℝ => (B + r w.1) ^ 2)
        measurable_snd (by fun_prop))
  rw [setLIntegral_congr_fun measurableSet_Ioo e, lintegral_const_mul _
    (Measurable.lintegral_prod_right' (ν := volume) Fm),
    lintegral_lintegral_swap Fm.aemeasurable,
    show 4 * π ^ 2 = 2 * π ^ 2 * 2 by ring,
    ENNReal.ofReal_mul (p := 2 * π ^ 2) (q := 2) (by positivity), mul_assoc (ENNReal.ofReal _),
    ← lintegral_indicator measurableSet_Ioi]
  congr 1
  rw [← lintegral_const_mul' (ENNReal.ofReal 2) _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  by_cases y0 : 0 < y
  · rw [indicator_of_mem (mem_Ioi.2 y0)]
    have c : ∀ w ∈ Ioo (-A) A, (if y ∈ Ioo ((B - r w) ^ 2) ((B + r w) ^ 2) then
          V m y * ENNReal.ofReal (1 / r w) else 0)
        = V m y * (if |B - √y| < √(A ^ 2 + d ^ 2 + 2 * w * d) ∧
            √(A ^ 2 + d ^ 2 + 2 * w * d) < B + √y
          then ENNReal.ofReal (1 / √(A ^ 2 + d ^ 2 + 2 * w * d)) else 0) := by
      intro w hw
      simp only [tri B0 (sqrt_pos.2 (pos w hw)) y0, hr, mul_ite, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo c,
      lintegral_const_mul' _ _ (show V m y ≠ ⊤ from ENNReal.ofReal_ne_top),
      sweep A0 d0 dA, mul_left_comm, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    unfold kap
    rw [← hA, ← hB, ← hd]
    set X := min (A + |d|) (B + √y) - max (A - |d|) |B - √y|
    rcases le_total 0 X with h | h
    · rw [max_eq_right h]; congr 1; field_simp
    · rw [max_eq_left h, zero_div, mul_zero, ENNReal.ofReal_zero]
      exact ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg h ad.le)
  · rw [indicator_of_notMem (by simpa using y0), mul_zero]
    have : ∀ w, (if y ∈ Ioo ((B - r w) ^ 2) ((B + r w) ^ 2) then
          V m y * ENNReal.ofReal (1 / r w) else 0) = 0 := fun u =>
      ite_eq_right fun h => y0 (lt_of_le_of_lt (sq_nonneg _) h.1)
    rw [lintegral_congr this, lintegral_zero]

lemma occ_nonneg (q) : 0 ≤ occ q := by unfold occ; split <;> norm_num
lemma occ_le (q) : occ q ≤ 1 := by unfold occ; split <;> norm_num

/-- `f/z`, a nonnegative weight. -/
def J (k : ℝ) (q : (ℝ × ℝ) × ℝ) : ℝ := fk k q / q.2

lemma J_meas (k : ℝ) : Measurable (J k) := (fk_meas k).div measurable_snd

lemma J_nonneg {k : ℝ} (k0 : 0 < k) (q) : 0 ≤ J k q := by
  unfold J fk
  rcases le_total 0 q.2 with h | h
  · refine div_nonneg (sub_nonneg.2 ?_) h
    unfold occ
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by simp only at h1 ⊢; nlinarith [mul_nonneg k0.le h]) h2
    · norm_num
    · exact le_rfl
  · refine div_nonneg_of_nonpos (sub_nonpos.2 ?_) h
    unfold occ
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by simp only at h1 ⊢; nlinarith [mul_nonneg k0.le (neg_nonneg.2 h)]) h2
    · norm_num
    · exact le_rfl

/-- The weight has finite mass. -/
lemma J_mass {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) : ∫⁻ q, ENNReal.ofReal (J k q) < ⊤ := by
  have l := lune k0 k1 (H := fun _ => 1) measurable_const
  simp only [mul_one] at l
  show ∫⁻ q, ENNReal.ofReal (fk k q / q.2) < ⊤
  rw [l]
  have b : ∀ x ∈ Ioo (-(k / 2)) (k / 2), (∫⁻ z in Ioo (x - R k x) (x + R k x),
      ∫⁻ t in Ioo (-π) π, (1 : ℝ≥0∞)) ≤ ENNReal.ofReal (2 * π) * ENNReal.ofReal 2 := by
    intro x hx
    rw [setLIntegral_const, setLIntegral_const, one_mul, Real.volume_Ioo, Real.volume_Ioo]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal ?_)
    linarith [(R5.E5L.Sum.R_bounds k0 k1 hx.1.le hx.2.le).2]
  refine (setLIntegral_mono' measurableSet_Ioo b).trans_lt ?_
  rw [setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top

lemma J_int {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) : Integrable (J k) :=
  ⟨(J_meas k).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (J_nonneg k0))]; exact J_mass k0 k1⟩

lemma kapE_meas (k : ℝ) : Measurable fun w : (ℝ × ℝ) × ℝ =>
    ENNReal.ofReal (kap k w.1.1 w.1.2 (√w.2)) :=
  ((R5.E5L.Sum.kap_meas k).comp
    (by fun_prop : Measurable fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.1.2, √w.2))).ennreal_ofReal

/-- The cross term, by spheres. -/
lemma cross {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    ∫⁻ q, ENNReal.ofReal (J k q) * ∫⁻ q', ENNReal.ofReal (J k q') * V m (dist2 q' q)
      = ENNReal.ofReal (4 * π ^ 2) * ∫⁻ y in Ioi (0:ℝ), V m y *
          ∫⁻ x in Ioo (-(k / 2)) (k / 2), ∫⁻ x' in Ioo (-(k / 2)) (k / 2),
            ENNReal.ofReal (kap k x x' (√y)) := by
  have Vm := V_meas m
  have Jm := (J_meas k).ennreal_ofReal
  set I := Ioo (-(k / 2)) (k / 2) with hI
  set Φ : ℝ → (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun x' q => ∫⁻ z' in Ioo (x' - R k x') (x' + R k x'),
    ∫⁻ t' in Ioo (-π) π, V m (dist2 (pt (R k x' ^ 2 - (z' - x') ^ 2) t' z') q) with hΦ
  have e1 : ∀ q, (∫⁻ q', ENNReal.ofReal (J k q') * V m (dist2 q' q)) = ∫⁻ x' in I, Φ x' q :=
    fun q => lune k0 k1 (H := fun q' => V m (dist2 q' q)) (Vm.comp (by unfold dist2; fun_prop))
  have Φm : Measurable fun w : ℝ × ((ℝ × ℝ) × ℝ) => Φ w.1 w.2 := by
    have m1 : Measurable fun w : ((ℝ × ((ℝ × ℝ) × ℝ)) × ℝ) × ℝ =>
        V m (dist2 (pt (R k w.1.1.1 ^ 2 - (w.1.2 - w.1.1.1) ^ 2) w.2 w.1.2) w.1.1.2) := by
      refine Vm.comp ?_
      unfold dist2 pt
      have := R_meas k
      fun_prop
    have m2 : Measurable fun w : (ℝ × ((ℝ × ℝ) × ℝ)) × ℝ => ∫⁻ t' in Ioo (-π) π,
        V m (dist2 (pt (R k w.1.1 ^ 2 - (w.2 - w.1.1) ^ 2) t' w.2) w.1.2) :=
      Measurable.lintegral_prod_right' (ν := volume.restrict (Ioo (-π) π)) m1
    have S : MeasurableSet {w : (ℝ × ((ℝ × ℝ) × ℝ)) × ℝ |
        w.2 ∈ Ioo (w.1.1 - R k w.1.1) (w.1.1 + R k w.1.1)} := by
      have := R_meas k
      exact (measurableSet_lt (f := fun w : (ℝ × ((ℝ × ℝ) × ℝ)) × ℝ => w.1.1 - R k w.1.1)
        (by fun_prop) measurable_snd).inter (measurableSet_lt
          (g := fun w : (ℝ × ((ℝ × ℝ) × ℝ)) × ℝ => w.1.1 + R k w.1.1) measurable_snd (by fun_prop))
    have m3 := Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) (m2.indicator S)
    refine (congrArg Measurable ?_).mp m3
    funext w
    rw [hΦ]
    simp only
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun z => ?_
    simp only [indicator_apply, mem_ofPred_eq]
  have e2 : ∀ q, ENNReal.ofReal (J k q) * (∫⁻ x' in I, Φ x' q)
      = ∫⁻ x' in I, ENNReal.ofReal (J k q) * Φ x' q := fun q =>
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp_rw [e1, e2]
  rw [lintegral_lintegral_swap ((Jm.comp measurable_fst).mul
    (Φm.comp measurable_swap)).aemeasurable]
  have e3 : ∀ x' ∈ I, (∫⁻ q, ENNReal.ofReal (J k q) * Φ x' q)
      = ∫⁻ x in I, ENNReal.ofReal (4 * π ^ 2) *
          ∫⁻ y in Ioi (0:ℝ), V m y * ENNReal.ofReal (kap k x x' (√y)) := by
    intro x' hx'
    have h := lune k0 k1 (H := Φ x') (Φm.comp measurable_prodMk_left)
    refine h.trans ?_
    refine setLIntegral_congr_fun_ae measurableSet_Ioo ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume x'] with x ne hx
    exact pair k0 k1 m0 hx hx' ne
  have K3 : Measurable fun w : (ℝ × ℝ) × ℝ => V m w.2 * ENNReal.ofReal (kap k w.1.1 w.1.2 (√w.2)) :=
    (Vm.comp measurable_snd).mul (kapE_meas k)
  have K2 : Measurable fun w : ℝ × ℝ => ∫⁻ y in Ioi (0:ℝ),
      V m y * ENNReal.ofReal (kap k w.1 w.2 (√y)) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ))) K3
  rw [setLIntegral_congr_fun measurableSet_Ioo e3, lintegral_lintegral_swap
    ((K2.comp measurable_swap).const_mul _).aemeasurable]
  rw [pull (F := fun x x' => ∫⁻ y in Ioi (0:ℝ), V m y * ENNReal.ofReal (kap k x x' (√y))) K2]
  congr 1
  -- `y` outside
  have s1 : ∀ x, (∫⁻ x' in I, ∫⁻ y in Ioi (0:ℝ), V m y * ENNReal.ofReal (kap k x x' (√y)))
      = ∫⁻ y in Ioi (0:ℝ), V m y * ∫⁻ x' in I, ENNReal.ofReal (kap k x x' (√y)) := by
    intro x
    have mm : Measurable fun w : ℝ × ℝ => V m w.2 * ENNReal.ofReal (kap k x w.1 (√w.2)) :=
      K3.comp (by fun_prop : Measurable fun w : ℝ × ℝ => ((x, w.1), w.2))
    rw [lintegral_lintegral_swap (f := fun x' y => V m y * ENNReal.ofReal (kap k x x' (√y)))
      mm.aemeasurable]
    exact lintegral_congr fun y => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have K1 : Measurable fun w : ℝ × ℝ => ∫⁻ x' in I, ENNReal.ofReal (kap k w.1 x' (√w.2)) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict I) ((kapE_meas k).comp (by fun_prop :
      Measurable fun w : (ℝ × ℝ) × ℝ => ((w.1.1, w.2), w.1.2)))
  rw [lintegral_congr s1, lintegral_lintegral_swap ((Vm.comp measurable_snd).mul K1).aemeasurable]
  exact lintegral_congr fun y => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ### Back to real integrals -/

lemma toE {f : ℝ → ℝ} {a b C : ℝ} (ab : a ≤ b) (fm : Measurable f) (f0 : ∀ x, 0 ≤ f x)
    (fC : ∀ x ∈ Ioo a b, f x ≤ C) :
    ENNReal.ofReal (∫ x in a..b, f x) = ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) := by
  rw [intervalIntegral.integral_of_le ab, integral_Ioc_eq_integral_Ioo]
  refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ f0)
  refine Measure.integrableOn_of_bounded (M := C) (by simp) fm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (f0 x)]; exact fC x hx

/-- The double integral of `kap`. -/
def kk (k Q : ℝ) : ℝ := ∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), kap k x x' Q

lemma kk_facts {k : ℝ} (k0 : 0 < k) : (Measurable fun y => kk k (√y)) ∧ (∀ Q, 0 ≤ kk k Q) ∧
    (∀ Q, kk k Q ≤ k * k) ∧ ∀ y, ENNReal.ofReal (kk k (√y)) =
      ∫⁻ x in Ioo (-(k / 2)) (k / 2), ∫⁻ x' in Ioo (-(k / 2)) (k / 2),
        ENNReal.ofReal (kap k x x' (√y)) := by
  have cc : -(k / 2) ≤ k / 2 := by linarith
  have km := R5.E5L.Sum.kap_meas k
  have i0 : ∀ x Q, 0 ≤ ∫ x' in (-(k / 2))..(k / 2), kap k x x' Q := fun x Q =>
    intervalIntegral.integral_nonneg cc fun _ _ => R5.E5L.Sum.kap_nonneg _ _ _ _
  have gen : ∀ (f : ℝ → ℝ) (C : ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ C) →
      (∫ x in (-(k / 2))..(k / 2), f x) ≤ C * k := by
    intro f C f0 fC
    have h := norm_integral_le_of_norm_le_const (a := -(k / 2)) (b := k / 2) (C := C) (f := f)
      (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (f0 x)]; exact fC x)
    rw [show k / 2 - -(k / 2) = k by ring, abs_of_pos k0] at h
    exact (le_abs_self _).trans h
  have i1 : ∀ x Q, (∫ x' in (-(k / 2))..(k / 2), kap k x x' Q) ≤ k := fun x Q => by
    have := gen (fun x' => kap k x x' Q) 1 (fun _ => R5.E5L.Sum.kap_nonneg _ _ _ _)
      (fun _ => R5.E5L.Sum.kap_le _ _ _ _)
    linarith
  have m1 : Measurable fun w : ℝ × ℝ => ∫ x' in (-(k / 2))..(k / 2), kap k w.1 x' (√w.2) := by
    simp_rw [intervalIntegral.integral_of_le cc]
    exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (-(k / 2)) (k / 2)))
      (f := fun w : (ℝ × ℝ) × ℝ => kap k w.1.1 w.2 (√w.1.2))
      (km.comp (by fun_prop : Measurable fun w : (ℝ × ℝ) × ℝ =>
        (w.1.1, w.2, √w.1.2))).stronglyMeasurable).measurable
  refine ⟨?_, fun Q => intervalIntegral.integral_nonneg cc fun x _ => i0 x Q,
    fun Q => gen _ k (fun x => i0 x Q) (fun x => i1 x Q), fun y => ?_⟩
  · unfold kk
    simp_rw [intervalIntegral.integral_of_le cc] at m1 ⊢
    exact (StronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (-(k / 2)) (k / 2)))
      (m1.comp measurable_swap).stronglyMeasurable).measurable
  · have m1y := m1.comp (by fun_prop : Measurable fun x : ℝ => (x, y))
    simp only [Function.comp_def] at m1y
    unfold kk
    rw [toE (f := fun x => ∫ x' in (-(k / 2))..(k / 2), kap k x x' (√y)) cc m1y (fun x => i0 x _)
      (fun x _ => i1 x _)]
    refine lintegral_congr fun x => ?_
    exact toE cc (km.comp (by fun_prop : Measurable fun x' : ℝ => (x, x', √y)))
      (fun _ => R5.E5L.Sum.kap_nonneg _ _ _ _) (fun _ _ => R5.E5L.Sum.kap_le _ _ _ _)

lemma kap_far {k x x' Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (hx : x ∈ Ioo (-(k / 2)) (k / 2))
    (hx' : x' ∈ Ioo (-(k / 2)) (k / 2)) (hQ : 2 + k ≤ Q) : kap k x x' Q = 0 := by
  obtain ⟨_, b⟩ := R5.E5L.Sum.R_bounds k0 k1 hx.1.le hx.2.le
  obtain ⟨_, b'⟩ := R5.E5L.Sum.R_bounds k0 k1 hx'.1.le hx'.2.le
  have dk : |x - x'| ≤ k := abs_le.2 ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩
  unfold kap
  rw [max_eq_left, zero_div]
  have h1 := min_le_left (R k x + |x - x'|) (R k x' + Q)
  have h2 := le_max_right (R k x - |x - x'|) |R k x' - Q|
  have h3 := neg_abs_le (R k x' - Q)
  linarith

lemma cut {Y : ℝ} {g : ℝ → ℝ≥0∞} (h : ∀ y, Y ≤ y → g y = 0) :
    ∫⁻ y in Ioi (0:ℝ), g y = ∫⁻ y in Ioo 0 Y, g y := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun y => ?_
  simp only [indicator_apply, mem_Ioi, mem_Ioo]
  by_cases a : 0 < y <;> by_cases b : y < Y
  · simp [a, b]
  · simp [a, b, h y (not_lt.1 b)]
  · simp [a]
  · simp [a]

/-- The cross term in real form. -/
theorem cross_real {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    ∫⁻ q, ENNReal.ofReal (J k q) * ∫⁻ q', ENNReal.ofReal (J k q') * V m (dist2 q' q)
      = ENNReal.ofReal (4 * π ^ 2 * ∫ y in (0:ℝ)..(2 + k) ^ 2, kk k (√y) / (y + m ^ 2)) := by
  obtain ⟨f1, f2, f3, f4⟩ := kk_facts k0
  have m2 : 0 < m ^ 2 := by positivity
  rw [cross k0 k1 m0, cut (Y := (2 + k) ^ 2), ENNReal.ofReal_mul (p := 4 * π ^ 2) (by positivity)]
  · congr 1
    have e : (∫ y in (0:ℝ)..(2 + k) ^ 2, kk k (√y) / (y + m ^ 2))
        = ∫ y in (0:ℝ)..(2 + k) ^ 2, kk k (√y) / (|y| + m ^ 2) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (sq_nonneg _)] at hy
      simp only [abs_of_nonneg hy.1]
    rw [e, toE (f := fun y => kk k (√y) / (|y| + m ^ 2)) (C := k * k / m ^ 2) (sq_nonneg _) (f1.div (by fun_prop))
      (fun y => div_nonneg (f2 _) (by positivity))
      (fun y _ => div_le_div₀ (mul_nonneg k0.le k0.le) (f3 _) m2
        (by linarith [abs_nonneg y]))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    rw [← f4, abs_of_pos hy.1, V, ← ENNReal.ofReal_mul (one_div_nonneg.2 (by linarith [hy.1]))]
    congr 1; ring
  · intro y hy
    have Q : 2 + k ≤ √y := le_sqrt_of_sq_le hy
    have : ∀ x ∈ Ioo (-(k / 2)) (k / 2), (∫⁻ x' in Ioo (-(k / 2)) (k / 2),
        ENNReal.ofReal (kap k x x' (√y))) = 0 := by
      intro x hx
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0)
        (fun x' hx' => by simp only; rw [kap_far k0 k1 hx hx' Q, ENNReal.ofReal_zero]),
        lintegral_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo this, lintegral_zero, mul_zero]

lemma dist2_nonneg (q p) : 0 ≤ dist2 q p := by unfold dist2; positivity

/-- `1/(|q'-q|²+m²)`. -/
def vv (m : ℝ) (q q' : (ℝ × ℝ) × ℝ) : ℝ := 1 / (dist2 q' q + m ^ 2)

lemma vv_bd {m : ℝ} (m0 : 0 < m) (q q' : (ℝ × ℝ) × ℝ) : 0 ≤ vv m q q' ∧ vv m q q' ≤ 1 / m ^ 2 := by
  have m2 : 0 < m ^ 2 := by positivity
  have := dist2_nonneg q' q
  exact ⟨by unfold vv; positivity, one_div_le_one_div_of_le m2 (by linarith)⟩

lemma vv_meas (m : ℝ) : Measurable fun w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => vv m w.1 w.2 := by
  unfold vv dist2; fun_prop

def E2 (k m : ℝ) (w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) : ℝ := J k w.1 * J k w.2 * vv m w.1 w.2

lemma E2_int {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    Integrable (E2 k m) (volume.prod volume) :=
  ((J_int k0 k1).mul_prod (J_int k0 k1)).mul_bdd (c := 1 / m ^ 2)
    (vv_meas m).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (vv_bd m0 _ _).1]; exact (vv_bd m0 _ _).2)

lemma E2_val {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    ∫ w, E2 k m w ∂(volume.prod volume)
      = -(8 * π ^ 2 * k ^ 2) * ∫ y in (0:ℝ)..(2 + k) ^ 2, R5.E5L.Sum.TB k (√y) / (y + m ^ 2) := by
  have m2 : 0 < m ^ 2 := by positivity
  have nn : ∀ w, 0 ≤ E2 k m w := fun w =>
    mul_nonneg (mul_nonneg (J_nonneg k0 _) (J_nonneg k0 _)) (vv_bd m0 _ _).1
  have em : Measurable (E2 k m) :=
    (((J_meas k).comp measurable_fst).mul ((J_meas k).comp measurable_snd)).mul (vv_meas m)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ nn) em.aestronglyMeasurable,
    lintegral_prod _ em.ennreal_ofReal.aemeasurable]
  have e : ∀ q : (ℝ × ℝ) × ℝ, (∫⁻ q' : (ℝ × ℝ) × ℝ, ENNReal.ofReal (E2 k m (q, q')))
      = ENNReal.ofReal (J k q) * ∫⁻ q', ENNReal.ofReal (J k q') * V m (dist2 q' q) := by
    intro q
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun q' => ?_
    unfold V E2 vv
    rw [← ENNReal.ofReal_mul (J_nonneg k0 _), ← ENNReal.ofReal_mul (J_nonneg k0 _), mul_assoc]
  rw [lintegral_congr e, cross_real k0 k1 m0, ENNReal.toReal_ofReal]
  · have t : (∫ y in (0:ℝ)..(2 + k) ^ 2, R5.E5L.Sum.TB k (√y) / (y + m ^ 2))
        = -(1 / (2 * k ^ 2)) * ∫ y in (0:ℝ)..(2 + k) ^ 2, kk k (√y) / (y + m ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      unfold R5.E5L.Sum.TB kk; ring
    rw [t]
    have := k0.ne'
    field_simp
    ring
  · refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (sq_nonneg _) fun y hy =>
      div_nonneg ((kk_facts k0).2.1 _) (by linarith [hy.1]))

theorem cross_real_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m :=
  ⟨1 / 2, 1, by norm_num, le_rfl, one_pos⟩

end R11.E11.Geo

#print axioms R11.E11.Geo.cross_real
#print axioms R11.E11.Geo.E2_val