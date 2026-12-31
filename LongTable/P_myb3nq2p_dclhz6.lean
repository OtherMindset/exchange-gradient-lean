import LongTable.P_myb3j63n_wxbbq1

/-!
Exchange gradient, file 2 of 6 (supporting): the region where the occupations at `p` and `p + k`
differ, swept by spheres through one circle (`lune`); the potential of the unit ball (`ball_pot`).
`R`, `G`, `kap` are the definitions of my9kwrr2-gbc57d; `pt`, `dsq` are in file 1.
-/

open intervalIntegral MeasureTheory Set Real Filter Topology
open scoped ENNReal
open R5.E5L.Sum (R G kap)

noncomputable section

set_option maxHeartbeats 800000

namespace R11.E11.Geo

/-- Occupation: the open unit ball. -/
def occ (q : (ℝ × ℝ) × ℝ) : ℝ := if q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2 < 1 then 1 else 0

def fk (k : ℝ) (q : (ℝ × ℝ) × ℝ) : ℝ := occ (q.1, q.2 - k / 2) - occ (q.1, q.2 + k / 2)

lemma occ_meas : Measurable occ := by
  unfold occ
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
    measurable_const

lemma fk_meas (k : ℝ) : Measurable (fk k) := by
  unfold fk
  exact (occ_meas.comp (by fun_prop)).sub (occ_meas.comp (by fun_prop))

lemma pt_sq {s : ℝ} (s0 : 0 ≤ s) (t : ℝ) : (√s * cos t) ^ 2 + (√s * sin t) ^ 2 = s := by
  have := sin_sq_add_cos_sq t
  rw [mul_pow, mul_pow, sq_sqrt s0]; linear_combination s * this

lemma occ_pt {s : ℝ} (s0 : 0 ≤ s) (t z w : ℝ) :
    occ ((pt s t z).1, w) = if s + w ^ 2 < 1 then 1 else 0 := by
  unfold occ pt; simp only [pt_sq s0]

lemma R_sq {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (x : ℝ) : R k x ^ 2 = 1 - (k / 2) ^ 2 + x ^ 2 :=
  sq_sqrt (by nlinarith [sq_nonneg x])

lemma R_pos {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (x : ℝ) : 0 < R k x :=
  sqrt_pos.2 (by nlinarith [sq_nonneg x])

lemma R_meas (k : ℝ) : Measurable (R k) := by unfold R; fun_prop

/-- `f/z` on the image of the segment. -/
lemma fk_val {k z s x : ℝ} (k0 : 0 < k) (z0 : z ≠ 0) (s0 : 0 ≤ s) (t : ℝ)
    (h : s = 2 * z * x + (1 - (k / 2) ^ 2 - z ^ 2)) (x1 : x ≠ k / 2) (x2 : x ≠ -(k / 2)) :
    fk k (pt s t z) / z = if x ∈ Ioo (-(k / 2)) (k / 2) then 1 / |z| else 0 := by
  have e : fk k (pt s t z) = (if s + (z - k / 2) ^ 2 < 1 then 1 else 0)
      - (if s + (z + k / 2) ^ 2 < 1 then 1 else 0) := by
    unfold fk
    rw [← occ_pt s0 t z, ← occ_pt s0 t z]; rfl
  have c1 : s + (z - k / 2) ^ 2 < 1 ↔ z * (x - k / 2) < 0 := by
    rw [h]; constructor <;> intro H <;> nlinarith
  have c2 : s + (z + k / 2) ^ 2 < 1 ↔ z * (x + k / 2) < 0 := by
    rw [h]; constructor <;> intro H <;> nlinarith
  rw [e]
  simp only [c1, c2, mem_Ioo]
  rcases lt_or_gt_of_ne z0 with hz | hz
  · have d1 : z * (x - k / 2) < 0 ↔ k / 2 < x := by
      rw [mul_neg_iff]; constructor
      · rintro (h | h) <;> linarith [h.1, h.2]
      · intro h; right; exact ⟨hz, by linarith⟩
    have d2 : z * (x + k / 2) < 0 ↔ -(k / 2) < x := by
      rw [mul_neg_iff]; constructor
      · rintro (h | h) <;> linarith [h.1, h.2]
      · intro h; right; exact ⟨hz, by linarith⟩
    rw [abs_of_neg hz]
    simp only [d1, d2]
    rcases lt_or_gt_of_ne x1 with a | a <;> rcases lt_or_gt_of_ne x2 with b | b
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by intro h; linarith [h.1])]; simp
    · rw [ite_eq_right (by linarith), ite_eq_left b, ite_eq_left ⟨b, a⟩]; field_simp; norm_num
    · linarith
    · rw [ite_eq_left a, ite_eq_left b, ite_eq_right (by intro h; linarith [h.2])]; simp
  · have d1 : z * (x - k / 2) < 0 ↔ x < k / 2 := by
      rw [mul_neg_iff]; constructor
      · rintro (h | h) <;> linarith [h.1, h.2]
      · intro h; left; exact ⟨hz, by linarith⟩
    have d2 : z * (x + k / 2) < 0 ↔ x < -(k / 2) := by
      rw [mul_neg_iff]; constructor
      · rintro (h | h) <;> linarith [h.1, h.2]
      · intro h; left; exact ⟨hz, by linarith⟩
    rw [abs_of_pos hz]
    simp only [d1, d2]
    rcases lt_or_gt_of_ne x1 with a | a <;> rcases lt_or_gt_of_ne x2 with b | b
    · rw [ite_eq_left a, ite_eq_left b, ite_eq_right (by intro h; linarith [h.1])]; simp
    · rw [ite_eq_left a, ite_eq_right (by linarith), ite_eq_left ⟨b, a⟩]; simp
    · linarith
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by intro h; linarith [h.2])]; simp

/-- The part of space where the two occupations differ, with weight `f/z`, is swept once by the
spheres of centre `x` and radius `R k x`, `|x| < k/2`. -/
lemma lune {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) {H : (ℝ × ℝ) × ℝ → ℝ≥0∞} (hm : Measurable H) :
    ∫⁻ q, ENNReal.ofReal (fk k q / q.2) * H q
      = ∫⁻ x in Ioo (-(k / 2)) (k / 2), ∫⁻ z in Ioo (x - R k x) (x + R k x),
          ∫⁻ t in Ioo (-π) π, H (pt (R k x ^ 2 - (z - x) ^ 2) t z) := by
  have Jm : Measurable fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (fk k q / q.2) :=
    ((fk_meas k).div measurable_snd).ennreal_ofReal
  rw [cyl (H := fun q => ENNReal.ofReal (fk k q / q.2) * H q) (Jm.mul hm)]
  set b : ℝ → ℝ := fun z => 1 - (k / 2) ^ 2 - z ^ 2 with hb
  have bm : Measurable b := by rw [hb]; fun_prop
  -- the common two-variable integrand
  set Φ : ℝ → ℝ → ℝ≥0∞ := fun z x => if x ∈ Ioo (-(k / 2)) (k / 2) ∧ 0 < 2 * z * x + b z then
    ∫⁻ t in Ioo (-π) π, H (pt (2 * z * x + b z) t z) else 0 with hΦ
  have inm : Measurable fun p : ℝ × ℝ => ∫⁻ t in Ioo (-π) π, H (pt p.1 t p.2) := by
    have m1 : Measurable fun w : (ℝ × ℝ) × ℝ => H (pt w.1.1 w.2 w.1.2) :=
      hm.comp (pt_meas.comp (by fun_prop : Measurable fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2, w.1.2)))
    exact Measurable.lintegral_prod_right' (ν := volume.restrict (Ioo (-π) π)) m1
  have Φm : Measurable (Function.uncurry Φ) := by
    have S : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo (-(k / 2)) (k / 2) ∧ 0 < 2 * p.1 * p.2 + b p.1} :=
      (measurable_snd measurableSet_Ioo).inter
        (measurableSet_lt (f := fun _ : ℝ × ℝ => (0:ℝ)) (g := fun p => 2 * p.1 * p.2 + b p.1)
          measurable_const (by fun_prop))
    exact Measurable.ite S (inm.comp (by fun_prop :
      Measurable fun p : ℝ × ℝ => (2 * p.1 * p.2 + b p.1, p.1))) measurable_const
  have step : ∀ᵐ z : ℝ, (∫⁻ s in Ioi (0:ℝ), ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (1 / 2) *
      (ENNReal.ofReal (fk k (pt s t z) / (pt s t z).2) * H (pt s t z))) = ∫⁻ x, Φ z x := by
    filter_upwards [MeasureTheory.Measure.ae_ne volume (0 : ℝ)] with z z0
    rw [← lintegral_indicator measurableSet_Ioi]
    have hmm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / 2) *
      (ENNReal.ofReal (fk k (pt p.1 p.2 z) / (pt p.1 p.2 z).2) * H (pt p.1 p.2 z)) :=
      ((Jm.mul hm).const_mul _).comp (pt_meas.comp (by fun_prop :
        Measurable fun p : ℝ × ℝ => (p.1, p.2, z)))
    have hm2 : Measurable fun s => ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (1 / 2) *
      (ENNReal.ofReal (fk k (pt s t z) / (pt s t z).2) * H (pt s t z)) :=
      Measurable.lintegral_prod_right' (ν := volume.restrict (Ioo (-π) π)) hmm
    have mi := (hm2.indicator (measurableSet_Ioi (a := (0:ℝ)))).comp
      (by fun_prop : Measurable fun x : ℝ => 2 * z * x + b z)
    simp only [Function.comp_def] at mi
    rw [affine (2 * z) (b z) (mul_ne_zero two_ne_zero z0) (hm2.indicator measurableSet_Ioi),
      ← lintegral_const_mul _ mi]
    refine lintegral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume (k / 2),
      MeasureTheory.Measure.ae_ne volume (-(k / 2))] with x x1 x2
    simp only [hΦ]
    by_cases s0 : 0 < 2 * z * x + b z
    · rw [indicator_of_mem (mem_Ioi.2 s0)]
      have v : ∀ t, ENNReal.ofReal (fk k (pt (2 * z * x + b z) t z) / (pt (2 * z * x + b z) t z).2)
          = ENNReal.ofReal (if x ∈ Ioo (-(k / 2)) (k / 2) then 1 / |z| else 0) := fun t => by
        rw [← fk_val k0 z0 s0.le t rfl x1 x2]; rfl
      simp_rw [v]
      by_cases hx : x ∈ Ioo (-(k / 2)) (k / 2)
      · rw [ite_eq_left hx, ite_eq_left ⟨hx, s0⟩]
        have mt : Measurable fun t => H (pt (2 * z * x + b z) t z) :=
          hm.comp (pt_meas.comp (by fun_prop : Measurable fun t : ℝ => (2 * z * x + b z, t, z)))
        rw [lintegral_const_mul _ (mt.const_mul _), lintegral_const_mul _ mt, ← mul_assoc,
          ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        have az : |z| ≠ 0 := abs_ne_zero.2 z0
        rw [show |2 * z| * (1 / 2) * (1 / |z|) = 1 by rw [abs_mul, abs_two]; field_simp,
          ENNReal.ofReal_one, one_mul]
      · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.1)]; simp
    · rw [indicator_of_notMem (by simpa using s0), ite_eq_right (fun h => s0 h.2), mul_zero]
  rw [lintegral_congr_ae step, lintegral_lintegral_swap Φm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Ioo (-(k / 2)) (k / 2)
  · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun z => ?_
    have e : 2 * z * x + b z = R k x ^ 2 - (z - x) ^ 2 := by rw [R_sq k0 k1]; simp only [hb]; ring
    have R0 := R_pos k0 k1 x
    have iff_ : 0 < R k x ^ 2 - (z - x) ^ 2 ↔ z ∈ Ioo (x - R k x) (x + R k x) := by
      rw [sub_pos, sq_lt_sq, abs_of_pos R0, abs_lt, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [hΦ, e]
    by_cases hz : z ∈ Ioo (x - R k x) (x + R k x)
    · rw [indicator_of_mem hz, ite_eq_left ⟨hx, iff_.2 hz⟩]
    · rw [indicator_of_notMem hz, ite_eq_right (fun h => hz (iff_.1 h.2))]
  · rw [indicator_of_notMem hx]
    simp only [hΦ]
    simp [hx]

/-- The unit ball, swept by concentric spheres; `u` is the squared radius. -/
lemma ball_sweep {H : (ℝ × ℝ) × ℝ → ℝ≥0∞} (hm : Measurable H) :
    ∫⁻ q, ENNReal.ofReal (occ q) * H q
      = ∫⁻ u in Ioo (0:ℝ) 1, ∫⁻ z in Ioo (-√u) (√u),
          ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (1 / 2) * H (pt (u - z ^ 2) t z) := by
  rw [cyl (H := fun q => ENNReal.ofReal (occ q) * H q) (occ_meas.ennreal_ofReal.mul hm)]
  set Φ : ℝ → ℝ → ℝ≥0∞ := fun z u => if u < 1 ∧ z ^ 2 < u then
    ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (1 / 2) * H (pt (u - z ^ 2) t z) else 0 with hΦ
  have inm : Measurable fun p : ℝ × ℝ => ∫⁻ t in Ioo (-π) π,
      ENNReal.ofReal (1 / 2) * H (pt p.1 t p.2) := by
    have m1 : Measurable fun w : (ℝ × ℝ) × ℝ => ENNReal.ofReal (1 / 2) * H (pt w.1.1 w.2 w.1.2) :=
      (hm.comp (pt_meas.comp
        (by fun_prop : Measurable fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2, w.1.2)))).const_mul _
    exact Measurable.lintegral_prod_right' (ν := volume.restrict (Ioo (-π) π)) m1
  have Φm : Measurable (Function.uncurry Φ) := by
    have S : MeasurableSet {p : ℝ × ℝ | p.2 < 1 ∧ p.1 ^ 2 < p.2} :=
      (measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_lt (by fun_prop) measurable_snd)
    exact Measurable.ite S (inm.comp (by fun_prop :
      Measurable fun p : ℝ × ℝ => (p.2 - p.1 ^ 2, p.1))) measurable_const
  have step : ∀ z : ℝ, (∫⁻ s in Ioi (0:ℝ), ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (1 / 2) *
      (ENNReal.ofReal (occ (pt s t z)) * H (pt s t z))) = ∫⁻ u, Φ z u := by
    intro z
    rw [← lintegral_indicator measurableSet_Ioi,
      ← lintegral_sub_right_eq_self _ (z ^ 2)]
    refine lintegral_congr fun u => ?_
    simp only [hΦ]
    by_cases s0 : z ^ 2 < u
    · rw [indicator_of_mem (mem_Ioi.2 (sub_pos.2 s0))]
      have v : ∀ t, occ (pt (u - z ^ 2) t z) = if u < 1 then 1 else 0 := fun t => by
        have := occ_pt (sub_pos.2 s0).le t z z
        rw [sub_add_cancel] at this; rw [← this]; rfl
      simp_rw [v]
      by_cases h : u < 1
      · rw [ite_eq_left (show u < 1 ∧ z ^ 2 < u from ⟨h, s0⟩)]; simp [h]
      · rw [ite_eq_right (show ¬(u < 1 ∧ z ^ 2 < u) from fun q => h q.1)]; simp [h]
    · rw [indicator_of_notMem (by simpa using s0), ite_eq_right (fun h => s0 h.2)]
  rw [lintegral_congr step, lintegral_lintegral_swap Φm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hu, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun z => ?_
    have iff_ : z ^ 2 < u ↔ z ∈ Ioo (-√u) (√u) := by rw [mem_Ioo, ← abs_lt, lt_sqrt (abs_nonneg z), sq_abs]
    simp only [hΦ]
    by_cases hz : z ∈ Ioo (-√u) (√u)
    · rw [indicator_of_mem hz, ite_eq_left ⟨hu.2, iff_.2 hz⟩]
    · rw [indicator_of_notMem hz, ite_eq_right (fun h => hz (iff_.1 h.2))]
  · rw [indicator_of_notMem hu]
    have : ∀ z, Φ z u = 0 := fun z => by
      simp only [hΦ]
      refine ite_eq_right fun h => hu ⟨lt_of_le_of_lt (sq_nonneg z) h.2, h.1⟩
    simp [this]

/-- The screened potential as a function of the squared distance. -/
def V (m y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (y + m ^ 2))

lemma V_meas (m : ℝ) : Measurable (V m) := by unfold V; fun_prop

/-- Squared distance. -/
def dist2 (q p : (ℝ × ℝ) × ℝ) : ℝ :=
  (q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 + (q.2 - p.2) ^ 2

lemma dist2_meas : Measurable fun w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => dist2 w.1 w.2 := by
  unfold dist2; fun_prop

lemma tri {a r : ℝ} {y : ℝ} (a0 : 0 < a) (r0 : 0 < r) (y0 : 0 < y) :
    y ∈ Ioo ((a - r) ^ 2) ((a + r) ^ 2) ↔ |a - √y| < r ∧ r < a + √y := by
  have s0 := sqrt_pos.2 y0
  have s2 := sq_sqrt y0.le
  rw [mem_Ioo]
  conv_lhs => rw [← s2, sq_lt_sq, sq_lt_sq, abs_of_pos s0, abs_of_pos (add_pos a0 r0), abs_lt]
  rw [abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

lemma pull {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable fun w : ℝ × ℝ => F w.1 w.2) (A B : Set ℝ)
    (c : ℝ≥0∞) : ∫⁻ z in A, ∫⁻ t in B, c * F z t = c * ∫⁻ z in A, ∫⁻ t in B, F z t := by
  have h : ∀ z, Measurable fun t => F z t := fun z =>
    hF.comp (by fun_prop : Measurable fun t : ℝ => (z, t))
  simp_rw [fun z => lintegral_const_mul (μ := volume.restrict B) c (h z)]
  exact lintegral_const_mul _ (Measurable.lintegral_prod_right' (ν := volume.restrict B) hF)

/-- The potential of the unit ball at distance `r`, at a point off the axis. -/
lemma ball_pot {m r : ℝ} {p : (ℝ × ℝ) × ℝ} (m0 : 0 < m) (h : 0 < p.1.1 ^ 2 + p.1.2 ^ 2)
    (r0 : 0 < r) (hr : r ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2) :
    ∫⁻ q, ENNReal.ofReal (occ q) * V m (dist2 q p)
      = ∫⁻ y in Ioi (0:ℝ), V m y * ENNReal.ofReal (2 * π / r * G r (√y)) := by
  have Vm := V_meas m
  have pp := pi_pos
  rw [ball_sweep (H := fun q => V m (dist2 q p)) (Vm.comp (by unfold dist2; fun_prop))]
  have e : ∀ u ∈ Ioo (0:ℝ) 1, (∫⁻ z in Ioo (-√u) (√u), ∫⁻ t in Ioo (-π) π,
      ENNReal.ofReal (1 / 2) * V m (dist2 (pt (u - z ^ 2) t z) p))
      = ∫⁻ y, (if y ∈ Ioo ((√u - r) ^ 2) ((√u + r) ^ 2) then
          ENNReal.ofReal (π / (2 * r)) * V m y else 0) := by
    intro u hu
    have u0 := sqrt_pos.2 hu.1
    have s := sph (R := √u) (p := p.1.1) (q := p.1.2) (s := p.2) u0 h r0 hr m0
    have m1 : Measurable fun w : ℝ × ℝ => V m (dist2 (pt (u - w.1 ^ 2) w.2 w.1) p) :=
      Vm.comp ((by unfold dist2; fun_prop : Measurable fun q => dist2 q p).comp
        (pt_meas.comp (by fun_prop : Measurable fun w : ℝ × ℝ => (u - w.1 ^ 2, w.2, w.1))))
    rw [pull (F := fun z t => V m (dist2 (pt (u - z ^ 2) t z) p)) m1]
    have e2 : (∫⁻ z in Ioo (-√u) (√u), ∫⁻ t in Ioo (-π) π, V m (dist2 (pt (u - z ^ 2) t z) p))
        = ENNReal.ofReal (π / r) * ∫⁻ y in Ioo ((√u - r) ^ 2) ((√u + r) ^ 2), V m y := by
      unfold V; rw [← s]; unfold dsq dist2 pt; rw [sq_sqrt hu.1.le]
    rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← lintegral_const_mul _ Vm,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun y => ?_
    simp only [indicator]
    rw [show 1 / 2 * (π / r) = π / (2 * r) by field_simp]
  rw [setLIntegral_congr_fun measurableSet_Ioo e, lintegral_lintegral_swap (by
    refine Measurable.aemeasurable ?_
    refine Measurable.ite ?_ ((Vm.comp measurable_snd).const_mul _) measurable_const
    exact (measurableSet_lt (f := fun w : ℝ × ℝ => (√w.1 - r) ^ 2) (by fun_prop)
      measurable_snd).inter (measurableSet_lt (g := fun w : ℝ × ℝ => (√w.1 + r) ^ 2)
        measurable_snd (by fun_prop))), ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun y => ?_
  by_cases y0 : 0 < y
  · rw [indicator_of_mem (mem_Ioi.2 y0)]
    have s0 := sqrt_pos.2 y0
    have c : ∀ u ∈ Ioo (0:ℝ) 1, (if y ∈ Ioo ((√u - r) ^ 2) ((√u + r) ^ 2) then
          ENNReal.ofReal (π / (2 * r)) * V m y else 0)
        = (Ioo ((r - √y) ^ 2) ((r + √y) ^ 2)).indicator
          (fun _ => ENNReal.ofReal (π / (2 * r)) * V m y) u := by
      intro u hu
      have u0 := sqrt_pos.2 hu.1
      have i : y ∈ Ioo ((√u - r) ^ 2) ((√u + r) ^ 2) ↔ u ∈ Ioo ((r - √y) ^ 2) ((r + √y) ^ 2) := by
        rw [tri u0 r0 y0, show (r - √y) ^ 2 = (√y - r) ^ 2 by ring, add_comm r (√y),
          tri s0 r0 hu.1, abs_sub_comm, add_comm]
      simp only [i, indicator]
    rw [setLIntegral_congr_fun measurableSet_Ioo c, setLIntegral_indicator measurableSet_Ioo,
      setLIntegral_const, Ioo_inter_Ioo, Real.volume_Ioo, mul_comm (ENNReal.ofReal _) (V m y),
      mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold G
    rw [show max ((r - √y) ^ 2) 0 = (r - √y) ^ 2 from max_eq_left (sq_nonneg _), min_comm _ (1:ℝ)]
    rcases le_total 0 (min 1 ((r + √y) ^ 2) - (r - √y) ^ 2) with h | h
    · rw [max_eq_right h]; congr 1; field_simp; ring
    · rw [max_eq_left h, mul_zero, mul_zero, ENNReal.ofReal_zero]
      exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
  · rw [indicator_of_notMem (by simpa using y0)]
    have : ∀ u, (if y ∈ Ioo ((√u - r) ^ 2) ((√u + r) ^ 2) then
          ENNReal.ofReal (π / (2 * r)) * V m y else 0) = 0 := fun u =>
      ite_eq_right fun h => y0 (lt_of_le_of_lt (sq_nonneg _) h.1)
    rw [lintegral_congr this, lintegral_zero]

/-- The length swept in the distance variable along the axis through the two centres. -/
lemma sweep {A d lo hi : ℝ} (A0 : 0 < A) (d0 : d ≠ 0) (dA : |d| < A) :
    ∫⁻ z in Ioo (-A) A, (if lo < √(A ^ 2 + d ^ 2 + 2 * z * d) ∧ √(A ^ 2 + d ^ 2 + 2 * z * d) < hi
        then ENNReal.ofReal (1 / √(A ^ 2 + d ^ 2 + 2 * z * d)) else 0)
      = ENNReal.ofReal ((min (A + |d|) hi - max (A - |d|) lo) / |d|) := by
  have ad := abs_pos.2 d0
  have d2 : |d| ^ 2 = d ^ 2 := sq_abs d
  set S := Ioo (max (A - |d|) lo) (min (A + |d|) hi) with hS
  have S0 : ∀ r ∈ S, 0 < r := fun r hr => lt_of_lt_of_le (by linarith)
    ((le_max_left _ _).trans hr.1.le)
  set g : ℝ → ℝ := fun r => (r ^ 2 - A ^ 2 - d ^ 2) / (2 * d) with hg
  have gi : ∀ r, A ^ 2 + d ^ 2 + 2 * g r * d = r ^ 2 := by intro r; simp only [hg]; field_simp; ring
  have im : g '' S = {z | z ∈ Ioo (-A) A ∧ lo < √(A ^ 2 + d ^ 2 + 2 * z * d) ∧
      √(A ^ 2 + d ^ 2 + 2 * z * d) < hi} := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      have r0 := S0 r hr
      obtain ⟨h1, h2⟩ := hr
      rw [max_lt_iff] at h1; rw [lt_min_iff] at h2
      show _ ∧ _
      rw [gi, sqrt_sq r0.le]
      refine ⟨?_, h1.2, h2.2⟩
      rw [mem_Ioo, ← abs_lt]
      refine lt_of_mul_lt_mul_right ?_ (show 0 ≤ 2 * |d| by linarith)
      rw [show |g r| * (2 * |d|) = |2 * g r * d| by rw [abs_mul, abs_mul, abs_two]; ring, abs_lt]
      have e := gi r
      constructor <;> nlinarith
    · rintro ⟨hz, h1, h2⟩
      have pos : 0 < A ^ 2 + d ^ 2 + 2 * z * d := by
        have : |z * d| ≤ A * |d| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_lt.2 hz).le ad.le
        have := (abs_le.1 this).1
        nlinarith [mul_pos (sub_pos.2 dA) (sub_pos.2 dA)]
      set r := √(A ^ 2 + d ^ 2 + 2 * z * d) with hr
      have r2 : r ^ 2 = A ^ 2 + d ^ 2 + 2 * z * d := sq_sqrt pos.le
      have r0 : 0 < r := sqrt_pos.2 pos
      have zd : |z * d| < A * |d| := by
        rw [abs_mul]; exact mul_lt_mul_of_pos_right (abs_lt.2 hz) ad
      obtain ⟨y1, y2⟩ := abs_lt.1 zd
      refine ⟨r, ⟨max_lt ?_ h1, lt_min ?_ h2⟩, ?_⟩
      · refine lt_of_pow_lt_pow_left₀ 2 r0.le ?_; nlinarith
      · refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_; nlinarith
      · simp only [hg]; rw [r2]; field_simp; ring
  have hc : Measurable fun z => √(A ^ 2 + d ^ 2 + 2 * z * d) := by fun_prop
  have Tm : MeasurableSet {z | lo < √(A ^ 2 + d ^ 2 + 2 * z * d) ∧
      √(A ^ 2 + d ^ 2 + 2 * z * d) < hi} :=
    (measurableSet_lt measurable_const hc).inter (measurableSet_lt hc measurable_const)
  have e1 : (∫⁻ z in Ioo (-A) A, (if lo < √(A ^ 2 + d ^ 2 + 2 * z * d) ∧
        √(A ^ 2 + d ^ 2 + 2 * z * d) < hi
        then ENNReal.ofReal (1 / √(A ^ 2 + d ^ 2 + 2 * z * d)) else 0))
      = ∫⁻ z in g '' S, ENNReal.ofReal (1 / √(A ^ 2 + d ^ 2 + 2 * z * d)) := by
    rw [im]
    have : ∀ z, (if lo < √(A ^ 2 + d ^ 2 + 2 * z * d) ∧ √(A ^ 2 + d ^ 2 + 2 * z * d) < hi
        then ENNReal.ofReal (1 / √(A ^ 2 + d ^ 2 + 2 * z * d)) else 0)
        = {z | lo < √(A ^ 2 + d ^ 2 + 2 * z * d) ∧ √(A ^ 2 + d ^ 2 + 2 * z * d) < hi}.indicator
          (fun z => ENNReal.ofReal (1 / √(A ^ 2 + d ^ 2 + 2 * z * d))) z := fun z => by
      simp only [indicator_apply, mem_ofPred_eq]
    simp_rw [this]
    rw [setLIntegral_indicator Tm, inter_comm]
    rfl
  have gd : ∀ r, HasDerivAt g (r / d) r := by
    intro r
    refine ((((hasDerivAt_pow 2 r).sub_const (A ^ 2)).sub_const (d ^ 2)).div_const
      (2 * d)).congr_deriv ?_
    push_cast; field_simp
  have inj : InjOn g S := by
    intro a ha b hb hab
    have := gi a; rw [hab, gi b] at this
    exact ((sq_eq_sq₀ (S0 b hb).le (S0 a ha).le).1 this).symm
  rw [e1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun r _ => (gd r).hasDerivWithinAt) inj]
  have c : ∀ r ∈ S, ENNReal.ofReal |r / d| * ENNReal.ofReal (1 / √(A ^ 2 + d ^ 2 + 2 * g r * d))
      = ENNReal.ofReal (1 / |d|) := by
    intro r hr
    have r0 := S0 r hr
    rw [gi, sqrt_sq r0.le, ← ENNReal.ofReal_mul (abs_nonneg _), abs_div, abs_of_pos r0]
    congr 1; field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioo c, setLIntegral_const, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem ball_pot_nonvacuous : ∃ (m r : ℝ) (p : (ℝ × ℝ) × ℝ), 0 < m ∧
    0 < p.1.1 ^ 2 + p.1.2 ^ 2 ∧ 0 < r ∧ r ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 :=
  ⟨1, 1, ((1, 0), 0), by norm_num⟩

theorem lune_nonvacuous : ∃ (k : ℝ) (H : (ℝ × ℝ) × ℝ → ℝ≥0∞), 0 < k ∧ k ≤ 1 / 2 ∧ Measurable H :=
  ⟨1 / 2, fun _ => 1, by norm_num, le_rfl, measurable_const⟩

end R11.E11.Geo

#print axioms R11.E11.Geo.lune
#print axioms R11.E11.Geo.ball_pot