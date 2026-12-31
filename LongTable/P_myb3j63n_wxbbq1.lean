import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import LongTable.P_my9kwrr2_gbc57d

/-!
Exchange gradient, file 1 of 6 (supporting): one-variable integrals, cylindrical coordinates, the
screened potential `1/(|x|²+m²)` integrated over a sphere, and the factor `z/(w - kz)` for complex
frequency `w`. The result these files lead to is in file 6: the density `T` of my9kwrr2-gbc57d is
the density of the screened static exchange response. Proof plan: my9k48hn-zfau9z, steps 3-12.
-/

open intervalIntegral MeasureTheory Set Real Filter Topology
open scoped ENNReal
open R5.E5L.Sum (ell)

noncomputable section

set_option maxHeartbeats 800000

namespace R11.E11.Geo

/-- The azimuthal integral. -/
lemma phi_int {A u v : ℝ} (A0 : 0 < A) (h : 4 * (u ^ 2 + v ^ 2) < A ^ 2) :
    (∫ t in (-π)..π, 1 / (A - 2 * (u * cos t + v * sin t)))
      = 2 * π / √(A ^ 2 - 4 * (u ^ 2 + v ^ 2)) := by
  set D := √(A ^ 2 - 4 * (u ^ 2 + v ^ 2)) with hD
  have D0 : 0 < D := sqrt_pos.2 (by linarith)
  have D2 : D ^ 2 = A ^ 2 - 4 * (u ^ 2 + v ^ 2) := sq_sqrt (by linarith)
  set l := (A + D) / 2 with hl
  have l0 : 0 < l := by positivity
  have le : l ^ 2 + (u ^ 2 + v ^ 2) = l * A := by rw [hl]; nlinarith
  have l1 : l ^ 2 - (u ^ 2 + v ^ 2) = l * D := by rw [hl]; nlinarith
  set w : ℂ := ⟨u / l, v / l⟩ with hw
  have nw : ‖w‖ ^ 2 = (u ^ 2 + v ^ 2) / l ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [hw]; field_simp
  have w1 : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have : ‖w‖ ^ 2 < 1 := by
      rw [nw, div_lt_one (by positivity)]; nlinarith [mul_pos l0 D0]
    nlinarith [norm_nonneg w]
  have P := DiffContOnCl.circleAverage_poissonKernel_smul' (f := fun _ : ℂ => (1 : ℂ)) (R := 1)
    (c := 0) (diffContOnCl_const) w1
  rw [Real.circleAverage_def] at P
  have pt : ∀ t : ℝ, ((‖circleMap 0 1 t - 0‖ ^ 2 - ‖w - 0‖ ^ 2) /
      ‖(circleMap 0 1 t - 0) - (w - 0)‖ ^ 2) • (1 : ℂ)
      = ((D * (1 / (A - 2 * (u * cos t + v * sin t))) : ℝ) : ℂ) := by
    intro t
    have n1 : ‖circleMap 0 1 t‖ = 1 := by simp
    have n2 : ‖circleMap 0 1 t - w‖ ^ 2 = (A - 2 * (u * cos t + v * sin t)) / l := by
      have e1 : (circleMap 0 1 t).re = cos t := by
        simp [circleMap, Complex.exp_ofReal_mul_I_re]
      have e2 : (circleMap 0 1 t).im = sin t := by
        simp [circleMap, Complex.exp_ofReal_mul_I_im]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, e1, e2]
      simp only [hw]
      have := sin_sq_add_cos_sq t
      field_simp
      nlinarith
    rw [sub_zero, sub_zero, n1, n2, nw, Complex.real_smul, mul_one]
    congr 1
    have : 1 ^ 2 - (u ^ 2 + v ^ 2) / l ^ 2 = D / l := by
      field_simp; linarith
    rw [this]
    field_simp
  simp_rw [pt] at P
  rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul,
    Complex.ofReal_eq_one, intervalIntegral.integral_const_mul] at P
  have per : Function.Periodic (fun t => 1 / (A - 2 * (u * cos t + v * sin t))) (2 * π) := by
    intro t; simp
  have q := per.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at q
  rw [q]
  have := pi_pos
  field_simp at P ⊢
  linarith

lemma shell {m a b : ℝ} (m0 : 0 < m) (a0 : 0 ≤ a) (ab : a ≤ b) :
    (∫ y in a..b, 1 / (y + m ^ 2)) = log ((b + m ^ 2) / (a + m ^ 2)) := by
  have m2 : 0 < m ^ 2 := by positivity
  simp only [one_div]
  rw [intervalIntegral.integral_comp_add_right (fun x => x⁻¹),
    integral_inv_of_pos (by linarith) (by linarith)]

/-- The axial integral. -/
lemma z_int {R p q r m : ℝ} (R0 : 0 < R) (q0 : 0 < q) (r0 : 0 < r) (hr : r ^ 2 = q + p ^ 2)
    (m0 : 0 < m) :
    IntervalIntegrable (fun z => 2 * π /
      √((R ^ 2 + r ^ 2 + m ^ 2 - 2 * z * p) ^ 2 - 4 * ((R ^ 2 - z ^ 2) * q))) volume (-R) R ∧
    (∫ z in (-R)..R, 2 * π / √((R ^ 2 + r ^ 2 + m ^ 2 - 2 * z * p) ^ 2 - 4 * ((R ^ 2 - z ^ 2) * q)))
      = π / r * ∫ y in ((R - r) ^ 2)..((R + r) ^ 2), 1 / (y + m ^ 2) := by
  set M := R ^ 2 + r ^ 2 + m ^ 2 with hM
  have m2 : 0 < m ^ 2 := by positivity
  have M0 : 2 * r * R < M := by nlinarith [sq_nonneg (R - r)]
  have rR : 0 < r * R := mul_pos r0 R0
  have pr : |p| < r := abs_lt_of_sq_lt_sq (by nlinarith) r0.le
  obtain ⟨p1, p2⟩ := abs_lt.1 pr
  set X : ℝ → ℝ := fun z => (M - 2 * z * p) ^ 2 - 4 * ((R ^ 2 - z ^ 2) * q) with hX
  have key : ∀ z, (2 * r) ^ 2 * X z - (4 * r ^ 2 * z - 2 * M * p) ^ 2
      = 4 * q * (M ^ 2 - 4 * r ^ 2 * R ^ 2) := by
    intro z
    have : q = r ^ 2 - p ^ 2 := by linarith
    simp only [hX]; rw [this]; ring
  have kp : 0 < 4 * q * (M ^ 2 - 4 * r ^ 2 * R ^ 2) := by
    refine mul_pos (by linarith) ?_
    nlinarith
  have Xp : ∀ z, 0 < X z := by
    intro z
    have := key z
    have h2 : 0 < (2 * r) ^ 2 * X z := by nlinarith [sq_nonneg (4 * r ^ 2 * z - 2 * M * p)]
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h2
  have Lp : ∀ z, 0 < 2 * r * √(X z) + (4 * r ^ 2 * z - 2 * M * p) := by
    intro z
    have s2 := sq_sqrt (Xp z).le
    have s0 : 0 < 2 * r * √(X z) := mul_pos (by linarith) (sqrt_pos.2 (Xp z))
    have := key z
    have h : |4 * r ^ 2 * z - 2 * M * p| < 2 * r * √(X z) :=
      abs_lt_of_sq_lt_sq (by rw [mul_pow, s2]; linarith) s0.le
    linarith [(abs_lt.1 h).1]
  have Xd : ∀ z, HasDerivAt X (8 * r ^ 2 * z - 4 * M * p) z := by
    intro z
    have a := (((hasDerivAt_id z).const_mul (2 * p)).const_sub M).pow 2
    have b := ((((hasDerivAt_pow 2 z).const_sub (R ^ 2)).mul_const q).const_mul 4)
    have e : X = fun z => (M - 2 * p * id z) ^ 2 - 4 * ((R ^ 2 - z ^ 2) * q) := by
      funext z; simp only [hX, id]; ring
    rw [e]
    refine (a.sub b).congr_deriv ?_
    have : q = r ^ 2 - p ^ 2 := by linarith
    rw [this]; simp only [id]; push_cast; ring
  have der : ∀ z ∈ uIcc (-R) R, HasDerivAt
      (fun z => π / r * log (2 * r * √(X z) + (4 * r ^ 2 * z - 2 * M * p))) (2 * π / √(X z)) z := by
    intro z _
    have s0 := sqrt_pos.2 (Xp z)
    have d := ((((Xd z).sqrt (Xp z).ne').const_mul (2 * r)).add
      (((hasDerivAt_id z).const_mul (4 * r ^ 2)).sub_const (2 * M * p))).log (Lp z).ne'
    refine (d.const_mul (π / r)).congr_deriv ?_
    have l := Lp z
    simp only [id, Pi.add_apply] at l ⊢
    rw [div_mul_div_comm, div_eq_div_iff (mul_pos r0 l).ne' s0.ne']
    field_simp
    ring
  have Xc : Continuous X := by simp only [hX]; fun_prop
  have ii : IntervalIntegrable (fun z => 2 * π / √(X z)) volume (-R) R :=
    (continuous_const.div (Xc.sqrt) fun z => (sqrt_pos.2 (Xp z)).ne').intervalIntegrable _ _
  refine ⟨ii, ?_⟩
  rw [integral_eq_sub_of_hasDerivAt der ii, shell m0 (sq_nonneg _) (by nlinarith), ← mul_sub,
    ← log_div (Lp _).ne' (Lp _).ne']
  have a1 : √(X R) = M - 2 * R * p := by
    rw [← sqrt_sq (show 0 ≤ M - 2 * R * p by nlinarith)]; congr 1; simp only [hX]; ring
  have a2 : √(X (-R)) = M + 2 * R * p := by
    rw [← sqrt_sq (show 0 ≤ M + 2 * R * p by nlinarith)]; congr 1; simp only [hX]; ring
  rw [a1, a2]
  congr 2
  have e1 : 2 * r * (M - 2 * R * p) + (4 * r ^ 2 * R - 2 * M * p) = 2 * (r - p) * (M + 2 * r * R) := by
    ring
  have e2 : 2 * r * (M + 2 * R * p) + (4 * r ^ 2 * -R - 2 * M * p) = 2 * (r - p) * (M - 2 * r * R) := by
    ring
  rw [e1, e2, mul_div_mul_left _ _ (by linarith : 2 * (r - p) ≠ 0)]
  congr 1 <;> rw [hM] <;> ring

/-- Squared distance from the point with height `z` and azimuth `t` on the sphere of radius `R`
about the origin to `(p, q, s)`. -/
def dsq (R z t p q s : ℝ) : ℝ :=
  (√(R ^ 2 - z ^ 2) * cos t - p) ^ 2 + (√(R ^ 2 - z ^ 2) * sin t - q) ^ 2 + (z - s) ^ 2

/-- The potential `1/(|·|²+m²)` integrated over a sphere, at a point off the axis. -/
lemma sph {R p q s r m : ℝ} (R0 : 0 < R) (pq : 0 < p ^ 2 + q ^ 2) (r0 : 0 < r)
    (hr : r ^ 2 = p ^ 2 + q ^ 2 + s ^ 2) (m0 : 0 < m) :
    (∫⁻ z in Ioo (-R) R, ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (1 / (dsq R z t p q s + m ^ 2)))
      = ENNReal.ofReal (π / r) *
        ∫⁻ y in Ioo ((R - r) ^ 2) ((R + r) ^ 2), ENNReal.ofReal (1 / (y + m ^ 2)) := by
  have m2 : 0 < m ^ 2 := by positivity
  obtain ⟨ii, val⟩ := z_int (p := s) (q := p ^ 2 + q ^ 2) R0 pq r0 (by linarith) m0
  have pp := pi_pos
  have inner : ∀ z ∈ Ioo (-R) R,
      (∫⁻ t in Ioo (-π) π, ENNReal.ofReal (1 / (dsq R z t p q s + m ^ 2)))
      = ENNReal.ofReal (2 * π / √((R ^ 2 + r ^ 2 + m ^ 2 - 2 * z * s) ^ 2
          - 4 * ((R ^ 2 - z ^ 2) * (p ^ 2 + q ^ 2)))) := by
    intro z hz
    have z2 : 0 < R ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have s2 := sq_sqrt z2.le
    set ρ := √(R ^ 2 - z ^ 2) with hρ
    set A := R ^ 2 + r ^ 2 + m ^ 2 - 2 * z * s with hA
    have e : ∀ t, dsq R z t p q s + m ^ 2 = A - 2 * (ρ * p * cos t + ρ * q * sin t) := by
      intro t
      unfold dsq
      rw [← hρ, hA, hr]
      have := sin_sq_add_cos_sq t
      have h3 : ρ ^ 2 * (sin t ^ 2 + cos t ^ 2) = R ^ 2 - z ^ 2 := by rw [this, s2, mul_one]
      linear_combination h3
    have A1 : A = ρ ^ 2 + (p ^ 2 + q ^ 2) + (z - s) ^ 2 + m ^ 2 := by rw [hA, s2, hr]; ring
    have A0 : 0 < A := by rw [A1]; positivity
    have uv : 4 * ((ρ * p) ^ 2 + (ρ * q) ^ 2) < A ^ 2 := by
      have x0 : 0 ≤ ρ ^ 2 + (p ^ 2 + q ^ 2) := by positivity
      have x1 : ρ ^ 2 + (p ^ 2 + q ^ 2) < A := by rw [A1]; nlinarith [sq_nonneg (z - s)]
      nlinarith [sq_nonneg (ρ ^ 2 - (p ^ 2 + q ^ 2))]
    have pos : ∀ t, 0 < A - 2 * (ρ * p * cos t + ρ * q * sin t) := by
      intro t; rw [← e]; unfold dsq; positivity
    have ct : Continuous fun t => 1 / (A - 2 * (ρ * p * cos t + ρ * q * sin t)) :=
      continuous_const.div (by fun_prop) fun t => (pos t).ne'
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((ct.integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun t => (one_div_pos.2 (pos t)).le), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith), phi_int A0 uv]
    congr 4
    rw [mul_pow, mul_pow, ← mul_add, s2]
  rw [setLIntegral_congr_fun measurableSet_Ioo inner,
    ← ofReal_integral_eq_lintegral_ofReal
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 ii).mono_set
        Ioo_subset_Ioc_self) (ae_of_all _ fun t => by positivity),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), val,
    ENNReal.ofReal_mul (by positivity)]
  congr 1
  have le : (R - r) ^ 2 ≤ (R + r) ^ 2 := by nlinarith [mul_pos R0 r0]
  have cy : ContinuousOn (fun y : ℝ => 1 / (y + m ^ 2)) (Icc ((R - r) ^ 2) ((R + r) ^ 2)) :=
    continuousOn_const.div (by fun_prop) fun y hy => by
      have h1 : (R - r) ^ 2 ≤ y := hy.1
      have h2 := sq_nonneg (R - r)
      exact (show 0 < y + m ^ 2 by linarith).ne'
  rw [intervalIntegral.integral_of_le le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (cy.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => ?_)
  have h1 : (R - r) ^ 2 < y := hy.1
  have h2 := sq_nonneg (R - r)
  exact (one_div_pos.2 (show 0 < y + m ^ 2 by linarith)).le

/-- The point with squared distance `s` from the axis, azimuth `t`, height `z`. -/
def pt (s t z : ℝ) : (ℝ × ℝ) × ℝ := ((√s * cos t, √s * sin t), z)

lemma pt_meas : Measurable fun p : ℝ × ℝ × ℝ => pt p.1 p.2.1 p.2.2 := by unfold pt; fun_prop

lemma sq_subst (h : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi (0:ℝ), h s = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (2 * r) * h (r ^ 2) := by
  have im : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩; exact pow_pos (mem_Ioi.1 hr) 2
    · intro hs; exact ⟨√s, sqrt_pos.2 hs, sq_sqrt (le_of_lt hs)⟩
  have e := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0:ℝ)) (f := fun r => r ^ 2)
    (f' := fun r => 2 * r) measurableSet_Ioi
    (fun x _ => ((hasDerivAt_pow 2 x).congr_deriv (by push_cast; ring)).hasDerivWithinAt)
    (fun a ha b hb hab => by
      have := (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).1 hab; exact this) h
  rw [im] at e
  rw [e]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  show ENNReal.ofReal |2 * r| * h (r ^ 2) = _
  rw [abs_of_pos (mul_pos two_pos (mem_Ioi.1 hr))]

lemma affine (a b : ℝ) (a0 : a ≠ 0) {h : ℝ → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ s, h s = ENNReal.ofReal |a| * ∫⁻ x, h (a * x + b) := by
  rw [← lintegral_map (f := fun y => h (y + b)) (hm.comp (measurable_add_const b))
    (measurable_const_mul a), ← smul_eq_mul, ← lintegral_smul_measure,
    Real.smul_map_volume_mul_left a0, lintegral_add_right_eq_self]

/-- Cylindrical coordinates with the squared distance from the axis as variable. -/
lemma cyl {H : (ℝ × ℝ) × ℝ → ℝ≥0∞} (hm : Measurable H) :
    ∫⁻ q, H q = ∫⁻ z, ∫⁻ s in Ioi (0:ℝ), ∫⁻ t in Ioo (-π) π,
      ENNReal.ofReal (1 / 2) * H (pt s t z) := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hm]
  refine lintegral_congr fun z => ?_
  rw [← lintegral_comp_polarCoord_symm, sq_subst]
  simp only [polarCoord_target, polarCoord_symm_apply, smul_eq_mul]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by
    refine Measurable.aemeasurable ?_
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul (hm.comp (by fun_prop)))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have r0 : 0 < r := hr
  simp only
  have mt : Measurable fun t => ENNReal.ofReal (1 / 2) * H (pt (r ^ 2) t z) :=
    (hm.comp (pt_meas.comp (by fun_prop : Measurable fun t : ℝ => (r ^ 2, t, z)))).const_mul _
  rw [← lintegral_const_mul _ mt]
  refine lintegral_congr fun t => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
  unfold pt
  rw [sqrt_sq r0.le]
  congr 2
  ring

lemma inv_sq {a b : ℝ} (a0 : 0 < a) (ab : a ≤ b) : ∫ z in a..b, 1 / z ^ 2 = 1 / a - 1 / b := by
  have ne : ∀ z ∈ uIcc a b, z ≠ 0 := fun z hz => by
    rw [uIcc_of_le ab] at hz; linarith [hz.1]
  rw [integral_eq_sub_of_hasDerivAt (f := fun z => -(1 / z)) (fun z hz => ?_)]
  · ring
  · refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun z hz => ?_)
    exact pow_ne_zero 2 (ne z hz)
  · have := ((hasDerivAt_inv (ne z hz)).neg)
    simp only [one_div] at this ⊢
    exact this.congr_deriv (by ring)

lemma sq_sub {α β : ℝ} (α0 : 0 ≤ α) (ab : α ≤ β) (F : ℝ → ℝ) :
    ∫ σ in Ioo (α ^ 2) (β ^ 2), F σ = ∫ s in α..β, 2 * s * F (s ^ 2) := by
  have im : (fun r : ℝ => r ^ 2) '' Ioo α β = Ioo (α ^ 2) (β ^ 2) := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨pow_lt_pow_left₀ hr.1 α0 two_ne_zero,
        pow_lt_pow_left₀ hr.2 (α0.trans hr.1.le) two_ne_zero⟩
    · intro hs
      have s0 : 0 ≤ s := (sq_nonneg α).trans hs.1.le
      exact ⟨√s, ⟨lt_sqrt_of_sq_lt hs.1, (sqrt_lt' (by
        rcases (α0.trans ab).eq_or_lt with h | h
        · exfalso; rw [← h] at hs; linarith [hs.2, hs.1, sq_nonneg α]
        · exact h)).2 hs.2⟩, sq_sqrt s0⟩
  have e := integral_image_eq_integral_abs_deriv_smul (s := Ioo α β) (f := fun r : ℝ => r ^ 2)
    (f' := fun r => 2 * r) measurableSet_Ioo
    (fun x _ => ((hasDerivAt_pow 2 x).congr_deriv (by push_cast; ring)).hasDerivWithinAt)
    (fun a ha b hb hab =>
      (sq_eq_sq₀ (α0.trans ha.1.le) (α0.trans hb.1.le)).1 hab) F
  rw [im] at e
  rw [e, intervalIntegral.integral_of_le ab, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  show |2 * r| • F (r ^ 2) = _
  rw [abs_of_nonneg (by linarith [hr.1]), smul_eq_mul]

lemma logs {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    (∫ s in (1 - k)..(1:ℝ), (s + k / 2)⁻¹) = ell k ∧
    (∫ s in (1:ℝ)..(1 + k), (s - k / 2)⁻¹) = ell k ∧
    (∫ s in (1 - k)..(1 + k), (s + 1)⁻¹) = ell k := by
  have a : (2 : ℝ) - k ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_comp_add_right (fun x => x⁻¹),
      integral_inv_of_pos (by linarith) (by linarith)]
    unfold ell; congr 1
    rw [show 1 - k + k / 2 = (2 - k) / 2 by ring, show 1 + k / 2 = (2 + k) / 2 by ring]
    field_simp
  · rw [intervalIntegral.integral_comp_sub_right (fun x => x⁻¹),
      integral_inv_of_pos (by linarith) (by linarith)]
    unfold ell; congr 1
    rw [show 1 + k - k / 2 = (2 + k) / 2 by ring, show 1 - k / 2 = (2 - k) / 2 by ring]
    field_simp
  · rw [intervalIntegral.integral_comp_add_right (fun x => x⁻¹),
      integral_inv_of_pos (by linarith) (by linarith)]
    unfold ell; congr 1
    rw [show 1 + k + 1 = 2 + k by ring, show 1 - k + 1 = 2 - k by ring]

lemma ii_inv {a b c : ℝ} (ab : a ≤ b) (h : 0 < a + c) :
    IntervalIntegrable (fun s : ℝ => (s + c)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable ((continuousOn_id.add continuousOn_const).inv₀ ?_)
  intro s hs
  rw [uIcc_of_le ab] at hs
  show s + c ≠ 0
  linarith [hs.1]

/-- Fubini for a bounded kernel against the screened weight. -/
lemma sw {k m a b C : ℝ} (m0 : 0 < m) (ab : a ≤ b) {M : ℝ → ℝ → ℝ} (Mm : Measurable M.uncurry)
    (C0 : 0 ≤ C) (bd : ∀ s ∈ Ioc a b, ∀ y ∈ Ioc 0 ((2 + k) ^ 2), |M s y| ≤ C) :
    (∫ s in a..b, ∫ y in (0:ℝ)..(2 + k) ^ 2, M s y / (y + m ^ 2))
      = (∫ y in (0:ℝ)..(2 + k) ^ 2, (∫ s in a..b, M s y) / (y + m ^ 2)) ∧
    IntervalIntegrable (fun y => (∫ s in a..b, M s y) / (y + m ^ 2)) volume 0 ((2 + k) ^ 2) := by
  have m2 : 0 < m ^ 2 := by positivity
  constructor
  · rw [R5.E5L.Sum.swap_bdd (C := C / m ^ 2) (F := fun s y => M s y / (y + m ^ 2))]
    · exact intervalIntegral.integral_congr fun y _ => intervalIntegral.integral_div _ _
    · exact Mm.div (by fun_prop)
    · intro s hs y hy
      rw [uIoc_of_le ab] at hs
      rw [uIoc_of_le (sq_nonneg _)] at hy
      rw [abs_div, abs_of_pos (by linarith [hy.1] : 0 < y + m ^ 2)]
      exact div_le_div₀ C0 (bd s hs y hy) m2 (by linarith [hy.1])
  · refine R5.E5L.Sum.ii_bdd (C := C * |b - a| / m ^ 2) (Measurable.div ?_ (by fun_prop))
      fun y hy => ?_
    · simp_rw [intervalIntegral.integral_of_le ab]
      exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))
        (f := fun w : ℝ × ℝ => M w.2 w.1) (Mm.comp measurable_swap).stronglyMeasurable).measurable
    · rw [uIoc_of_le (sq_nonneg _)] at hy
      rw [abs_div, abs_of_pos (by linarith [hy.1] : 0 < y + m ^ 2)]
      refine div_le_div₀ (by positivity) ?_ m2 (by linarith [hy.1])
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le ab] at hs
      rw [Real.norm_eq_abs]; exact bd s hs y hy

/-- `z/(w - kz)`. -/
def aa (k : ℝ) (w : ℂ) (z : ℝ) : ℂ := z / (w - k * z)

/-- In a sector about the imaginary axis `aa` is bounded. -/
lemma aa_bd {k κ : ℝ} (k0 : 0 < k) (κ0 : 0 < κ) {w : ℂ} (h0 : 0 < w.im) (h : κ * ‖w‖ ≤ w.im)
    (z : ℝ) : ‖aa k w z‖ ≤ (1 + 1 / κ) / k := by
  have i : w.im ≤ ‖w - k * z‖ := by
    have := Complex.abs_im_le_norm (w - k * z)
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
      zero_mul, add_zero, sub_zero] at this
    exact (le_abs_self _).trans this
  have d0 : 0 < ‖w - k * z‖ := h0.trans_le i
  have w1 : ‖w‖ ≤ 1 / κ * ‖w - k * z‖ := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ κ0]; linarith
  have t : k * |z| ≤ ‖w - k * z‖ + ‖w‖ := by
    have := norm_sub_le w (w - k * z)
    rw [sub_sub_cancel, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos k0] at this
    linarith
  unfold aa
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_div_iff₀ d0 k0]
  linarith

lemma aa_meas (k : ℝ) (w : ℂ) : Measurable (aa k w) := by unfold aa; fun_prop

lemma aa_lim {k : ℝ} (k0 : 0 < k) {z : ℝ} (z0 : z ≠ 0) {l : Filter ℂ} (hl : l ≤ 𝓝 0) :
    Tendsto (fun w => aa k w z) l (𝓝 (-(1 / k : ℝ) : ℂ)) := by
  have kz : (k : ℂ) * z ≠ 0 := by
    rw [← Complex.ofReal_mul]; exact Complex.ofReal_ne_zero.2 (mul_ne_zero k0.ne' z0)
  have c : Tendsto (fun w : ℂ => (z : ℂ) / (w - k * z)) (𝓝 0) (𝓝 ((z : ℂ) / (0 - k * z))) :=
    tendsto_const_nhds.div (tendsto_id.sub_const _) (by rw [zero_sub]; exact neg_ne_zero.2 kz)
  have e : (z : ℂ) / (0 - k * z) = (-(1 / k : ℝ) : ℂ) := by
    have h1 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 k0.ne'
    have h2 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 z0
    push_cast; field_simp; ring
  rw [e] at c
  exact c.mono_left hl

lemma wt {k m C : ℝ} (m0 : 0 < m) {g : ℝ → ℝ} (gm : Measurable g)
    (h : ∀ y ∈ Ioc 0 ((2 + k) ^ 2), |g y| ≤ C) :
    IntervalIntegrable (fun y => g y / (y + m ^ 2)) volume 0 ((2 + k) ^ 2) := by
  have m2 : 0 < m ^ 2 := by positivity
  refine R5.E5L.Sum.ii_bdd (C := C / m ^ 2) (gm.div (by fun_prop)) fun y hy => ?_
  rw [uIoc_of_le (sq_nonneg _)] at hy
  have := h y hy
  rw [abs_div, abs_of_pos (by linarith [hy.1] : 0 < y + m ^ 2)]
  exact div_le_div₀ ((abs_nonneg _).trans this) this m2 (by linarith [hy.1])

theorem phi_int_nonvacuous : ∃ A u v : ℝ, 0 < A ∧ 4 * (u ^ 2 + v ^ 2) < A ^ 2 :=
  ⟨5, 2, 0, by norm_num, by norm_num⟩

/-- The integral of `1/(5 - 4 cos t)` over a period is `2π/3`. -/
theorem phi_int_instance : (∫ t in (-π)..π, 1 / (5 - 2 * (2 * cos t + 0 * sin t))) = 2 * π / 3 := by
  rw [phi_int (by norm_num) (by norm_num), show (5:ℝ) ^ 2 - 4 * (2 ^ 2 + 0 ^ 2) = 3 ^ 2 by norm_num,
    sqrt_sq (by norm_num)]

theorem sph_nonvacuous : ∃ R p q s r m : ℝ, 0 < R ∧ 0 < p ^ 2 + q ^ 2 ∧ 0 < r ∧
    r ^ 2 = p ^ 2 + q ^ 2 + s ^ 2 ∧ 0 < m :=
  ⟨1, 1, 0, 0, 1, 1, by norm_num⟩

end R11.E11.Geo

#print axioms R11.E11.Geo.phi_int
#print axioms R11.E11.Geo.sph