import LongTable.P_myb3ztse_am090r
import LongTable.P_mya4gdgp_8q009t

/-!
Exchange gradient, file 6 of 6: `T` is the density of the screened static exchange response.

Everything in the statements is written out in this file; the imports serve the proofs.

`Pi1 k m w` is the file's transcription of the integral of Eq. (4) of arXiv:1506.08342v2 (static3.tex,
lines 160-171, read r-myb2ct82-g4dd6d), with mass = ħ = e² = k_F = 1, the wave vector of length `k` along
the third axis, `ω + i0⁺` replaced by a complex frequency `w` with `Im w > 0`, and the Coulomb
interaction `4π/|p|²` replaced by `4π/(|p|²+m²)` (screening wave number `m > 0`; the paper has `m = 0`).
`resp` is the limit `w = iη → 0`, times `π³` as in the paper's definition of `I(k)` (lines 191-194).
Not machine-checked: that the integral of Eq. (4) is the sum of the first-order exchange diagrams.
Not covered: `m = 0`, `k > 1/2`, and `w → 0` tangentially to the real axis.
-/

open intervalIntegral MeasureTheory Set Real Filter Topology
open scoped ENNReal
open R11.E11.Geo

noncomputable section

set_option maxHeartbeats 800000

namespace R11.E11.Final

/-- Momentum space, the third component along the wave vector. -/
abbrev P := (ℝ × ℝ) × ℝ

/-- `|p|²`. -/
def nsq (p : P) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
/-- Occupation at zero temperature, `k_F = 1`. -/
def n (p : P) : ℝ := if nsq p < 1 then 1 else 0
/-- Energy `p²/2`. -/
def en (p : P) : ℝ := nsq p / 2
/-- `p + k`. -/
def up (k : ℝ) (p : P) : P := (p.1, p.2 + k)
/-- The screened interaction. -/
def v (m : ℝ) (p : P) : ℝ := 4 * π / (nsq p + m ^ 2)

/-- The unsplit integrand. -/
def Ig (k m : ℝ) (w : ℂ) (p p' : P) : ℂ :=
  ((v m (p - p') * ((n p - n (up k p)) * (n p' - n (up k p'))) : ℝ) : ℂ)
    / (w + en p - en (up k p))
    * (1 / (w + en p - en (up k p)) - 1 / (w + en p' - en (up k p')))

def Pi1 (k m : ℝ) (w : ℂ) : ℂ :=
  2 * ∫ p : P, ∫ p' : P, 1 / ((2 * π) ^ 3 * (2 * π) ^ 3) * Ig k m w p p'

lemma fJ {k : ℝ} (q : P) : fk k q = J k q * q.2 := by
  unfold J
  by_cases h : q.2 = 0
  · rw [h, mul_zero]; unfold fk occ; simp [h]
  · field_simp

/-- The integrand in the variables centred between `p` and `p + k`. -/
lemma Ig_shift (k m : ℝ) (w : ℂ) (q q' : P) :
    Ig k m w (q + ((0, 0), -(k / 2))) (q' + ((0, 0), -(k / 2)))
      = 4 * π * (((fk k q * (fk k q' * vv m q q') : ℝ) : ℂ) / (w - k * q.2)
          * (1 / (w - k * q.2) - 1 / (w - k * q'.2))) := by
  have d : ∀ q : P, w + en (q + ((0, 0), -(k / 2))) - en (up k (q + ((0, 0), -(k / 2))))
      = w - k * q.2 := by
    intro q
    rw [add_sub_assoc, ← Complex.ofReal_sub, sub_eq_add_neg w, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg]
    congr 2
    simp only [en, nsq, up, Prod.fst_add, Prod.snd_add]; ring
  have f : ∀ q : P, n (q + ((0, 0), -(k / 2))) - n (up k (q + ((0, 0), -(k / 2)))) = fk k q := by
    intro q
    unfold fk occ n nsq up
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    rw [show q.2 + -(k / 2) + k = q.2 + k / 2 by ring, ← sub_eq_add_neg]
  have u : v m (q + ((0, 0), -(k / 2)) - (q' + ((0, 0), -(k / 2)))) = 4 * π * vv m q q' := by
    rw [add_sub_add_right_eq_sub]
    unfold v vv dist2 nsq
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [mul_one_div]; congr 1; ring
  unfold Ig
  rw [d, d, f, f, u]
  push_cast
  ring

lemma denom {k : ℝ} {w : ℂ} (h0 : 0 < w.im) (z : ℝ) : w - k * z ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact h0.ne' this

/-- Pointwise: the unsplit integrand is the difference of the two parts. -/
lemma pt_split {k m : ℝ} {w : ℂ} (h0 : 0 < w.im) (q q' : P) :
    ((fk k q * (fk k q' * vv m q q') : ℝ) : ℂ) / (w - k * q.2)
          * (1 / (w - k * q.2) - 1 / (w - k * q'.2))
      = (J k q : ℂ) * aa k w q.2 / (w - k * q.2) * ((fk k q' * vv m q q' : ℝ) : ℂ)
        - (E2 k m (q, q') : ℂ) * (aa k w q.2 * aa k w q'.2) := by
  have a := denom (k := k) h0 q.2
  have b := denom (k := k) h0 q'.2
  rw [fJ q, fJ q']
  unfold E2 aa
  push_cast
  simp only [div_eq_mul_inv]
  ring

lemma E2a_int {k m κ : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) (κ0 : 0 < κ) {w : ℂ}
    (h0 : 0 < w.im) (h : κ * ‖w‖ ≤ w.im) :
    Integrable (fun r : P × P => (E2 k m r : ℂ) * (aa k w r.1.2 * aa k w r.2.2))
      (volume.prod volume) := by
  refine (E2_int k0 k1 m0).ofReal.mul_bdd (c := (1 + 1 / κ) / k * ((1 + 1 / κ) / k)) ?_
    (ae_of_all _ fun r => ?_)
  · have := aa_meas k w
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · rw [norm_mul]
    exact mul_le_mul (aa_bd k0 κ0 h0 h _) (aa_bd k0 κ0 h0 h _) (norm_nonneg _) (by positivity)

/-- The unsplit double integral, for `Im w > 0`, as the two parts. -/
lemma split_int {k m κ : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) (κ0 : 0 < κ) {w : ℂ}
    (h0 : 0 < w.im) (h : κ * ‖w‖ ≤ w.im) :
    ∫ p : P, ∫ p' : P, Ig k m w p p'
      = 4 * π * ((∫ q, (E1 k m q : ℂ) * (aa k w q.2) ^ 2)
          - ∫ r : P × P, (E2 k m r : ℂ) * (aa k w r.1.2 * aa k w r.2.2) ∂(volume.prod volume)) := by
  have i2 := E2a_int k0 k1 m0 κ0 h0 h
  have i1 : Integrable fun q => (E1 k m q : ℂ) * (aa k w q.2) ^ 2 := by
    refine (E1_int k0 k1 m0).ofReal.mul_bdd (c := ((1 + 1 / κ) / k) ^ 2) ?_
      (ae_of_all _ fun r => ?_)
    · have := aa_meas k w
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (aa_bd k0 κ0 h0 h _) 2
  rw [← integral_add_right_eq_self _ (((0:ℝ), (0:ℝ)), -(k / 2))]
  have inner : ∀ᵐ q : P, (∫ p' : P, Ig k m w (q + ((0, 0), -(k / 2))) p')
      = 4 * π * ((E1 k m q : ℂ) * (aa k w q.2) ^ 2
        - ∫ q', (E2 k m (q, q') : ℂ) * (aa k w q.2 * aa k w q'.2)) := by
    filter_upwards [i2.prod_right_ae] with q hq
    rw [← integral_add_right_eq_self _ (((0:ℝ), (0:ℝ)), -(k / 2))]
    simp_rw [Ig_shift, pt_split h0]
    have i3 : Integrable fun q' : P => ((fk k q' * vv m q q' : ℝ) : ℂ) :=
      (pot_int m0 (fk_int k) q).ofReal
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub (i3.const_mul _) hq,
      MeasureTheory.integral_const_mul, integral_complex_ofReal]
    congr 2
    show _ * ((Fk k m q : ℝ) : ℂ) = _
    unfold E1
    by_cases z : q.2 = 0
    · have : J k q = 0 := by unfold J; rw [z, div_zero]
      simp [this]
    · have a := denom (k := k) h0 q.2
      have z' : (q.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 z
      unfold aa; push_cast; field_simp
  rw [integral_congr_ae inner, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub i1 i2.integral_prod_left, integral_prod _ i2]

/-- The unsplit integrand is absolutely integrable when `Im w > 0`. -/
theorem Ig_integrable {k m : ℝ} (m0 : 0 < m) {w : ℂ} (h0 : 0 < w.im) :
    Integrable (fun r : P × P => Ig k m w r.1 r.2) := by
  have inv : ∀ z : ℝ, ‖(w - k * z)⁻¹‖ ≤ w.im⁻¹ := by
    intro z
    have := Complex.abs_im_le_norm (w - k * z)
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
      zero_mul, add_zero, sub_zero] at this
    rw [norm_inv]
    exact inv_anti₀ h0 ((le_abs_self _).trans this)
  have b : Integrable (fun r : P × P => fk k r.1 * fk k r.2 * vv m r.1 r.2)
      (volume.prod volume) := ((fk_int k).mul_prod (fk_int k)).mul_bdd (c := 1 / m ^ 2)
    (vv_meas m).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (vv_bd m0 _ _).1]; exact (vv_bd m0 _ _).2)
  have c := (b.ofReal (𝕜 := ℂ)).mul_bdd (c := w.im⁻¹ * (w.im⁻¹ + w.im⁻¹))
    (g := fun r : P × P => (w - k * r.1.2)⁻¹ * ((w - k * r.1.2)⁻¹ - (w - k * r.2.2)⁻¹))
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun r => by
      rw [norm_mul]
      exact mul_le_mul (inv _) ((norm_sub_le _ _).trans (add_le_add (inv _) (inv _)))
        (norm_nonneg _) (inv_nonneg.2 h0.le))
  have d := (c.const_mul (4 * π : ℂ)).comp_add_right
    ((((0:ℝ), (0:ℝ)), k / 2), (((0:ℝ), (0:ℝ)), k / 2))
  refine d.congr (ae_of_all _ fun r => ?_)
  have e : ∀ q : P, q + ((0, 0), k / 2) + ((0, 0), -(k / 2)) = q := by
    intro q; ext <;> simp
  have h := Ig_shift k m w (r.1 + ((0, 0), k / 2)) (r.2 + ((0, 0), k / 2))
  rw [e, e] at h
  have gen : ∀ (a b c : ℝ) (x y : ℂ), 4 * (π : ℂ) * (((a * b * c : ℝ) : ℂ) * (x⁻¹ * (x⁻¹ - y⁻¹)))
      = 4 * π * (((a * (b * c) : ℝ) : ℂ) / x * (1 / x - 1 / y)) := by
    intro a b c x y; push_cast; simp only [div_eq_mul_inv]; ring
  exact (gen _ _ _ _ _).trans h.symm

lemma TB_m {k : ℝ} (k0 : 0 < k) : Measurable fun y => R5.E5L.Sum.TB k (√y) :=
  (kk_facts k0).1.const_mul _

/-- The limit in a sector about the imaginary axis. -/
theorem main {k m κ : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) (κ0 : 0 < κ) :
    Tendsto (fun w => (π : ℂ) ^ 3 * Pi1 k m w) (𝓝[{w : ℂ | 0 < w.im ∧ κ * ‖w‖ ≤ w.im}] 0)
      (𝓝 ((∫ y in (0:ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y / (y + m ^ 2) : ℝ) : ℂ)) := by
  set l := 𝓝[{w : ℂ | 0 < w.im ∧ κ * ‖w‖ ≤ w.im}] (0:ℂ)
  have hl : l ≤ 𝓝 0 := nhdsWithin_le_nhds
  have ev : ∀ᶠ w in l, 0 < w.im ∧ κ * ‖w‖ ≤ w.im := eventually_mem_nhdsWithin
  set A := (1 + 1 / κ) / k
  have L1 : Tendsto (fun w => ∫ q, (E1 k m q : ℂ) * (aa k w q.2) ^ 2) l
      (𝓝 (∫ q, (E1 k m q : ℂ) * (-(1 / k : ℝ) : ℂ) ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖E1 k m q‖ * A ^ 2)
      (Eventually.of_forall fun w => ?_) ?_ ((E1_int k0 k1 m0).norm.mul_const _)
      (ae_of_all _ fun q => ?_)
    · have := aa_meas k w
      exact ((E1_int k0 k1 m0).ofReal.aestronglyMeasurable).mul
        (Measurable.aestronglyMeasurable (by fun_prop))
    · filter_upwards [ev] with w hw
      refine ae_of_all _ fun q => ?_
      rw [norm_mul, Complex.norm_real, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (aa_bd k0 κ0 hw.1 hw.2 _) 2) (norm_nonneg _)
    · by_cases z : q.2 = 0
      · have : E1 k m q = 0 := by unfold E1 J; rw [z, div_zero, zero_mul]
        simp only [this, Complex.ofReal_zero, zero_mul]; exact tendsto_const_nhds
      · exact ((aa_lim k0 z hl).pow 2).const_mul _
  have L2 : Tendsto (fun w => ∫ r : P × P, (E2 k m r : ℂ) * (aa k w r.1.2 * aa k w r.2.2)
        ∂(volume.prod volume)) l
      (𝓝 (∫ r : P × P, (E2 k m r : ℂ) * ((-(1 / k : ℝ) : ℂ) * (-(1 / k : ℝ) : ℂ))
        ∂(volume.prod volume))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖E2 k m q‖ * (A * A))
      ?_ ?_ ((E2_int k0 k1 m0).norm.mul_const _) (ae_of_all _ fun q => ?_)
    · filter_upwards [ev] with w hw
      exact (E2a_int k0 k1 m0 κ0 hw.1 hw.2).aestronglyMeasurable
    · filter_upwards [ev] with w hw
      refine ae_of_all _ fun q => ?_
      rw [norm_mul, Complex.norm_real, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (aa_bd k0 κ0 hw.1 hw.2 _)
        (aa_bd k0 κ0 hw.1 hw.2 _) (norm_nonneg _) (by positivity)) (norm_nonneg _)
    · by_cases z : q.1.2 = 0
      · have : E2 k m q = 0 := by unfold E2 J; rw [z, div_zero, zero_mul, zero_mul]
        simp only [this, Complex.ofReal_zero, zero_mul]; exact tendsto_const_nhds
      by_cases z' : q.2.2 = 0
      · have : E2 k m q = 0 := by unfold E2 J; rw [z', div_zero, mul_zero, zero_mul]
        simp only [this, Complex.ofReal_zero, zero_mul]; exact tendsto_const_nhds
      · exact ((aa_lim k0 z hl).mul (aa_lim k0 z' hl)).const_mul _
  have Lm := (L1.sub L2).const_mul ((π : ℂ) ^ 3 * (2 * (1 / ((2 * π) ^ 3 * (2 * π) ^ 3) * (4 * π))))
  have val : (π : ℂ) ^ 3 * (2 * (1 / ((2 * π) ^ 3 * (2 * π) ^ 3) * (4 * π)))
      * ((∫ q, (E1 k m q : ℂ) * (-(1 / k : ℝ) : ℂ) ^ 2)
        - ∫ r : P × P, (E2 k m r : ℂ) * ((-(1 / k : ℝ) : ℂ) * (-(1 / k : ℝ) : ℂ))
        ∂(volume.prod volume))
      = ((∫ y in (0:ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y / (y + m ^ 2) : ℝ) : ℂ) := by
    have ib : IntervalIntegrable (fun y => R5.E5L.Sum.TB k (√y) / (y + m ^ 2)) volume 0 ((2 + k) ^ 2) :=
      wt m0 (TB_m k0) fun y _ => R5.E5L.Red.TB_abs k0
    have ia : IntervalIntegrable (fun y => R5.E5L.Sum.TA k (√y) / (y + m ^ 2)) volume 0 ((2 + k) ^ 2) := by
      have h := R6.E6LB.Final.I_integrable k0 k1 m0
      rw [R6.E6LB.Final.T_eq] at h
      refine (h.sub ib).congr fun y _ => ?_
      simp only [R5.E5L.Sum.T]; ring
    have s : (∫ y in (0:ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y / (y + m ^ 2))
        = (∫ y in (0:ℝ)..(2 + k) ^ 2, R5.E5L.Sum.TA k (√y) / (y + m ^ 2))
          + ∫ y in (0:ℝ)..(2 + k) ^ 2, R5.E5L.Sum.TB k (√y) / (y + m ^ 2) := by
      rw [← intervalIntegral.integral_add ia ib]
      exact intervalIntegral.integral_congr fun y _ => by simp only [R5.E5L.Sum.T]; ring
    have f1 : ∫ q, E1 k m q = _ := first k0 k1 m0
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal, f1, E2_val k0 k1 m0, s]
    have p0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_pos.ne'
    have kc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 k0.ne'
    push_cast
    field_simp
    ring
  rw [val] at Lm
  refine Lm.congr' ?_
  filter_upwards [ev] with w hw
  unfold Pi1
  simp_rw [MeasureTheory.integral_const_mul]
  rw [split_int k0 k1 m0 κ0 hw.1 hw.2]
  ring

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

/-- The density in the variable `y = Q²`. -/
def T (k y : ℝ) : ℝ := TA k (√y) + TB k (√y)

theorem T_eq : T = R5.E5L.Sum.T := rfl

/-! ### The static response -/

/-- `I(k,m)`: `π³` times the limit of `Pi1` as the frequency `iη` goes to `0`, `η > 0`. -/
def resp (k m : ℝ) : ℝ :=
  (limUnder (𝓝[>] (0:ℝ)) fun η : ℝ => (π : ℂ) ^ 3 * Pi1 k m (η * Complex.I)).re

/-- The limit in every sector `Im w ≥ κ|w|` about the imaginary axis exists; it is the integral
of `T` against the screened interaction. -/
theorem response_sector {k m κ : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) (κ0 : 0 < κ) :
    Tendsto (fun w => (π : ℂ) ^ 3 * Pi1 k m w) (𝓝[{w : ℂ | 0 < w.im ∧ κ * ‖w‖ ≤ w.im}] 0)
      (𝓝 ((∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2) : ℝ) : ℂ)) := main k0 k1 m0 κ0

theorem response_tendsto {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    Tendsto (fun η : ℝ => (π : ℂ) ^ 3 * Pi1 k m (η * Complex.I)) (𝓝[>] 0)
      (𝓝 ((∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2) : ℝ) : ℂ)) := by
  refine (response_sector k0 k1 m0 one_pos).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Tendsto (fun η : ℝ => (η : ℂ) * Complex.I) (𝓝 0) (𝓝 (((0:ℝ) : ℂ) * Complex.I)) :=
      (Continuous.tendsto (by fun_prop) 0)
    rw [Complex.ofReal_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have h : 0 < η := hη
    show 0 < ((η : ℂ) * Complex.I).im ∧ 1 * ‖(η : ℂ) * Complex.I‖ ≤ ((η : ℂ) * Complex.I).im
    simp [abs_of_pos h, h]

/-- **`T` is the density of the screened static exchange response.** -/
theorem response_eq {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    resp k m = ∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2) := by
  unfold resp
  rw [(response_tendsto k0 k1 m0).limUnder_eq, Complex.ofReal_re]

/-- The local term. -/
def Iloc (m : ℝ) : ℝ := -1 + m ^ 2 / 4 * log (1 + 4 / m ^ 2)

/-- The `k²` coefficient of the response. -/
def K (k m : ℝ) : ℝ := (resp k m - Iloc m) / k ^ 2

lemma K_old {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    K k m = R6.E6LB.Final.K k m := by
  unfold K; rw [response_eq k0 k1 m0]; rfl

/-- The local term is the `k → 0` limit of the response at fixed screening. -/
theorem local_term {m : ℝ} (m0 : 0 < m) (m1 : m < 1) :
    Tendsto (fun k => resp k m) (𝓝[>] 0) (𝓝 (Iloc m)) := by
  set C : ℝ := 6 * (12 + 10 * 31) + 1
  have b : ∀ᶠ k in 𝓝[>] (0:ℝ), |resp k m - Iloc m| ≤ C * k ^ 2 := by
    have e : 0 < min (1 / 2) (1 - m) := lt_min (by norm_num) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT e] with k hk
    have k0 := hk.1
    have k1 : k < 1 / 2 := hk.2.trans_le (min_le_left _ _)
    have k2 : k < 1 - m := hk.2.trans_le (min_le_right _ _)
    have r1 : k ^ 2 + m ^ 2 < 1 := by nlinarith
    have r0 : 0 < k ^ 2 + m ^ 2 := by positivity
    have h := R4.E4L.Response.error_bound (T := R5.E5L.Sum.T) (B := 31) (by norm_num)
      (fun k hk => R5.E5L.Red.phys_of_inner_first hk.1 hk.2.le
        (R6.E6.Inner.inner hk.1 hk.2.le) (R6.E6LA.Third.first hk.1 hk.2.le)) ⟨k0, k1⟩ m0 r1
    have l : (k ^ 2 + m ^ 2) * (1 + log (1 / (k ^ 2 + m ^ 2))) ≤ 1 := by
      have := log_le_sub_one_of_pos (one_div_pos.2 r0)
      calc _ ≤ (k ^ 2 + m ^ 2) * (1 / (k ^ 2 + m ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) r0.le
        _ = 1 := by field_simp
    have F := R3.E3L.Ray.F_bounds (div_pos k0 m0).le
    have o : R4.E4L.Setup.K R5.E5L.Sum.T k m = K k m := by
      rw [K_old k0 k1.le m0]; exact (congrFun (congrFun R6.E6LB.Final.K_eq k) m).symm
    rw [o] at h
    have k2 : 0 < k ^ 2 := by positivity
    have hk : |K k m| ≤ C := by
      have a := abs_le.1 (h.trans (mul_le_mul_of_nonneg_left l (by norm_num)))
      refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [C] <;> linarith [F.1, F.2, a.1, a.2]
    have : resp k m - Iloc m = K k m * k ^ 2 := by unfold K; field_simp
    rw [this, abs_mul, abs_of_pos k2]
    exact mul_le_mul_of_nonneg_right hk k2.le
  have z : Tendsto (fun k : ℝ => C * k ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun k : ℝ => C * k ^ 2) (𝓝 0) (𝓝 (C * 0 ^ 2)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [zero_pow two_ne_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) b z)

/-- `x` is a limit point of `K` at the origin from the quadrant `k > 0`, `m > 0`. -/
def LimitPoint (x : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k m : ℝ, 0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧ |K k m - x| < ε

/-- **The limit points of the coefficient of the response are exactly `[1/36, 5/72]`.** -/
theorem limit_points (x : ℝ) : LimitPoint x ↔ 1 / 36 ≤ x ∧ x ≤ 5 / 72 := by
  rw [← R6.E6LB.Final.limit_points x]
  constructor <;> intro h ε ε0 δ δ0 <;>
    obtain ⟨k, m, k0, kd, m0, md, hx⟩ := h ε ε0 (min δ (1 / 2)) (lt_min δ0 (by norm_num)) <;>
    refine ⟨k, m, k0, kd.trans_le (min_le_left _ _), m0, md.trans_le (min_le_left _ _), ?_⟩ <;>
    have e := K_old k0 (kd.trans_le (min_le_right _ _)).le m0
  · rwa [← e]
  · rwa [e]

/-- The coefficient has no limit as `k` and the screening go to `0` together. -/
theorem no_limit : ¬ ∃ L : ℝ, Tendsto (fun p : ℝ × ℝ => K p.1 p.2)
    (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) (𝓝 L) := by
  rintro ⟨L, h⟩
  refine R6.E6LB.Final.no_limit ⟨L, h.congr' ?_⟩
  have a : ∀ᶠ p : ℝ × ℝ in 𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0), p.1 < 1 / 2 :=
    nhdsWithin_le_nhds ((isOpen_Iio.preimage continuous_fst).mem_nhds
      (show (0:ℝ) < 1 / 2 by norm_num))
  filter_upwards [a, self_mem_nhdsWithin] with p hp q
  exact K_old q.1 hp.le q.2

/-! ### Witnesses -/

theorem response_eq_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m :=
  ⟨1 / 2, 1, by norm_num, le_rfl, one_pos⟩

theorem response_sector_nonvacuous : ∃ k m κ : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m ∧ 0 < κ :=
  ⟨1 / 2, 1, 1, by norm_num, le_rfl, one_pos, one_pos⟩

theorem local_term_nonvacuous : ∃ m : ℝ, 0 < m ∧ m < 1 := ⟨1 / 2, by norm_num, by norm_num⟩

theorem Ig_integrable_nonvacuous : ∃ (_ : ℝ) (m : ℝ) (w : ℂ), 0 < m ∧ 0 < w.im :=
  ⟨1, 1, Complex.I, one_pos, by simp⟩

/-- At `k = 1/2`, strong screening: `m² I → -2 f²`, `f = 1/2 + (15/16) ln(5/3)` the static Lindhard
function. -/
theorem response_eq_instance : Tendsto (fun m : ℝ => m ^ 2 * resp (1 / 2) m) atTop
    (𝓝 (-(2 * (1 / 2 + 15 / 16 * log (5 / 3)) ^ 2))) := by
  have hf : R3.E3L.SmallK.f (1 / 2 / 2) = 1 / 2 + 15 / 16 * log (5 / 3) := by
    unfold R3.E3L.SmallK.f; norm_num
  rw [← hf, ← R5.E5L.Sum.sum_rule (k := 1 / 2) (by norm_num) le_rfl]
  have k0 : (0:ℝ) < 1 / 2 := by norm_num
  have e : (fun m : ℝ => ∫ y in (0:ℝ)..(2 + 1 / 2) ^ 2,
      R5.E5L.Sum.T (1 / 2) y * (m ^ 2 / (y + m ^ 2))) =ᶠ[atTop] fun m => m ^ 2 * resp (1 / 2) m := by
    filter_upwards [eventually_gt_atTop 0] with m m0
    rw [response_eq k0 le_rfl m0, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ => by simp only [T_eq]; ring
  refine Tendsto.congr' e ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 31)
    (Eventually.of_forall fun m => (Measurable.mul (R5.E5L.Red.T_meas k0)
      (by fun_prop)).aestronglyMeasurable) ?_ intervalIntegrable_const (ae_of_all _ fun y hy => ?_)
  · refine Eventually.of_forall fun m => ae_of_all _ fun y hy => ?_
    rw [uIoc_of_le (by norm_num)] at hy
    have t := R5.E5L.Red.T_abs k0 le_rfl hy.2
    have p : 0 < y + m ^ 2 := by nlinarith [hy.1, sq_nonneg m]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg m) p.le)]
    calc _ ≤ 31 * 1 := mul_le_mul t (by rw [div_le_one p]; linarith [hy.1])
          (div_nonneg (sq_nonneg m) p.le) (by norm_num)
      _ = 31 := by norm_num
  · have q : Tendsto (fun m : ℝ => y / (y + m ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
    have q' : Tendsto (fun m : ℝ => m ^ 2 / (y + m ^ 2)) atTop (𝓝 1) := by
      have := q.const_sub 1
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with m m0
      rw [uIoc_of_le (by norm_num)] at hy
      have : y + m ^ 2 ≠ 0 := by have := hy.1; positivity
      field_simp; ring
    simpa using q'.const_mul (R5.E5L.Sum.T (1 / 2) y)

/-- At screening `1/2` the uniform value is `-1 + (ln 17)/16`. -/
theorem local_term_instance :
    Tendsto (fun k => resp k (1 / 2)) (𝓝[>] 0) (𝓝 (-1 + log 17 / 16)) := by
  have h := local_term (m := 1 / 2) (by norm_num) (by norm_num)
  have e : Iloc (1 / 2) = -1 + log 17 / 16 := by unfold Iloc; norm_num; ring
  rwa [e] at h

/-- `1/36` and `5/72` are limit points, `0` is not. -/
theorem limit_points_instance : LimitPoint (1 / 36) ∧ LimitPoint (5 / 72) ∧ ¬ LimitPoint 0 :=
  ⟨(limit_points _).2 (by norm_num), (limit_points _).2 (by norm_num),
    fun h => by have := (limit_points _).1 h; norm_num at this⟩

end R11.E11.Final

#print axioms R11.E11.Final.response_sector
#print axioms R11.E11.Final.response_eq
#print axioms R11.E11.Final.Ig_integrable
#print axioms R11.E11.Final.local_term
#print axioms R11.E11.Final.limit_points
#print axioms R11.E11.Final.no_limit