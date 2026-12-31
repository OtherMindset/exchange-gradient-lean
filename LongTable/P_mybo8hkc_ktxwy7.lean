import LongTable.P_mybo5k16_j365ic
import LongTable.P_myb43i2l_d2o0wy

/-!
Exchange gradient, general interaction, file 3 of 4 (supporting): the integral of Eq. (4) of
arXiv:1506.08342v2 (as transcribed in myb43i2l-d2o0wy) with the interaction `4π g(q²/m²)/q²`, for `g`
measurable and bounded on `[0,∞)`, and its static limit as one absolutely convergent integral over pairs of
momenta (`lim_pairs`). The result is in file 4.
-/

open MeasureTheory Set Filter Topology Real

noncomputable section
set_option maxHeartbeats 1000000
namespace R15.X15E.Pairs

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
/-- The interaction `4π g(|p|²/m²)/|p|²`. -/
def v (g : ℝ → ℝ) (m : ℝ) (p : P) : ℝ := 4 * π * g (nsq p / m ^ 2) / nsq p
/-- The unsplit integrand. -/
def Ig (g : ℝ → ℝ) (k m : ℝ) (w : ℂ) (p p' : P) : ℂ :=
  ((v g m (p - p') * ((n p - n (up k p)) * (n p' - n (up k p'))) : ℝ) : ℂ)
    / (w + en p - en (up k p))
    * (1 / (w + en p - en (up k p)) - 1 / (w + en p' - en (up k p')))
/-- The integral of Eq. (4) with this interaction, at complex frequency `w`. -/
def Pi1 (g : ℝ → ℝ) (k m : ℝ) (w : ℂ) : ℂ :=
  2 * ∫ p : P, ∫ p' : P, 1 / ((2 * π) ^ 3 * (2 * π) ^ 3) * Ig g k m w p p'

/-! ### From the integral to one absolutely convergent double integral -/

open R15.X15E.Kern (Kc H1 H2 dif Jf)
local notation "Fo" => R12.E12B.Geo.f
local notation "K'" => R12.E12B.Geo.K
local notation "aa" => R11.E11.Geo.aa

/-- The coefficient function of the interaction. -/
def co (g : ℝ → ℝ) (m y : ℝ) : ℝ := g (y / m ^ 2)

lemma co_bd {g : ℝ → ℝ} {B : ℝ} (gB : ∀ s, 0 ≤ s → |g s| ≤ B) (m : ℝ) : ∀ y, 0 ≤ y → |co g m y| ≤ B :=
  fun y hy => gB _ (by positivity)

lemma co_meas {g : ℝ → ℝ} (gm : Measurable g) (m : ℝ) : Measurable (co g m) :=
  gm.comp (measurable_id.div_const _)

lemma Ig_shift (g : ℝ → ℝ) (k m : ℝ) (w : ℂ) (q q' : P) :
    Ig g k m w (q + ((0, 0), -(k / 2))) (q' + ((0, 0), -(k / 2)))
      = 4 * π * (((Fo (k / 2) q * (Fo (k / 2) q' * Kc (co g m) (q - q')) : ℝ) : ℂ) / (w - k * q.2)
          * (1 / (w - k * q.2) - 1 / (w - k * q'.2))) := by
  have d : ∀ q : P, w + en (q + ((0, 0), -(k / 2))) - en (up k (q + ((0, 0), -(k / 2))))
      = w - k * q.2 := by
    intro q
    rw [add_sub_assoc, ← Complex.ofReal_sub, sub_eq_add_neg w, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg]
    congr 2
    simp only [en, nsq, up, Prod.fst_add, Prod.snd_add]; ring
  have e : ∀ q : P, n (q + ((0, 0), -(k / 2))) - n (up k (q + ((0, 0), -(k / 2)))) = Fo (k / 2) q := by
    intro q
    unfold R12.E12B.Geo.f R12.E12B.Geo.n R12.E12B.Geo.nsq n nsq up
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    rw [show q.2 + -(k / 2) + k = q.2 + k / 2 by ring, ← sub_eq_add_neg]
  have u : v g m (q + ((0, 0), -(k / 2)) - (q' + ((0, 0), -(k / 2)))) = 4 * π * Kc (co g m) (q - q') := by
    rw [add_sub_add_right_eq_sub]
    unfold v Kc R12.E12B.Geo.K co
    rw [show R12.E12B.Geo.nsq (q - q') = nsq (q - q') from rfl]
    ring
  unfold Ig
  rw [d, d, e, e, u]
  push_cast
  ring

lemma denom {k : ℝ} {w : ℂ} (h0 : 0 < w.im) (z : ℝ) : w - k * z ≠ 0 := R11.E11.Final.denom h0 z

lemma inv_bd {k : ℝ} {w : ℂ} (h0 : 0 < w.im) (z : ℝ) : ‖(w - k * z)⁻¹‖ ≤ w.im⁻¹ := by
  have := R12.E12B.Core.inv_le h0 (k * z)
  rwa [Complex.ofReal_mul] at this

/-- The double integrand after the shift and the reflection. -/
def jt (c : ℝ → ℝ) (k : ℝ) (w : ℂ) (r : P × P) : ℂ :=
  ((H1 (k / 2) r * c (R12.E12B.Geo.nsq (r.1 - r.2)) : ℝ) : ℂ) * aa k w r.1.2 ^ 2
    - ((H2 (k / 2) r * c (R12.E12B.Geo.nsq (r.1 - r.2)) : ℝ) : ℂ) * (aa k w r.1.2 * aa k w r.2.2)

lemma f_zero_h (h : ℝ) {q : P} (hq : q.2 = 0) : Fo h q = 0 := by
  unfold R12.E12B.Geo.f R12.E12B.Geo.n R12.E12B.Geo.nsq
  simp only [hq, zero_sub, zero_add, neg_sq, sub_self]

/-- The inner integrals agree. -/
lemma inner {c : ℝ → ℝ} (cm : Measurable c) {B : ℝ} (cB : ∀ y, 0 ≤ y → |c y| ≤ B) {k : ℝ}
    (k0 : 0 < k) (k1 : k ≤ 1 / 2) {w : ℂ} (h0 : 0 < w.im) (q : P) :
    ∫ q' : P, ((Fo (k / 2) q * (Fo (k / 2) q' * Kc c (q - q')) : ℝ) : ℂ) / (w - k * q.2)
          * (1 / (w - k * q.2) - 1 / (w - k * q'.2)) = ∫ q' : P, jt c k w (q, q') := by
  have i0 := R15.X15E.Kern.fKc_int cm cB (show 0 < k / 2 by linarith) (by linarith) q
  obtain ⟨i1, e1⟩ := R15.X15E.Kern.pot_half cm cB (show 0 < k / 2 by linarith) (by linarith) q
  have i2 : Integrable fun q' : P => ((1 / 2 * dif (k / 2) q.2 q' * Kc c (q - q') : ℝ) : ℂ) := by
    have j : Integrable fun q' : P => 1 / 2 * dif (k / 2) q.2 q' * Kc c (q - q') :=
      (i1.const_mul (1 / 2)).congr (ae_of_all _ fun q' => by ring)
    exact j.ofReal
  have i0' : Integrable fun q' : P => ((Fo (k / 2) q' * Kc c (q - q') : ℝ) : ℂ) := i0.ofReal
  set a := w - k * q.2 with ha
  have a0 : a ≠ 0 := denom h0 _
  have i3 : Integrable fun q' : P => ((Fo (k / 2) q' * Kc c (q - q') : ℝ) : ℂ) * (w - k * q'.2)⁻¹ :=
    i0'.mul_bdd (c := w.im⁻¹) (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun q' => inv_bd h0 _)
  have L : ∀ q' : P, ((Fo (k / 2) q * (Fo (k / 2) q' * Kc c (q - q')) : ℝ) : ℂ) / a
          * (1 / a - 1 / (w - k * q'.2))
      = (Fo (k / 2) q : ℂ) / a ^ 2 * ((Fo (k / 2) q' * Kc c (q - q') : ℝ) : ℂ)
        - (Fo (k / 2) q : ℂ) / a * (((Fo (k / 2) q' * Kc c (q - q') : ℝ) : ℂ) * (w - k * q'.2)⁻¹) := by
    intro q'; push_cast; field_simp
  have M : ∀ q' : P, jt c k w (q, q')
      = (Fo (k / 2) q : ℂ) / a ^ 2 * ((1 / 2 * dif (k / 2) q.2 q' * Kc c (q - q') : ℝ) : ℂ)
        - (Fo (k / 2) q : ℂ) / a * (((Fo (k / 2) q' * Kc c (q - q') : ℝ) : ℂ) * (w - k * q'.2)⁻¹) := by
    intro q'
    unfold jt H1 H2 Jf Kc R11.E11.Geo.aa
    simp only
    rw [← ha]
    by_cases z : q.2 = 0
    · rw [f_zero_h _ z]; simp
    have z' : (q.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 z
    have b0 : w - k * q'.2 ≠ 0 := denom h0 _
    congr 1
    · push_cast; field_simp
    · by_cases y : q'.2 = 0
      · rw [f_zero_h _ y]; simp
      have y' : (q'.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 y
      push_cast; field_simp
  simp_rw [L, M]
  rw [MeasureTheory.integral_sub (i0'.const_mul _) (i3.const_mul _),
    MeasureTheory.integral_sub (i2.const_mul _) (i3.const_mul _), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul ((Fo (k / 2) q : ℂ) / a ^ 2), integral_complex_ofReal,
    integral_complex_ofReal, e1]

lemma c_int {c : ℝ → ℝ} (cm : Measurable c) {B : ℝ} (cB : ∀ y, 0 ≤ y → |c y| ≤ B) {H : P × P → ℝ}
    (Hi : Integrable H) : Integrable fun r : P × P => H r * c (R12.E12B.Geo.nsq (r.1 - r.2)) :=
  Hi.mul_bdd (c := B) (cm.comp (R12.E12B.Geo.nsq_meas.comp
    (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    (ae_of_all _ fun _ => cB _ (R12.E12B.Geo.nsq_nonneg _))

lemma aa_m1 (k : ℝ) (w : ℂ) : Measurable fun r : P × P => aa k w r.1.2 ^ 2 :=
  ((R11.E11.Geo.aa_meas k w).comp (by fun_prop : Measurable fun r : P × P => r.1.2)).pow_const 2
lemma aa_m2 (k : ℝ) (w : ℂ) : Measurable fun r : P × P => aa k w r.1.2 * aa k w r.2.2 :=
  ((R11.E11.Geo.aa_meas k w).comp (by fun_prop : Measurable fun r : P × P => r.1.2)).mul
    ((R11.E11.Geo.aa_meas k w).comp (by fun_prop : Measurable fun r : P × P => r.2.2))

lemma jt_int {c : ℝ → ℝ} (cm : Measurable c) {B : ℝ} (cB : ∀ y, 0 ≤ y → |c y| ≤ B) {k κ : ℝ}
    (k0 : 0 < k) (k1 : k ≤ 1 / 2) (κ0 : 0 < κ) {w : ℂ} (h0 : 0 < w.im) (h : κ * ‖w‖ ≤ w.im) :
    Integrable (jt c k w) := by
  have b := fun z => R11.E11.Geo.aa_bd k0 κ0 h0 h z
  have A0 : 0 ≤ (1 + 1 / κ) / k := by positivity
  refine (((c_int cm cB (R15.X15E.Kern.H1_int (h := k / 2) (by linarith) (by linarith))).ofReal
    (𝕜 := ℂ)).mul_bdd (c := ((1 + 1 / κ) / k) ^ 2) (aa_m1 k w).aestronglyMeasurable
      (ae_of_all _ fun _ => ?_)).sub
    (((c_int cm cB (R15.X15E.Kern.H2_int (h := k / 2) (by linarith) (by linarith))).ofReal
    (𝕜 := ℂ)).mul_bdd (c := (1 + 1 / κ) / k * ((1 + 1 / κ) / k)) (aa_m2 k w).aestronglyMeasurable
      (ae_of_all _ fun _ => ?_))
  · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (b _) 2
  · rw [norm_mul]; exact mul_le_mul (b _) (b _) (norm_nonneg _) A0

/-- The iterated integral of the source, for `w` in a sector, is one absolutely convergent integral. -/
lemma Pi1_eq {g : ℝ → ℝ} (gm : Measurable g) {B : ℝ} (gB : ∀ s, 0 ≤ s → |g s| ≤ B) {k m κ : ℝ}
    (k0 : 0 < k) (k1 : k ≤ 1 / 2) (κ0 : 0 < κ) {w : ℂ} (h0 : 0 < w.im) (h : κ * ‖w‖ ≤ w.im) :
    Pi1 g k m w = 2 * (1 / ((2 * π) ^ 3 * (2 * π) ^ 3) * (4 * π * ∫ r : P × P, jt (co g m) k w r)) := by
  have cm := co_meas gm m
  have cB := co_bd gB m
  unfold Pi1
  simp_rw [MeasureTheory.integral_const_mul]
  congr 2
  rw [← integral_add_right_eq_self _ (((0:ℝ), (0:ℝ)), -(k / 2))]
  have e : ∀ q : P, (∫ p' : P, Ig g k m w (q + ((0, 0), -(k / 2))) p')
      = 4 * π * ∫ q' : P, jt (co g m) k w (q, q') := by
    intro q
    rw [← integral_add_right_eq_self _ (((0:ℝ), (0:ℝ)), -(k / 2))]
    simp_rw [Ig_shift]
    rw [MeasureTheory.integral_const_mul, inner cm cB k0 k1 h0]
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, Measure.volume_eq_prod P P,
    integral_prod _ (jt_int cm cB k0 k1 κ0 h0 h)]

/-- The unsplit integrand is absolutely integrable when `Im w > 0`. -/
theorem integrand_integrable {g : ℝ → ℝ} (gm : Measurable g) (gB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B)
    {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) {w : ℂ} (h0 : 0 < w.im) :
    Integrable (fun r : P × P => Ig g k m w r.1 r.2) := by
  obtain ⟨B, gB⟩ := gB
  have a : Integrable (fun r : P × P => R12.E12B.Geo.ph (k / 2) 0 r
      * co g m (R12.E12B.Geo.nsq (r.1 - r.2))) (volume.prod volume) := c_int (co_meas gm m) (co_bd gB m)
    (R12.E12B.Geo.ph_int (h := k / 2) (m := 0) (by linarith) (by linarith))
  have b := (a.ofReal (𝕜 := ℂ)).mul_bdd (c := w.im⁻¹ * (w.im⁻¹ + w.im⁻¹))
    (g := fun r : P × P => (w - k * r.1.2)⁻¹ * ((w - k * r.1.2)⁻¹ - (w - k * r.2.2)⁻¹))
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun r => by
      rw [norm_mul]
      exact mul_le_mul (inv_bd h0 _) ((norm_sub_le _ _).trans (add_le_add (inv_bd h0 _) (inv_bd h0 _)))
        (norm_nonneg _) (inv_nonneg.2 h0.le))
  have d := (b.const_mul (4 * π : ℂ)).comp_add_right
    ((((0:ℝ), (0:ℝ)), k / 2), (((0:ℝ), (0:ℝ)), k / 2))
  refine d.congr (ae_of_all _ fun r => ?_)
  have e : ∀ q : P, q + ((0, 0), k / 2) + ((0, 0), -(k / 2)) = q := by
    intro q; ext <;> simp
  have h := Ig_shift g k m w (r.1 + ((0, 0), k / 2)) (r.2 + ((0, 0), k / 2))
  rw [e, e] at h
  have gen : ∀ (a b c d : ℝ) (x y : ℂ), 4 * (π : ℂ) * (((a * b * d * c : ℝ) : ℂ) * (x⁻¹ * (x⁻¹ - y⁻¹)))
      = 4 * π * (((a * (b * (c * d)) : ℝ) : ℂ) / x * (1 / x - 1 / y)) := by
    intro a b c d x y; push_cast; simp only [div_eq_mul_inv]; ring
  exact (gen _ _ _ _ _ _).trans h.symm

/-- The weight whose image under `|q - q'|²` is the density. -/
def Hh (k : ℝ) (r : P × P) : ℝ := (H1 (k / 2) r - H2 (k / 2) r) / (8 * π ^ 2 * k ^ 2)

lemma Hh_int {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) : Integrable (Hh k) :=
  ((R15.X15E.Kern.H1_int (h := k / 2) (by linarith) (by linarith)).sub
    (R15.X15E.Kern.H2_int (h := k / 2) (by linarith) (by linarith))).div_const _

/-- The limit in a sector, as an integral over pairs. -/
lemma lim_pairs {g : ℝ → ℝ} (gm : Measurable g) {B : ℝ} (gB : ∀ s, 0 ≤ s → |g s| ≤ B) {k m κ : ℝ}
    (k0 : 0 < k) (k1 : k ≤ 1 / 2) (κ0 : 0 < κ) :
    Tendsto (fun w => (π : ℂ) ^ 3 * Pi1 g k m w) (𝓝[{w : ℂ | 0 < w.im ∧ κ * ‖w‖ ≤ w.im}] 0)
      (𝓝 ((∫ r : P × P, Hh k r * co g m (R12.E12B.Geo.nsq (r.1 - r.2)) : ℝ) : ℂ)) := by
  have cm := co_meas gm m
  have cB := co_bd gB m
  set l := 𝓝[{w : ℂ | 0 < w.im ∧ κ * ‖w‖ ≤ w.im}] (0:ℂ)
  have hl : l ≤ 𝓝 0 := nhdsWithin_le_nhds
  have ev : ∀ᶠ w in l, 0 < w.im ∧ κ * ‖w‖ ≤ w.im := eventually_mem_nhdsWithin
  set A := (1 + 1 / κ) / k
  have A0 : 0 ≤ A := by positivity
  have i1 := c_int cm cB (R15.X15E.Kern.H1_int (h := k / 2) (by linarith) (by linarith))
  have i2 := c_int cm cB (R15.X15E.Kern.H2_int (h := k / 2) (by linarith) (by linarith))
  have L : Tendsto (fun w => ∫ r : P × P, jt (co g m) k w r) l
      (𝓝 (∫ r : P × P, ((H1 (k / 2) r * co g m (R12.E12B.Geo.nsq (r.1 - r.2)) : ℝ) : ℂ)
          * (-(1 / k : ℝ) : ℂ) ^ 2
        - ((H2 (k / 2) r * co g m (R12.E12B.Geo.nsq (r.1 - r.2)) : ℝ) : ℂ)
          * ((-(1 / k : ℝ) : ℂ) * (-(1 / k : ℝ) : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r => ‖H1 (k / 2) r * co g m (R12.E12B.Geo.nsq (r.1 - r.2))‖ * A ^ 2
        + ‖H2 (k / 2) r * co g m (R12.E12B.Geo.nsq (r.1 - r.2))‖ * (A * A)) ?_ ?_
      ((i1.norm.mul_const _).add (i2.norm.mul_const _)) (ae_of_all _ fun r => ?_)
    · filter_upwards [ev] with w hw
      exact (jt_int cm cB k0 k1 κ0 hw.1 hw.2).aestronglyMeasurable
    · filter_upwards [ev] with w hw
      have b : ∀ z, ‖aa k w z‖ ≤ A := fun z => R11.E11.Geo.aa_bd k0 κ0 hw.1 hw.2 z
      refine ae_of_all _ fun r => (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b _) 2) (norm_nonneg _)
      · rw [norm_mul, Complex.norm_real, norm_mul (aa k w r.1.2)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (b _) (b _) (norm_nonneg _) A0) (norm_nonneg _)
    · unfold jt
      by_cases z : r.1.2 = 0
      · have a1 : H1 (k / 2) r = 0 := by unfold H1; rw [z, div_zero]; ring
        have a2 : H2 (k / 2) r = 0 := by unfold H2 Jf; rw [z, div_zero]; ring
        simp only [a1, a2, zero_mul, Complex.ofReal_zero, sub_zero]; exact tendsto_const_nhds
      have t1 := R11.E11.Geo.aa_lim k0 z hl
      refine ((t1.pow 2).const_mul _).sub ?_
      by_cases z' : r.2.2 = 0
      · have a2 : H2 (k / 2) r = 0 := by unfold H2 Jf; rw [z', div_zero]; ring
        simp only [a2, zero_mul, Complex.ofReal_zero]; exact tendsto_const_nhds
      exact (t1.mul (R11.E11.Geo.aa_lim k0 z' hl)).const_mul _
  have Lm := L.const_mul ((π : ℂ) ^ 3 * (2 * (1 / ((2 * π) ^ 3 * (2 * π) ^ 3) * (4 * π))))
  have val : (π : ℂ) ^ 3 * (2 * (1 / ((2 * π) ^ 3 * (2 * π) ^ 3) * (4 * π)))
      * (∫ r : P × P, ((H1 (k / 2) r * co g m (R12.E12B.Geo.nsq (r.1 - r.2)) : ℝ) : ℂ)
          * (-(1 / k : ℝ) : ℂ) ^ 2
        - ((H2 (k / 2) r * co g m (R12.E12B.Geo.nsq (r.1 - r.2)) : ℝ) : ℂ)
          * ((-(1 / k : ℝ) : ℂ) * (-(1 / k : ℝ) : ℂ)))
      = ((∫ r : P × P, Hh k r * co g m (R12.E12B.Geo.nsq (r.1 - r.2)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    have p0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_pos.ne'
    have kc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 k0.ne'
    simp only [Hh]
    push_cast
    field_simp
    ring
  rw [val] at Lm
  refine Lm.congr' ?_
  filter_upwards [ev] with w hw
  rw [Pi1_eq gm gB k0 k1 κ0 hw.1 hw.2]
  ring

end R15.X15E.Pairs
end

#print axioms R15.X15E.Pairs.lim_pairs
#print axioms R15.X15E.Pairs.integrand_integrable