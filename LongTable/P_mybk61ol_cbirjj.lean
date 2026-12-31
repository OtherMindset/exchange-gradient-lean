import LongTable.P_mybhplkb_peryr4
import LongTable.P_mya3wmr9_4r71cr
import LongTable.P_my9bltuc_8gv3d1

/-!
Exchange gradient: the static first-order exchange response for the BARE Coulomb interaction (`m = 0`).
For `0 < k ≤ 1/2` the limit of `π³ Pi1 k 0 w` as `w → 0` anywhere in the upper half plane is
`∫ T(k,y)/y dy` over `[0,(2+k)²]`, is the limit of the screened integrals as `m → 0+`, and is `I k`.

Every definition used in the statements is written out in this file; the imports serve the proofs.
`Pi1` is the file's transcription of the integral of the first displayed equation of Sec. II (Eq. (4) in the
numbering used at the table) of arXiv:1506.08342v2, static3.tex, lines 160-171 (read r-mybjwidw-tdtrcq), with
mass = ħ = e² = k_F = 1, the wave vector along the third axis, `ω + i0⁺` replaced by a complex `w` with
`Im w > 0`, and the interaction `4π/(|p|²+m²)`; the source has `m = 0`. `I` is the file's transcription of
the closed form Eq. (3), lines 109-120 (read r-mybjwr5r-w2yh12), times `π³` as in lines 191-194.
Not machine-checked: that the integral is the sum of the first-order exchange diagrams.
Not covered: `k > 1/2` for the value (`static_unscreen` holds for all `0 < k < 2`).
Imported: the boundary extension with constants independent of `m` (#myb66fpb-mg0n0l), the screened
value (#mybhplkb-peryr4), `∫ T/y = I` (#mya3wmr9-4r71cr), the expansion of `I` (#my9bltuc-8gv3d1).
-/

noncomputable section
open MeasureTheory Set Filter Topology Real

namespace R14.E14D.Bare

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
/-- The interaction; `m = 0` is the bare Coulomb interaction. -/
def v (m : ℝ) (p : P) : ℝ := 4 * π / (nsq p + m ^ 2)
/-- The unsplit integrand. -/
def Ig (k m : ℝ) (w : ℂ) (p p' : P) : ℂ :=
  ((v m (p - p') * ((n p - n (up k p)) * (n p' - n (up k p'))) : ℝ) : ℂ)
    / (w + en p - en (up k p))
    * (1 / (w + en p - en (up k p)) - 1 / (w + en p' - en (up k p')))
/-- The first-order exchange response at complex frequency `w`. -/
def Pi1 (k m : ℝ) (w : ℂ) : ℂ :=
  2 * ∫ p : P, ∫ p' : P, 1 / ((2 * π) ^ 3 * (2 * π) ^ 3) * Ig k m w p p'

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

/-- `ln (b/a)`, `a = 1 - k/2`, `b = 1 + k/2`. -/
def l (k : ℝ) : ℝ := log ((1 + k / 2) / (1 - k / 2))
/-- The closed form: this file's transcription of Eq. (3) of arXiv:1506.08342v2. -/
def I (k : ℝ) : ℝ :=
  1 / (2 * k ^ 2) *
    ((1 + k / 2) * l k ^ 2 * ((1 - k / 2) * l k / 3 + (1 + k / 2))
      + ∫ x in (1 - k / 2) ^ 2..(1 + k / 2) ^ 2,
          log (x / (1 - k / 2) ^ 2) / (x - (1 - k / 2) ^ 2)
            * ((1 - k / 2) * (1 + k / 2) / 2 * log (x / (1 + k / 2) ^ 2) - k))

theorem Pi1_eq : Pi1 = R12.E12B.Final.Pi1 := rfl
theorem T_eq : T = R5.E5L.Sum.T := rfl
theorem I_eq : I = R3.E3L.SmallK.I := rfl

/-! ### The response at fixed frequency is continuous at `m = 0` -/
section
open R12.E12B.Geo

lemma K_le {m : ℝ} {q : R12.E12B.Geo.P} (h : q ≠ 0) :
    ‖K m q‖ ≤ K 0 q := by
  have h1 : 0 < R12.E12B.Geo.nsq q := (pow_pos (norm_pos_iff.2 h) 2).trans_le (sq_le_nsq q)
  rw [Real.norm_eq_abs, abs_of_nonneg (K_nonneg m q)]
  unfold K
  exact one_div_le_one_div_of_le (by linarith) (by nlinarith [sq_nonneg m])

lemma K_lim {q : R12.E12B.Geo.P} (h : q ≠ 0) :
    Tendsto (fun m => K m q) (𝓝 0) (𝓝 (K 0 q)) := by
  have h1 : 0 < R12.E12B.Geo.nsq q := (pow_pos (norm_pos_iff.2 h) 2).trans_le (sq_le_nsq q)
  have c : ContinuousAt (fun m => K m q) 0 := by
    unfold K
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using h1.ne')
  exact c

lemma F_lim {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (q : R12.E12B.Geo.P) :
    Tendsto (fun m => F h m q) (𝓝 0) (𝓝 (F h 0 q)) := by
  have ne : ∀ᵐ q' : R12.E12B.Geo.P, q - q' ≠ 0 := by
    have : ∀ᵐ q' : R12.E12B.Geo.P, q' ≠ q := by rw [ae_iff]; simp
    filter_upwards [this] with q' hq'
    exact sub_ne_zero.2 hq'.symm
  refine tendsto_integral_filter_of_dominated_convergence (fun q' => ‖f h q' * K 0 (q - q')‖)
    (Eventually.of_forall fun m => (fK_meas h m q).aestronglyMeasurable)
    (Eventually.of_forall fun m => ?_) (F_int h0 h1 q).norm ?_
  · filter_upwards [ne] with q' hq'
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left ((K_le hq').trans (le_abs_self _)) (norm_nonneg _)
  · filter_upwards [ne] with q' hq'
    exact (K_lim hq').const_mul _

lemma F_unif {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : ∃ C, 0 ≤ C ∧ ∀ m q, |F h m q| ≤ C := by
  obtain ⟨C, C0, hC⟩ := box_K
  refine ⟨C, C0, fun m q => ?_⟩
  have := (enorm_integral_le_lintegral_enorm fun q' => f h q' * K m (q - q')).trans
    (gK_lint (m := m) (f_enorm h) (fun _ => f_offB h0 h1) hC q)
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff C0, Real.norm_eq_abs] at this

lemma At_lim {h k : ℝ} (h0 : 0 < h) (h1 : h < 1) {w : ℂ} (hw : 0 < w.im) :
    Tendsto (fun m => At h m k w) (𝓝 0) (𝓝 (At h 0 k w)) := by
  obtain ⟨C, C0, hC⟩ := F_unif h0 h1
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q => ‖f h q‖ * (C * (w.im⁻¹ * w.im⁻¹)))
    (Eventually.of_forall fun m => (At_int h0 h1 hw).aestronglyMeasurable)
    (Eventually.of_forall fun m => ae_of_all _ fun q => ?_)
    ((f_int h0 h1).norm.mul_const _) (ae_of_all _ fun q => ?_)
  · rw [norm_mul, Complex.norm_real, norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_mul (hC m q) (mul_le_mul (W_bd hw _) (W_bd hw _) (norm_nonneg _)
      (inv_nonneg.2 hw.le)) (by positivity) C0
  · exact (((Complex.continuous_ofReal.tendsto _).comp ((F_lim h0 h1 q).const_mul (f h q)))).mul_const _

lemma Bt_lim {h k : ℝ} (h0 : 0 < h) (h1 : h < 1) {w : ℂ} (hw : 0 < w.im) :
    Tendsto (fun m => Bt h m k w) (𝓝 0) (𝓝 (Bt h 0 k w)) := by
  have ne : ∀ᵐ r : R12.E12B.Geo.P × R12.E12B.Geo.P, r.1 - r.2 ≠ 0 := by
    have ms : MeasurableSet {r : R12.E12B.Geo.P × R12.E12B.Geo.P | r.1 - r.2 ≠ 0} :=
      (measurable_fst.sub measurable_snd) (measurableSet_singleton 0).compl
    refine (Measure.ae_prod_iff_ae_ae ms).2 (ae_of_all _ fun q => ?_)
    have : ∀ᵐ q' : R12.E12B.Geo.P, q' ≠ q := by rw [ae_iff]; simp
    filter_upwards [this] with q' hq'
    exact sub_ne_zero.2 hq'.symm
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r => ‖(ph h 0 r : ℂ) * (W k w r.1.2 * W k w r.2.2)‖)
    (Eventually.of_forall fun m => (Bt_int h0 h1 hw).aestronglyMeasurable)
    (Eventually.of_forall fun m => ?_) (Bt_int h0 h1 hw).norm ?_
  · filter_upwards [ne] with r hr
    rw [norm_mul, norm_mul (ph h 0 r : ℂ), Complex.norm_real, Complex.norm_real]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold ph
    rw [norm_mul, norm_mul _ (K 0 _)]
    exact mul_le_mul_of_nonneg_left ((K_le hr).trans (le_abs_self _)) (norm_nonneg _)
  · filter_upwards [ne] with r hr
    exact ((Complex.continuous_ofReal.tendsto _).comp ((K_lim hr).const_mul _)).mul_const _
end

/-- At each complex frequency in the upper half plane the screened response tends to the bare one. -/
theorem Pi1_unscreen {k : ℝ} (k0 : 0 < k) (k2 : k < 2) {w : ℂ} (hw : 0 < w.im) :
    Tendsto (fun m => Pi1 k m w) (𝓝 0) (𝓝 (Pi1 k 0 w)) := by
  simp only [Pi1_eq, R12.E12B.Final.Pi1_eq k0 k2 hw]
  exact ((At_lim (by linarith) (by linarith) hw).sub
    (Bt_lim (by linarith) (by linarith) hw)).const_mul _

abbrev UHP : Set ℂ := {w : ℂ | 0 < w.im}

lemma uhp_ne : (𝓝[UHP] (0:ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_im]
  simp

/-- **The two limits commute.** For every `0 < k < 2` there are static values `S m`, `m ≥ 0`: `S m` is the
limit of `Pi1 k m w` as `w → 0` in the upper half plane, and `S m → S 0` as the screening is removed. -/
theorem static_unscreen {k : ℝ} (k0 : 0 < k) (k2 : k < 2) :
    ∃ S : ℝ → ℂ, (∀ m : ℝ, 0 ≤ m → Tendsto (Pi1 k m) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 (S m))) ∧
      Tendsto S (𝓝[>] 0) (𝓝 (S 0)) := by
  obtain ⟨r, C, r0, C0, H⟩ := R12.E12B.Final.boundary_extension k0 k2
  choose! V V1 V2 using H
  have z0 : ‖(0 : ℂ)‖ < r := by simpa using r0
  have b : ∀ m, 0 ≤ m → ∀ w ∈ UHP, ‖w‖ < r → ‖Pi1 k m w - V m 0‖ ≤ C * √‖w‖ := by
    intro m m0 w hw h
    have h' := V2 m m0 w 0 (le_of_lt hw) h le_rfl z0
    rwa [V1 m m0 w hw h, sub_zero] at h'
  have tw : Tendsto (fun w : ℂ => ‖w‖) (𝓝[UHP] 0) (𝓝 0) :=
    tendsto_norm_zero.mono_left nhdsWithin_le_nhds
  refine ⟨fun m => V m 0, fun m m0 => ?_, ?_⟩
  · refine R12.E12B.Core.lim (C := C) tw ?_
    filter_upwards [self_mem_nhdsWithin, tw.eventually (gt_mem_nhds r0)] with w h1 h2
    exact b m m0 w h1 h2
  · rw [Metric.tendsto_nhds]
    intro ε ε0
    have sm : Tendsto (fun w : ℂ => C * √‖w‖) (𝓝[UHP] 0) (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp tw).const_mul C
      simpa using this
    have := uhp_ne
    obtain ⟨w, ⟨h1, h2⟩, h3⟩ := (((eventually_mem_nhdsWithin (a := (0:ℂ)) (s := UHP)).and (tw.eventually (gt_mem_nhds r0))).and
      (sm.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))).exists
    have pt := (Metric.tendsto_nhds.1 (Pi1_unscreen k0 k2 h1) (ε / 3) (by positivity))
    filter_upwards [nhdsWithin_le_nhds pt, self_mem_nhdsWithin] with m hm m0
    have a1 := b m (le_of_lt m0) w h1 h2
    have a2 := b 0 le_rfl w h1 h2
    rw [dist_eq_norm] at hm ⊢
    have e : V m 0 - V 0 0 = -(Pi1 k m w - V m 0) + (Pi1 k m w - Pi1 k 0 w) + (Pi1 k 0 w - V 0 0) := by
      ring
    rw [e]
    calc _ ≤ ‖Pi1 k m w - V m 0‖ + ‖Pi1 k m w - Pi1 k 0 w‖ + ‖Pi1 k 0 w - V 0 0‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
          rw [norm_neg]
      _ < ε := by linarith

/-! ### The integral of the density at `m → 0` -/

lemma T_Q {k : ℝ} (k0 : 0 < k) (m : ℝ) :
    ∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2)
      = ∫ Q in (0:ℝ)..(2 + k), (TA k Q + TB k Q) / (Q ^ 2 + m ^ 2) * (2 * Q) := by
  have B : (0 : ℝ) ≤ 2 + k := by linarith
  have cv := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 2 + k)
    (f := fun Q => Q ^ 2) (f' := fun Q => 2 * Q) (g := fun y => T k y / (y + m ^ 2)) (by fun_prop)
    (fun Q _ => by simpa using hasDerivAt_pow 2 Q)
    (fun Q hQ => by
      rw [min_eq_left B] at hQ
      linarith [hQ.1])
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at cv
  rw [← cv]
  refine intervalIntegral.integral_congr fun Q hQ => ?_
  rw [uIcc_of_le B] at hQ
  simp only [Function.comp, T, sqrt_sq hQ.1]

lemma T_unscreen {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    Tendsto (fun m : ℝ => ∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2)) (𝓝 0)
      (𝓝 (∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / y)) := by
  have B : (0 : ℝ) ≤ 2 + k := by linarith
  have e0 : (∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / y)
      = ∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / (y + (0:ℝ) ^ 2) := by simp
  have it : IntervalIntegrable (fun Q => 2 * TA k Q / Q + 2 * TB k Q / Q) volume 0 (2 + k) :=
    (R5.E5L.Eq6.TA_first k0 k1).1.add (R6.E6LA.Third.TB_first k0 k1).1
  rw [e0]
  simp only [T_Q k0]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun Q => ‖2 * TA k Q / Q + 2 * TB k Q / Q‖) (Eventually.of_forall fun m => ?_)
    (Eventually.of_forall fun m => ae_of_all _ fun Q hQ => ?_) it.norm (ae_of_all _ fun Q hQ => ?_)
  · have e : (fun Q => (TA k Q + TB k Q) / (Q ^ 2 + m ^ 2) * (2 * Q))
        = fun Q => (2 * TA k Q / Q + 2 * TB k Q / Q) * (Q ^ 2 / (Q ^ 2 + m ^ 2)) := by
      funext Q
      rcases eq_or_ne Q 0 with h | h
      · simp [h]
      have : Q ^ 2 + m ^ 2 ≠ 0 := by positivity
      field_simp
    rw [e]
    rw [uIoc_of_le B]
    exact it.1.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
  · rw [uIoc_of_le B] at hQ
    have q0 := hQ.1
    have e : 2 * TA k Q / Q + 2 * TB k Q / Q = (TA k Q + TB k Q) * (2 / Q) := by ring
    rw [e, div_mul_eq_mul_div, mul_div_assoc, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      div_le_div_iff₀ (by positivity) q0]
    nlinarith [sq_nonneg m]
  · rw [uIoc_of_le B] at hQ
    have q0 := hQ.1
    have c : ContinuousAt (fun m : ℝ => (TA k Q + TB k Q) / (Q ^ 2 + m ^ 2) * (2 * Q)) 0 :=
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).mul (by fun_prop)
    exact c

/-- The integral of the density against `1/y` is the closed form. -/
theorem density_closed {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    ∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / y = I k := R6.E6LA.Third.first k0 k1

/-- **The bare static value.** -/
theorem bare_value {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    Tendsto (fun w => (π : ℂ) ^ 3 * Pi1 k 0 w) (𝓝[{w : ℂ | 0 < w.im}] 0)
        (𝓝 ((∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / y : ℝ) : ℂ)) ∧
      Tendsto (fun m : ℝ => ∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2)) (𝓝[>] 0)
        (𝓝 (∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / y)) := by
  have t := (T_unscreen k0 k1).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨?_, t⟩
  obtain ⟨S, h1, h2⟩ := static_unscreen k0 (by linarith)
  have := uhp_ne
  have e : (π : ℂ) ^ 3 * S 0 = ((∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / y : ℝ) : ℂ) := by
    refine tendsto_nhds_unique (h2.const_mul _) (((Complex.continuous_ofReal.tendsto _).comp t).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with m m0
    exact tendsto_nhds_unique (R13.E13A.LinkPi1.full_limit k0 k1 m0)
      ((h1 m (le_of_lt m0)).const_mul ((π : ℂ) ^ 3))
  rw [← e]
  exact (h1 0 le_rfl).const_mul _

/-- **The bare static value is the closed form.** -/
theorem bare_closed {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    Tendsto (fun w => (π : ℂ) ^ 3 * Pi1 k 0 w) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 (I k : ℂ)) := by
  rw [← density_closed k0 k1]
  exact (bare_value k0 k1).1

/-- **Reader's form at real frequency.** The boundary value `F x = Pi1 k 0 (x + i0⁺)` of the bare response
exists for small real `x`, is continuous at `0`, and `π³ F 0` is the closed form. -/
theorem bare_real_frequency {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    ∃ (F : ℝ → ℂ) (r : ℝ), 0 < r ∧
      (∀ x : ℝ, |x| < r →
        Tendsto (fun η : ℝ => Pi1 k 0 (x + η * Complex.I)) (𝓝[>] 0) (𝓝 (F x))) ∧
      Tendsto F (𝓝 0) (𝓝 (F 0)) ∧ (π : ℂ) ^ 3 * F 0 = (I k : ℂ) := by
  obtain ⟨F, r, _, r0, h1, h2, h3, _⟩ :=
    R12.E12B.Final.real_frequency_limit (k := k) (m := 0) k0 (by linarith) le_rfl
  have := uhp_ne
  exact ⟨F, r, r0, h1, h3, tendsto_nhds_unique (h2.const_mul ((π : ℂ) ^ 3)) (bare_closed k0 k1)⟩

/-- The static value of the bare response, times `π³`. -/
def resp0 (k : ℝ) : ℝ :=
  (limUnder (𝓝[{w : ℂ | 0 < w.im}] 0) fun w => (π : ℂ) ^ 3 * Pi1 k 0 w).re

theorem resp0_eq {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) : resp0 k = I k := by
  have := uhp_ne
  unfold resp0
  rw [(bare_closed k0 k1).limUnder_eq, Complex.ofReal_re]

/-- **The gradient coefficient of the bare response is `1/36`.** -/
theorem bare_coefficient : Tendsto resp0 (𝓝[>] 0) (𝓝 (-1)) ∧
    Tendsto (fun k => (resp0 k + 1) / k ^ 2) (𝓝[>] 0) (𝓝 (1 / 36)) := by
  have ev : ∀ᶠ k in 𝓝[>] (0:ℝ), I k = resp0 k := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1 / 2)] with k hk
    exact (resp0_eq hk.1 hk.2.le).symm
  refine ⟨R3.E3L.SmallK.limit.congr' ev, R3.E3L.SmallK.coeff.congr' ?_⟩
  filter_upwards [ev] with k hk
  rw [← hk]; rfl

/-! ### Witnesses -/

theorem bare_closed_nonvacuous : ∃ k : ℝ, 0 < k ∧ k ≤ 1 / 2 := ⟨1 / 2, by norm_num, le_rfl⟩

theorem static_unscreen_nonvacuous : ∃ k : ℝ, 0 < k ∧ k < 2 := ⟨1, by norm_num, by norm_num⟩

theorem Pi1_unscreen_nonvacuous : ∃ (k : ℝ) (w : ℂ), 0 < k ∧ k < 2 ∧ 0 < w.im :=
  ⟨1, Complex.I, by norm_num, by norm_num, by simp⟩

/-- Known value: at `k = 1/2` the bare static value lies within `1/240` of `-143/144`. -/
theorem bare_closed_instance : ∃ L : ℝ,
    Tendsto (fun w => (π : ℂ) ^ 3 * Pi1 (1 / 2) 0 w) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 (L : ℂ)) ∧
      |L + 143 / 144| ≤ 1 / 240 := by
  refine ⟨I (1 / 2), bare_closed (by norm_num) le_rfl, ?_⟩
  have h := R4.E4L.Final.eq3_rate (k := 1 / 2) (by norm_num) le_rfl
  rw [← I_eq] at h
  norm_num at h ⊢
  convert h using 2
  ring

/-- The same number is the integral of the density. -/
theorem bare_value_instance : ∃ L : ℝ,
    L = ∫ y in (0:ℝ)..(2 + 1 / 2) ^ 2, T (1 / 2) y / y ∧ |L + 143 / 144| ≤ 1 / 240 ∧
    Tendsto (fun w => (π : ℂ) ^ 3 * Pi1 (1 / 2) 0 w) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 (L : ℂ)) := by
  obtain ⟨L, h1, h2⟩ := bare_closed_instance
  have := uhp_ne
  have h := (bare_value (k := 1 / 2) (by norm_num) le_rfl).1
  have e := tendsto_nhds_unique h1 h
  exact ⟨L, Complex.ofReal_injective e, h2, h1⟩

/-- The real-frequency form at `k = 1/2`. -/
theorem bare_real_frequency_instance : ∃ (F : ℝ → ℂ) (L : ℝ),
    Tendsto F (𝓝 0) (𝓝 (F 0)) ∧ (π : ℂ) ^ 3 * F 0 = (L : ℂ) ∧ |L + 143 / 144| ≤ 1 / 240 := by
  obtain ⟨F, _, _, _, h3, h4⟩ := bare_real_frequency (k := 1 / 2) (by norm_num) le_rfl
  obtain ⟨L, h1, h2⟩ := bare_closed_instance
  have := uhp_ne
  have e := tendsto_nhds_unique h1 (bare_closed (k := 1 / 2) (by norm_num) le_rfl)
  exact ⟨F, L, h3, h4.trans e.symm, h2⟩

/-- At `k = k_F` the static values of the screened responses tend to the bare one. -/
theorem static_unscreen_instance : ∃ S : ℝ → ℂ,
    (∀ m : ℝ, 0 ≤ m → Tendsto (Pi1 1 m) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 (S m))) ∧
      Tendsto S (𝓝[>] 0) (𝓝 (S 0)) := static_unscreen one_pos one_lt_two

end R14.E14D.Bare
end

#check @R14.E14D.Bare.bare_closed
#check @R14.E14D.Bare.bare_value
#check @R14.E14D.Bare.static_unscreen
#check @R14.E14D.Bare.bare_real_frequency
#check @R14.E14D.Bare.bare_coefficient
#check @R14.E14D.Bare.bare_closed_instance
#print axioms R14.E14D.Bare.bare_closed
#print axioms R14.E14D.Bare.bare_value
#print axioms R14.E14D.Bare.static_unscreen
#print axioms R14.E14D.Bare.bare_real_frequency
#print axioms R14.E14D.Bare.bare_coefficient
#print axioms R14.E14D.Bare.bare_closed_instance