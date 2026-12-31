import LongTable.P_mybo3h4x_5uds9m
import LongTable.P_mybo8hkc_ktxwy7
import LongTable.P_mybkmwm0_txx7vy

/-!
Exchange gradient, general interaction, file 4 of 4: the static limit of the integral of Eq. (4) of
arXiv:1506.08342v2 for the interaction `4π g(q²/m²)/q²`.

`Pi1 g k m w` is `R11.E11.Final.Pi1` of myb43i2l-d2o0wy (the file's transcription of the integral of
Eq. (4), with `ω + i0⁺` replaced by a complex frequency `w`, `Im w > 0`) with one change: the interaction
`4π/(|p|²+m²)` is replaced by `4π g(|p|²/m²)/|p|²`. At `p = 0`, a null set, Lean's `x/0 = 0` applies.
The class of `g`: Borel measurable and bounded on `[0,∞)`; nothing else is asked.
`T` and `resp` are those of mybkmwm0-txx7vy, where `resp` was the definition of the response by linearity.

The definitions that the theorems use are written out in this file; the imports serve the proofs. Imported
names occur only in the statements that compare: `same_...`, `yukawa_is_known` and two of the instances. Not covered: `k > 1/2`, frequencies
that approach `0` tangentially to the real axis. Not machine-checked here: that the integral of Eq. (4) with
this interaction is the sum of the first-order exchange diagrams.
-/

open MeasureTheory Set Filter Topology Real

noncomputable section
set_option maxHeartbeats 1000000
namespace R15.X15E.Static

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

/-! ### The density and the response, written out -/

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
/-- The response of mybkmwm0-txx7vy. -/
def resp (g : ℝ → ℝ) (k m : ℝ) : ℝ := ∫ y in (0 : ℝ)..(2 + k) ^ 2, T k y * g (y / m ^ 2) / y
/-- Yukawa: `4π g(q²/m²)/q² = 4π/(q²+m²)`. -/
def yuk (s : ℝ) : ℝ := s / (1 + s)

theorem same_Pi1 : Pi1 = R15.X15E.Pairs.Pi1 := rfl
theorem same_resp : resp = R14.E14C.Reg.resp := rfl
theorem same_yuk : yuk = R14.E14C.Reg.yuk := rfl

/-- The unsplit integrand is absolutely integrable when `Im w > 0`. -/
theorem integrand_integrable {g : ℝ → ℝ} (gm : Measurable g) (gB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B)
    {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) {w : ℂ} (h0 : 0 < w.im) :
    Integrable (fun r : P × P => Ig g k m w r.1 r.2) :=
  R15.X15E.Pairs.integrand_integrable gm gB k0 k1 h0

open R15.X15E.Pairs (co co_meas co_bd Hh Hh_int lim_pairs)
open R15.X15E.Kern (H1 H2)

/-! ### The Yukawa case and the density -/

lemma yuk_meas : Measurable yuk := measurable_id.div (measurable_const.add measurable_id)
lemma yuk_bd : ∀ s, 0 ≤ s → |yuk s| ≤ 1 := fun s hs => by
  unfold yuk
  rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]; linarith

lemma yuk_div {m : ℝ} (m0 : 0 < m) {y : ℝ} (y0 : 0 ≤ y) : yuk (y / m ^ 2) = y / (y + m ^ 2) := by
  have : 0 < m ^ 2 := by positivity
  have : 0 < y + m ^ 2 := by positivity
  have : m ^ 2 + y ≠ 0 := by positivity
  unfold yuk; field_simp; ring

/-- **The known case.** With the Yukawa regulator the integral is that of myb43i2l-d2o0wy. -/
theorem yukawa_is_known {m : ℝ} (m0 : 0 < m) (k : ℝ) (w : ℂ) : Pi1 yuk k m w = R11.E11.Final.Pi1 k m w := by
  unfold Pi1 R11.E11.Final.Pi1
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  refine integral_congr_ae ?_
  have ne : ∀ᵐ p' : P, p' ≠ p := by rw [ae_iff]; simp
  filter_upwards [ne] with p' hp
  have pos : 0 < nsq (p - p') := by
    have a := R12.E12B.Geo.sq_le_nsq (p - p')
    have b : 0 < ‖p - p'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hp))
    exact lt_of_lt_of_le (by positivity) a
  have e : v yuk m (p - p') = R11.E11.Final.v m (p - p') := by
    show _ = 4 * π / (nsq (p - p') + m ^ 2)
    unfold v
    rw [yuk_div m0 pos.le]
    have : nsq (p - p') + m ^ 2 ≠ 0 := by positivity
    field_simp
  unfold Ig R11.E11.Final.Ig
  rw [e]
  rfl

lemma sector_neBot {κ : ℝ} (κ1 : κ ≤ 1) : (𝓝[{w : ℂ | 0 < w.im ∧ κ * ‖w‖ ≤ w.im}] (0:ℂ)).NeBot := by
  have t : Tendsto (fun η : ℝ => (η : ℂ) * Complex.I) (𝓝[>] 0)
      (𝓝[{w : ℂ | 0 < w.im ∧ κ * ‖w‖ ≤ w.im}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have c : Continuous fun η : ℝ => (η : ℂ) * Complex.I := by fun_prop
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have h : 0 < η := hη
      refine ⟨by simpa using h, ?_⟩
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos h,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_zero,
        add_zero]
      nlinarith
  exact t.neBot

/-- The change of variable `y = Q²`. -/
lemma sq_var {k : ℝ} (k0 : 0 < k) {F : ℝ → ℝ} (c : ℝ → ℝ)
    (hF : ∀ Q, 0 < Q → F (Q ^ 2) = T k (Q ^ 2) * c (Q ^ 2) / Q ^ 2) :
    ∫ y in (0:ℝ)..(2 + k) ^ 2, F y
      = ∫ Q in Ioc 0 (2 + k), (2 * TA k Q / Q + 2 * TB k Q / Q) * c (Q ^ 2) := by
  have B : (0 : ℝ) ≤ 2 + k := by linarith
  have cv := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 2 + k)
    (f := fun Q => Q ^ 2) (f' := fun Q => 2 * Q) (g := F) (by fun_prop)
    (fun Q _ => by simpa using hasDerivAt_pow 2 Q)
    (fun Q hQ => by rw [min_eq_left B] at hQ; linarith [hQ.1])
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at cv
  rw [← cv, intervalIntegral.integral_of_le B]
  refine setIntegral_congr_fun measurableSet_Ioc fun Q hQ => ?_
  have q0 := hQ.1
  simp only [Function.comp, hF Q q0, T, sqrt_sq q0.le]
  field_simp

/-- **The weight on pairs has the density `T(k,y)/y`.** -/
lemma density {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) {c : ℝ → ℝ} (cm : Measurable c) {B : ℝ}
    (cB : ∀ y, 0 ≤ y → |c y| ≤ B) :
    ∫ r : P × P, Hh k r * c (R12.E12B.Geo.nsq (r.1 - r.2))
      = ∫ y in (0:ℝ)..(2 + k) ^ 2, T k y * c y / y := by
  have it : IntervalIntegrable (fun Q => 2 * TA k Q / Q + 2 * TB k Q / Q) volume 0 (2 + k) :=
    (R5.E5L.Eq6.TA_first k0 k1).1.add (R6.E6LA.Third.TB_first k0 k1).1
  rw [sq_var k0 c (fun Q _ => rfl)]
  refine R15.X15E.Uniq.uniq₂ (H := Hh k) (Y := fun r : P × P => R12.E12B.Geo.nsq (r.1 - r.2))
    (ν := volume.restrict (Ioc 0 (2 + k))) (S := fun Q => 2 * TA k Q / Q + 2 * TB k Q / Q)
    (Z := fun Q => Q ^ 2) (R12.E12B.Geo.nsq_meas.comp (measurable_fst.sub measurable_snd))
    (fun r => R12.E12B.Geo.nsq_nonneg _) (Hh_int k0 k1) (fun r hr => ?_) (by fun_prop)
    (fun Q => sq_nonneg Q) it.1 (fun Q hQ => ?_) (fun t t0 => ?_) cm cB
  · have : R12.E12B.Geo.K 0 (r.1 - r.2) = 0 := by unfold R12.E12B.Geo.K; rw [hr]; simp
    unfold Hh H1 H2; rw [this]; ring
  · have : Q = 0 := by simpa using hQ
    simp [this]
  · have s0 : 0 < √t := sqrt_pos.2 t0
    have := sector_neBot (κ := 1) le_rfl
    have a := lim_pairs yuk_meas yuk_bd (m := √t) k0 k1 one_pos
    have b := R11.E11.Final.response_sector (m := √t) k0 k1 s0 one_pos
    have b' := b.congr fun w => by rw [← yukawa_is_known s0]
    have e := Complex.ofReal_injective (tendsto_nhds_unique a b')
    have co' : ∀ y, 0 ≤ y → co yuk (√t) y = y / (y + t) := fun y hy => by
      unfold co; rw [yuk_div s0 hy, sq_sqrt t0.le]
    have e1 : ∀ r : P × P, Hh k r * co yuk (√t) (R12.E12B.Geo.nsq (r.1 - r.2))
        = Hh k r * (R12.E12B.Geo.nsq (r.1 - r.2) / (R12.E12B.Geo.nsq (r.1 - r.2) + t)) := fun r => by
      rw [co' _ (R12.E12B.Geo.nsq_nonneg _)]
    simp_rw [e1] at e
    rw [e]
    refine sq_var k0 (fun y => y / (y + t)) fun Q hQ => ?_
    rw [sq_sqrt t0.le]
    show T k (Q ^ 2) / (Q ^ 2 + t) = _
    have : Q ^ 2 + t ≠ 0 := by positivity
    field_simp

/-! ### The theorems -/

/-- **The static limit for a general regulator.** For `g` measurable and bounded on `[0,∞)`,
`0 < k ≤ 1/2`, `m > 0`: `π³` times the integral of Eq. (4) with interaction `4π g(q²/m²)/q²` tends to
`resp g k m = ∫ T(k,y) g(y/m²)/y dy` as `w → 0` in any sector `Im w ≥ κ|w|`, `κ > 0`. -/
theorem static_limit {g : ℝ → ℝ} (gm : Measurable g) (gB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B)
    {k m κ : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (_m0 : 0 < m) (κ0 : 0 < κ) :
    Tendsto (fun w => (π : ℂ) ^ 3 * Pi1 g k m w) (𝓝[{w : ℂ | 0 < w.im ∧ κ * ‖w‖ ≤ w.im}] 0)
      (𝓝 ((∫ y in (0 : ℝ)..(2 + k) ^ 2, T k y * g (y / m ^ 2) / y : ℝ) : ℂ)) := by
  obtain ⟨B, gB⟩ := gB
  have := lim_pairs gm gB (m := m) k0 k1 κ0
  rwa [density k0 k1 (co_meas gm m) (co_bd gB m)] at this

/-- `π³` times the limit of the integral as the frequency `iη` goes to `0`, `η > 0`. -/
def static (g : ℝ → ℝ) (k m : ℝ) : ℝ :=
  (limUnder (𝓝[>] (0:ℝ)) fun η : ℝ => (π : ℂ) ^ 3 * Pi1 g k m (η * Complex.I)).re

theorem static_tendsto {g : ℝ → ℝ} (gm : Measurable g) (gB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B)
    {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    Tendsto (fun η : ℝ => (π : ℂ) ^ 3 * Pi1 g k m (η * Complex.I)) (𝓝[>] 0)
      (𝓝 ((resp g k m : ℝ) : ℂ)) := by
  refine (static_limit gm gB k0 k1 m0 one_pos).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have c : Continuous fun η : ℝ => (η : ℂ) * Complex.I := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have h : 0 < η := hη
    show 0 < ((η : ℂ) * Complex.I).im ∧ 1 * ‖(η : ℂ) * Complex.I‖ ≤ ((η : ℂ) * Complex.I).im
    simp [abs_of_pos h, h]

theorem static_eq {g : ℝ → ℝ} (gm : Measurable g) (gB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B)
    {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) : static g k m = resp g k m := by
  unfold static
  rw [(static_tendsto gm gB k0 k1 m0).limUnder_eq, Complex.ofReal_re]

/-- The class of regulators of mybkmwm0-txx7vy. -/
def Regulator (g : ℝ → ℝ) : Prop :=
  Measurable g ∧ (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ Tendsto g atTop (𝓝 1) ∧
    ∀ ε > (0 : ℝ), ∃ S > (0 : ℝ), ∀ s s' : ℝ, S ≤ s → s ≤ s' → |g s' - g s| ≤ ε * (s' / s - 1)

/-- The local term. -/
def loc (g : ℝ → ℝ) (m : ℝ) : ℝ := -(1 / 4) * ∫ y in (0 : ℝ)..4, g (y / m ^ 2)

/-- The coefficient of `k²` in the static limit of the integral, after the local term. -/
def Kst (g : ℝ → ℝ) (k m : ℝ) : ℝ := (static g k m - loc g m) / k ^ 2

/-- The limit along `k = c m`. -/
def Phi (g : ℝ → ℝ) (c : ℝ) : ℝ :=
  1 / 36 + 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - g (c ^ 2 * t ^ 2))

lemma Kst_eq {g : ℝ → ℝ} (hg : Regulator g) {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    Kst g k m = R14.E14C.Reg.K g k m := by
  unfold Kst; rw [static_eq hg.1 hg.2.1 k0 k1 m0]; rfl

/-- The local term is the limit of the static limit as `k → 0+` at fixed `m`. -/
theorem local_term {g : ℝ → ℝ} (gm : Measurable g) (gB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B)
    {m : ℝ} (m0 : 0 < m) : Tendsto (fun k => static g k m) (𝓝[>] 0) (𝓝 (loc g m)) := by
  refine (R14.E14C.Reg.local_term gm gB m0).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with k hk
  exact (static_eq gm gB hk.1 hk.2.le m0).symm

/-- The gradient coefficient of the integral along `k = c m`. -/
theorem ray_limit {g : ℝ → ℝ} (hg : Regulator g) {c : ℝ} (c0 : 0 < c) :
    Tendsto (fun m => Kst g (c * m) m) (𝓝[>] 0) (𝓝 (Phi g c)) := by
  refine (R14.E14C.Reg.ray_limit hg c0).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / (2 * c) by positivity)] with m hm
  have h := hm.2
  rw [lt_div_iff₀ (by positivity)] at h
  exact (Kst_eq hg (mul_pos c0 hm.1) (by linarith) hm.1).symm

/-- `x` is a limit point of `Kst g` at the origin from the quadrant `k > 0`, `m > 0`. -/
def LimitPoint (g : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k m : ℝ, 0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧ |Kst g k m - x| < ε

/-- The limit points are those of mybkmwm0-txx7vy, so its later files are about this integral too. -/
theorem same_limit_points {g : ℝ → ℝ} (hg : Regulator g) (x : ℝ) :
    LimitPoint g x ↔ R14.E14C.Reg.LimitPoint g x := by
  constructor <;> intro h ε ε0 δ δ0 <;>
    obtain ⟨k, m, k0, kd, m0, md, hx⟩ := h ε ε0 (min δ (1 / 2)) (lt_min δ0 (by norm_num)) <;>
    refine ⟨k, m, k0, kd.trans_le (min_le_left _ _), m0, md.trans_le (min_le_left _ _), ?_⟩ <;>
    have e := Kst_eq hg k0 (kd.trans_le (min_le_right _ _)).le m0
  · rwa [← e]
  · rwa [e]

/-- **The gradient coefficient of the integral itself.** For every regulator the values of `Kst g k m`
near the origin have exactly the closure of `Phi g ((0,∞))` as limit points. -/
theorem limit_points {g : ℝ → ℝ} (hg : Regulator g) (x : ℝ) :
    LimitPoint g x ↔ x ∈ closure (Phi g '' Ioi 0) :=
  (same_limit_points hg x).trans (R14.E14C.Reg.limit_points hg x)

/-! ### Witnesses -/

theorem static_limit_nonvacuous : ∃ (g : ℝ → ℝ) (k m κ : ℝ), Measurable g ∧
    (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m ∧ 0 < κ :=
  ⟨yuk, 1 / 2, 1, 1, yuk_meas, ⟨1, yuk_bd⟩, by norm_num, le_rfl, one_pos, one_pos⟩

theorem static_eq_nonvacuous : ∃ (g : ℝ → ℝ) (k m : ℝ), Measurable g ∧
    (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m :=
  ⟨yuk, 1 / 2, 1, yuk_meas, ⟨1, yuk_bd⟩, by norm_num, le_rfl, one_pos⟩

theorem integrand_integrable_nonvacuous : ∃ (g : ℝ → ℝ) (k : ℝ) (_ : ℝ) (w : ℂ), Measurable g ∧
    (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ 0 < k ∧ k ≤ 1 / 2 ∧ 0 < w.im :=
  ⟨yuk, 1 / 2, 1, Complex.I, yuk_meas, ⟨1, yuk_bd⟩, by norm_num, le_rfl, by simp⟩

theorem yukawa_is_known_nonvacuous : ∃ (m : ℝ) (_ : ℝ) (_ : ℂ), 0 < m := ⟨1, 1, 0, one_pos⟩

theorem limit_points_nonvacuous : ∃ (g : ℝ → ℝ) (_ : ℝ), Regulator g :=
  ⟨yuk, 0, R14.E14C.Reg.yuk_regulator⟩

def l (k : ℝ) : ℝ := log ((1 + k / 2) / (1 - k / 2))
/-- Closed form, Eq. (3) of the source as transcribed in my98pdxl-qlkfgo (units `I(0) = -1`). -/
def I (k : ℝ) : ℝ :=
  1 / (2 * k ^ 2) *
    ((1 + k / 2) * l k ^ 2 * ((1 - k / 2) * l k / 3 + (1 + k / 2))
      + ∫ x in (1 - k / 2) ^ 2..(1 + k / 2) ^ 2,
          log (x / (1 - k / 2) ^ 2) / (x - (1 - k / 2) ^ 2)
            * ((1 - k / 2) * (1 + k / 2) / 2 * log (x / (1 + k / 2) ^ 2) - k))

/-- Known value: bare Coulomb, `g = 1`, at `k = 1/2`: the closed form at `k = 1/2`. -/
theorem static_limit_instance :
    Tendsto (fun w => (π : ℂ) ^ 3 * Pi1 (fun _ => 1) (1 / 2) 1 w)
      (𝓝[{w : ℂ | 0 < w.im ∧ 1 * ‖w‖ ≤ w.im}] 0) (𝓝 ((I (1 / 2) : ℝ) : ℂ)) := by
  have h := static_limit (g := fun _ => 1) measurable_const ⟨1, fun _ _ => by simp⟩ (k := 1 / 2) (m := 1)
    (κ := 1) (by norm_num) le_rfl one_pos one_pos
  have e : (∫ y in (0 : ℝ)..(2 + 1 / 2) ^ 2, T (1 / 2) y * 1 / y) = I (1 / 2) := by
    simp_rw [mul_one]; exact R6.E6LA.Third.first (by norm_num) le_rfl
  rwa [e] at h

/-- Known value: the Yukawa case at `k = 1/2`, `m = 1` is the response of myb43i2l-d2o0wy. -/
theorem static_eq_instance : static yuk (1 / 2) 1 = R11.E11.Final.resp (1 / 2) 1 :=
  (static_eq yuk_meas ⟨1, yuk_bd⟩ (by norm_num) le_rfl one_pos).trans R14.E14C.Reg.yukawa_resp_instance.1

/-- Known value: Yukawa at `m = 1/2`: `-1 + (ln 17)/16`. -/
theorem local_term_instance :
    Tendsto (fun k => static yuk k (1 / 2)) (𝓝[>] 0) (𝓝 (-1 + log 17 / 16)) := by
  have h := local_term yuk_meas ⟨1, yuk_bd⟩ (m := 1 / 2) (by norm_num)
  have e : loc yuk (1 / 2) = -1 + log 17 / 16 := by
    have a := tendsto_nhds_unique R14.E14C.Reg.local_term_instance
      (R14.E14C.Reg.local_term yuk_meas ⟨1, yuk_bd⟩ (m := 1 / 2) (by norm_num))
    exact a.symm
  rwa [e] at h

/-- Known value: Yukawa along `k = m`: the limit is `1/36 + (5/2 - π/2 - ln 2)/6`. -/
theorem ray_limit_instance : Tendsto (fun m => Kst yuk (1 * m) m) (𝓝[>] 0)
    (𝓝 (1 / 36 + (5 / 2 - π / 2 - log 2) / 6)) := by
  have e : Phi yuk 1 = 1 / 36 + (5 / 2 - π / 2 - log 2) / 6 := R14.E14C.Reg.Phi_yuk_one
  rw [← e]
  exact ray_limit R14.E14C.Reg.yuk_regulator one_pos

theorem limit_points_instance : LimitPoint yuk (1 / 36 + (5 / 2 - π / 2 - log 2) / 6) :=
  (limit_points R14.E14C.Reg.yuk_regulator _).2
    (subset_closure ⟨1, mem_Ioi.2 one_pos, R14.E14C.Reg.Phi_yuk_one⟩)

theorem same_limit_points_nonvacuous : ∃ (g : ℝ → ℝ) (_ : ℝ), Regulator g :=
  ⟨yuk, 0, R14.E14C.Reg.yuk_regulator⟩

theorem local_term_nonvacuous : ∃ (g : ℝ → ℝ) (m : ℝ), Measurable g ∧
    (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ 0 < m := ⟨yuk, 1, yuk_meas, ⟨1, yuk_bd⟩, one_pos⟩

theorem ray_limit_nonvacuous : ∃ (g : ℝ → ℝ) (c : ℝ), Regulator g ∧ 0 < c :=
  ⟨yuk, 1, R14.E14C.Reg.yuk_regulator, one_pos⟩

/-- Bare Coulomb at `k = 1/2`, `w = i`. -/
theorem integrand_integrable_instance :
    Integrable (fun r : P × P => Ig (fun _ => 1) (1 / 2) 1 Complex.I r.1 r.2) :=
  integrand_integrable measurable_const ⟨1, fun _ _ => by simp⟩ (by norm_num) le_rfl (by simp)

theorem yukawa_is_known_instance :
    Pi1 yuk (1 / 2) 1 Complex.I = R11.E11.Final.Pi1 (1 / 2) 1 Complex.I := yukawa_is_known one_pos _ _

end R15.X15E.Static
end

#print axioms R15.X15E.Static.static_limit
#print axioms R15.X15E.Static.static_eq
#print axioms R15.X15E.Static.limit_points
#print axioms R15.X15E.Static.integrand_integrable
#print axioms R15.X15E.Static.yukawa_is_known
#print axioms R15.X15E.Static.local_term
#print axioms R15.X15E.Static.ray_limit
#print axioms R15.X15E.Static.same_limit_points
#print axioms R15.X15E.Static.static_limit_instance