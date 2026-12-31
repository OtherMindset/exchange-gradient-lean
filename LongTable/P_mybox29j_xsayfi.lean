import LongTable.P_mybosjuz_xj5swc
import LongTable.P_mybo279j_tjdu6t

/-! What the regulator dependence of the exchange coefficient in arXiv:2602.00237v1 is, as a statement about its
formulas. Units `e = m = 1`; coefficients are multiplied by `π³ k_F²`.

The coefficient (this file's transcription of manuscript.tex): `SigF` lines 1250-1251, `Del2` lines 1227-1229,
`first`, `second` lines 1192-1199 with line 937-938 (exchange part, after the frequency integral), `third` lines
468-469, `outer` lines 464-467, `shell` line 478 with its constant left as `c`. `Tot` is `-∂Σ_F/∂μ₀` along
`λ = λ_c β(k_F)`; `bKept` keeps both parts of the relation of lines 1222-1225, `bLeft` leaves the second part out.
`Λ₂` itself is `Lam2` of #mybosjuz-xj5swc (`kept_is_vertex`).
The response: `Pi1`, `resp`, `Iloc` are those of #myb43i2l-d2o0wy (the integral of Eq. (4) of arXiv:1506.08342v2
as transcribed there), with `k_F = 1` and the screening a fixed number.
All definitions are written out here and are equal to the imported ones by `rfl`. -/

set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set Filter Topology Real

namespace R16.Y16B.Final

/-! ### Definitions: the coefficient -/

abbrev Mom := (ℝ × ℝ) × ℝ
def nsq (q : Mom) : ℝ := q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2
def V (lam : ℝ) (q : Mom) : ℝ := 4 * π / (nsq q + lam ^ 2)
/-- `Σ_F(p)` at Fermi wave number `K` and screening `lam` -/
def SigF (K lam p : ℝ) : ℝ := -(1 / (2 * π) ^ 3) * ∫ q in {q : Mom | nsq q < K ^ 2}, V lam (q - ((0, 0), p))
/-- `Δ₂(p)` -/
def Del2 (K lam p : ℝ) : ℝ := -(1 / (2 * π) ^ 3) * ∫ q in {q : Mom | nsq q < K ^ 2}, V lam (q - ((0, 0), p)) ^ 2
/-- `Λ₂(p)`: the screening is held fixed in the derivative -/
def Lam2 (K lam p : ℝ) : ℝ := -deriv (fun μ => SigF (√(2 * μ)) lam p) (K ^ 2 / 2)
/-- `-∂Σ_F(p)/∂μ₀` with the screening moving along `λ_c β(k_F)` -/
def Tot (β : ℝ → ℝ) (kF lc p : ℝ) : ℝ := -deriv (fun μ => SigF (√(2 * μ)) (lc * β (√(2 * μ))) p) (kF ^ 2 / 2)

/-- `d/dμ` at `μ = P²/2` -/
def Dop (f : ℝ → ℝ) : ℝ → ℝ := fun P => deriv f P / P
/-- `∫ d³p/(2π)³ F(p) ∂ⁿΘ(μ₀ - p²/2)/∂μ₀ⁿ` at `μ₀ = K²/2`: the `n`-th derivative of `∫ F Θ`, `F` held fixed -/
def N (n : ℕ) (F : ℝ → ℝ) (K : ℝ) : ℝ := 1 / (2 * π ^ 2) * (Dop^[n] fun P => ∫ p in (0:ℝ)..P, p ^ 2 * F p) K

/-- the self-energy diagrams: `-∫ Σ [Θ'''/2 - ε Θ''''/9]` -/
def first (K lam : ℝ) : ℝ := -(N 3 (SigF K lam) K / 2 - N 4 (fun p => p ^ 2 / 2 * SigF K lam p) K / 9)
/-- the vertex diagram with vertex function `Λ`: `∫ Λ [Θ''/2 - ε Θ'''/9]` -/
def second (Λ : ℝ → ℝ) (K : ℝ) : ℝ := N 2 Λ K / 2 - N 3 (fun p => p ^ 2 / 2 * Λ p) K / 9
def third (K lam : ℝ) : ℝ := N 3 (SigF K lam) K / 6
def shell (c K lam : ℝ) : ℝ := -(SigF K lam K / (c * K ^ 3))

/-- `b'_x` as one derivative in `μ₀` of the whole integral, the screening moving with `k_F` -/
def outer (β : ℝ → ℝ) (kF lc : ℝ) : ℝ :=
  -deriv (fun μ => N 2 (SigF (√(2 * μ)) (lc * β (√(2 * μ)))) (√(2 * μ)) / 2
    - N 3 (fun p => p ^ 2 / 2 * SigF (√(2 * μ)) (lc * β (√(2 * μ))) p) (√(2 * μ)) / 9) (kF ^ 2 / 2)

/-- the coefficient with both parts of the relation between `-∂Σ_F/∂μ₀` and `Λ₂` kept -/
def bKept (c : ℝ) (β : ℝ → ℝ) (kF lc : ℝ) : ℝ :=
  first kF (lc * β kF)
    + second (fun p => Tot β kF lc p - lc ^ 2 * β kF / (2 * π) * (deriv β kF / kF) * Del2 kF (lc * β kF) p) kF
    + third kF (lc * β kF) + shell c kF (lc * β kF)
/-- the coefficient with `-∂Σ_F/∂μ₀` put for `Λ₂` and the second part left out -/
def bLeft (c : ℝ) (β : ℝ → ℝ) (kF lc : ℝ) : ℝ :=
  first kF (lc * β kF) + second (Tot β kF lc) kF + third kF (lc * β kF) + shell c kF (lc * β kF)

/-- logarithmic slope of the regulator, `d ln β/d ln k_F` -/
def slope (β : ℝ → ℝ) (kF : ℝ) : ℝ := kF * deriv β kF / β kF
def b (y : ℝ) : ℝ := (40 - 6 * y ^ 2 - 3 * y ^ 4) / (36 * (y ^ 2 + 4) ^ 2) + y ^ 2 / 48 * log (1 + 4 / y ^ 2)

/-! ### Definitions: the response -/

/-- Occupation at zero temperature, `k_F = 1`. -/
def n (p : Mom) : ℝ := if nsq p < 1 then 1 else 0
/-- Energy `p²/2`. -/
def en (p : Mom) : ℝ := nsq p / 2
/-- `p + k`, the wave vector `k` along the third axis. -/
def up (k : ℝ) (p : Mom) : Mom := (p.1, p.2 + k)
/-- The integrand of the first-order exchange response at screening `m` and complex frequency `w`. -/
def Ig (k m : ℝ) (w : ℂ) (p p' : Mom) : ℂ :=
  ((V m (p - p') * ((n p - n (up k p)) * (n p' - n (up k p'))) : ℝ) : ℂ)
    / (w + en p - en (up k p))
    * (1 / (w + en p - en (up k p)) - 1 / (w + en p' - en (up k p')))
def Pi1 (k m : ℝ) (w : ℂ) : ℂ :=
  2 * ∫ p : Mom, ∫ p' : Mom, 1 / ((2 * π) ^ 3 * (2 * π) ^ 3) * Ig k m w p p'
/-- `π³` times the static limit `w = iη`, `η → 0+`, of `Pi1`; units `k_F = 1`. -/
def resp (k m : ℝ) : ℝ :=
  (limUnder (𝓝[>] (0:ℝ)) fun η : ℝ => (π : ℂ) ^ 3 * Pi1 k m (η * Complex.I)).re
/-- its value at `k → 0`, see `response_coefficient` -/
def Iloc (m : ℝ) : ℝ := -1 + m ^ 2 / 4 * log (1 + 4 / m ^ 2)

theorem bKept_eq : bKept = Coef.bKept := rfl
theorem bLeft_eq : bLeft = Coef.bLeft := rfl
theorem outer_eq' : outer = Coef.outer := rfl
theorem third_eq' : third = Coef.third := rfl
theorem slope_eq : slope = Coef.slope := rfl
theorem b_eq : b = Coef.b := rfl
theorem resp_eq' : resp = R11.E11.Final.resp ∧ Iloc = R11.E11.Final.Iloc := ⟨rfl, rfl⟩

section expansion
open R3.E3L (SmallK.f SmallK.I)
open R15.X15D.Resp (sq0 lam al be Af M y0 f_eq near_zero)

/-- `g(k) = g₀ + c k² + o(k²)` as `k → 0+` -/
def Exp (g : ℝ → ℝ) (g0 c : ℝ) : Prop := Tendsto (fun k => (g k - g0) / k ^ 2) (𝓝[>] 0) (𝓝 c)

lemma Exp.lim {g : ℝ → ℝ} {g0 c : ℝ} (h : Exp g g0 c) : Tendsto g (𝓝[>] 0) (𝓝 g0) :=
  R15.X15D.Resp.Has2.lim ⟨c, h⟩
lemma Exp.add {f g : ℝ → ℝ} {a b c d : ℝ} (hf : Exp f a c) (hg : Exp g b d) :
    Exp (fun k => f k + g k) (a + b) (c + d) := (Tendsto.add hf hg).congr fun k => by ring
lemma Exp.mul {f g : ℝ → ℝ} {a b c d : ℝ} (hf : Exp f a c) (hg : Exp g b d) :
    Exp (fun k => f k * g k) (a * b) (c * b + a * d) :=
  ((Tendsto.mul hf hg.lim).add (Tendsto.const_mul a hg)).congr fun k => by ring
lemma Exp.smul {f : ℝ → ℝ} {a c : ℝ} (r : ℝ) (hf : Exp f a c) : Exp (fun k => r * f k) (r * a) (r * c) :=
  (Tendsto.const_mul r hf).congr fun k => by ring
lemma Exp.of_sq {F : ℝ → ℝ} {c : ℝ} (hF : HasDerivAt F c 0) : Exp (fun k => F (k ^ 2)) (F 0) c := by
  have s : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨sq0, by
      filter_upwards [self_mem_nhdsWithin] with k (k0 : 0 < k)
      exact (pow_pos k0 2).ne'⟩
  refine ((hasDerivAt_iff_tendsto_slope_zero.1 hF).comp s).congr fun k => ?_
  simp only [Function.comp, zero_add, smul_eq_mul]
  ring

lemma lam_exp : Exp lam (1 / 4) (1 / 48) := by
  have d : Tendsto (fun k : ℝ => 2 - k ^ 2 / 2) (𝓝[>] 0) (𝓝 2) := by
    simpa using (sq0.div_const 2).const_sub 2
  have h := (R3.E3L.SmallK.f_lim.add_const (1 / 8)).div d two_ne_zero
  rw [show (-(1 / 12) + 1 / 8 : ℝ) / 2 = 1 / 48 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1 / 2)] with k hk
  obtain ⟨k0, k1⟩ := hk
  have h1 : 4 - k ^ 2 ≠ 0 := by nlinarith
  have h2 : 2 - k ^ 2 / 2 ≠ 0 := by nlinarith
  have e : SmallK.f (k / 2) = 1 / 2 + lam k * (2 - k ^ 2 / 2) := by
    rw [f_eq k0 k1.le]
    unfold lam R4.E4L.Density.ell R12.E12C.Grad.fL
    field_simp; ring
  simp only [Pi.div_apply]
  rw [e, div_eq_iff h2, div_mul_eq_mul_div, eq_div_iff (pow_pos k0 2).ne', add_mul, div_mul_cancel₀ _ (pow_pos k0 2).ne']
  ring

lemma M_exp {w : ℝ} (w0 : 0 < w) : Exp (M w) (-1 + w / 4 * (log (4 + w) - log w))
    ((40 - 6 * w - 3 * w ^ 2) / (36 * (w + 4) ^ 2) + w / 48 * (log (4 + w) - log w) - 16 / (4 + w) ^ 2 / 24) := by
  have w4 : (4 : ℝ) + w ≠ 0 := by positivity
  have w5 : (4 : ℝ) + 0 + w ≠ 0 := by simpa using w4
  have p : HasDerivAt (fun u : ℝ => 4 + u + w) 1 0 := ((hasDerivAt_id' 0).const_add 4).add_const w
  have q : HasDerivAt (fun u : ℝ => 4 + u) 1 0 := (hasDerivAt_id' 0).const_add 4
  have al2 : Exp (al w) (w / (4 + w) ^ 2) (-(2 * w) / (4 + w) ^ 3) := by
    have h := Exp.of_sq (((hasDerivAt_const (0:ℝ) w).fun_div (p.fun_pow 2) (pow_ne_zero 2 w5)).congr_deriv
      (g' := -(2 * w) / (4 + w) ^ 3) (by simp only [add_zero]; push_cast; field_simp; ring))
    simp only [add_zero] at h; exact h
  have be2 : Exp (be w) (4 ^ 2 / (4 + w) ^ 2) (8 * w / (4 + w) ^ 3) := by
    have h := Exp.of_sq (((q.fun_pow 2).fun_div (p.fun_pow 2) (pow_ne_zero 2 w5)).congr_deriv
      (g' := 8 * w / (4 + w) ^ 3) (by simp only [add_zero]; push_cast; field_simp; ring))
    simp only [add_zero] at h; exact h
  have A2 : Exp (fun k => Af w (y0 k)) (Af w 4)
      (1 - w / (4 + w) - 4 * w / (4 + w) ^ 2 + 16 * w / (4 + w) ^ 3 - 48 / (4 + w) ^ 2 + 128 / (4 + w) ^ 3) := by
    have D := (((q.fun_sub (((p.log w5).sub_const (log w)).const_mul w)).fun_sub
      ((((hasDerivAt_const (0:ℝ) w).fun_div (p.fun_pow 2) (pow_ne_zero 2 w5)).fun_mul (q.fun_pow 2)).div_const 2)).fun_sub
      (((q.fun_pow 2).fun_div (p.fun_pow 2) (pow_ne_zero 2 w5)).fun_mul q)).congr_deriv
      (g' := 1 - w / (4 + w) - 4 * w / (4 + w) ^ 2 + 16 * w / (4 + w) ^ 3 - 48 / (4 + w) ^ 2 + 128 / (4 + w) ^ 3)
      (by simp only [add_zero]; push_cast; field_simp; ring)
    have h := Exp.of_sq D
    simp only [add_zero] at h; exact h
  have f2 : Exp (fun k => SmallK.f (k / 2)) 1 (-(1 / 12)) := R3.E3L.SmallK.f_lim
  have I2 : Exp SmallK.I (-1) (1 / 36) := R3.E3L.SmallK.coeff.congr fun k => by rw [sub_neg_eq_add]
  have h := ((al2.mul ((f2.mul f2).smul (-2))).add (be2.mul I2)).add ((lam_exp.mul A2).smul (-1))
  have e : (fun k => al w k * (-2 * (SmallK.f (k / 2) * SmallK.f (k / 2))) + be w k * SmallK.I k
      + -1 * (lam k * Af w (y0 k))) = M w := by funext k; rw [M]; ring
  rw [e] at h
  convert h using 1
  · rw [Af]; field_simp; ring
  · rw [Af]; field_simp; ring

/-- **The `k²` coefficient of the static exchange response at fixed screening `m > 0`, in closed form.** -/
theorem response_coefficient {m : ℝ} (m0 : 0 < m) :
    Tendsto (fun k => resp k m) (𝓝[>] 0) (𝓝 (Iloc m)) ∧
    Tendsto (fun k => (resp k m - Iloc m) / k ^ 2) (𝓝[>] 0) (𝓝 (b m)) := by
  suffices h : Exp (fun k => resp k m) (Iloc m) (b m) from ⟨h.lim, h⟩
  rw [resp_eq'.1, resp_eq'.2]
  have w0 : 0 < m ^ 2 := by positivity
  have w4 : (4 : ℝ) + m ^ 2 ≠ 0 := by positivity
  have l : log (1 + 4 / m ^ 2) = log (4 + m ^ 2) - log (m ^ 2) := by
    rw [← log_div w4 w0.ne']; congr 1; field_simp; ring
  have hc := M_exp w0
  rw [← l, show -1 + m ^ 2 / 4 * log (1 + 4 / m ^ 2) = R11.E11.Final.Iloc m from rfl] at hc
  have be0 : Tendsto (fun k => be (m ^ 2) k / 24) (𝓝[>] 0) (𝓝 (16 / (4 + m ^ 2) ^ 2 / 24)) := by
    have c : ContinuousAt (fun k => be (m ^ 2) k / 24) 0 := by
      unfold be y0; exact ContinuousAt.div_const (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using w4)) 24
    have := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert this using 2
    unfold be y0; norm_num
  have err : Tendsto (fun k => (R11.E11.Final.resp k m - M (m ^ 2) k - be (m ^ 2) k * k ^ 2 / 24) / k ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have z : Tendsto (fun k : ℝ => (270 + 9 / m ^ 2) * k) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (270 + 9 / m ^ 2)
    refine squeeze_zero_norm' ?_ z
    filter_upwards [near_zero] with k ⟨⟨k0, k1⟩, l0, f0, mu⟩
    have h := R15.X15D.Inner.remainder w0 k0 k1 (R14.E14C.Est.phys ⟨k0, k1⟩) l0 f0 mu
    have r : R11.E11.Final.resp k m = ∫ y in (0:ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y / (y + m ^ 2) :=
      R11.E11.Final.response_eq k0 k1.le m0
    rw [← r] at h
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos k0 2), div_le_iff₀ (pow_pos k0 2)]
    exact h.trans_eq (by ring)
  have S := (err.add hc).add be0
  rw [show 0 + ((40 - 6 * m ^ 2 - 3 * (m ^ 2) ^ 2) / (36 * (m ^ 2 + 4) ^ 2) + m ^ 2 / 48 * log (1 + 4 / m ^ 2)
    - 16 / (4 + m ^ 2) ^ 2 / 24) + 16 / (4 + m ^ 2) ^ 2 / 24 = b m by rw [b]; ring] at S
  refine S.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (k0 : 0 < k)
  field_simp
  ring
end expansion

section main
variable {β : ℝ → ℝ} {kF lc : ℝ}

lemma at_tendsto : Tendsto (fun y : ℝ => y * arctan (2 / y)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => |y| * (π / 2)) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun y : ℝ => |y| * (π / 2) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine squeeze_zero_norm (fun y => ?_) h
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩)
    (abs_nonneg _)

lemma s_tendsto : Tendsto Coef.s (𝓝[>] 0) (𝓝 1) := by
  have r : Tendsto (fun y : ℝ => (40 - 6 * y ^ 2 - 3 * y ^ 4) / (36 * (y ^ 2 + 4) ^ 2)) (𝓝[>] 0) (𝓝 (5 / 72)) := by
    have c : Continuous fun y : ℝ => (40 - 6 * y ^ 2 - 3 * y ^ 4) / (36 * (y ^ 2 + 4) ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    norm_num at this ⊢; exact this
  have B : Tendsto b (𝓝[>] 0) (𝓝 (5 / 72)) := R3.E3B.Reg.b_tendsto
  have := (((B.sub r).const_mul 12).const_add 1).sub at_tendsto
  norm_num at this
  refine this.congr fun y => ?_
  rw [Coef.s, b]; ring

/-- **The limits `λ_c → 0+`, for every regulator `β` that is positive and differentiable at `k_F`.** -/
theorem limits {c : ℝ} (hc : c ≠ 0) (hk : 0 < kF) (hβ : 0 < β kF) (hd : DifferentiableAt ℝ β kF) :
    Tendsto (fun lc => π ^ 3 * kF ^ 2 * bKept c β kF lc) (𝓝[>] 0) (𝓝 (-(1 / 72) + π ^ 2 / c)) ∧
    Tendsto (fun lc => π ^ 3 * kF ^ 2 * bLeft c β kF lc) (𝓝[>] 0)
      (𝓝 (-(1 / 72) + π ^ 2 / c + 5 / 36 * slope β kF)) := by
  have r : Tendsto (fun lc : ℝ => lc * β kF / kF) (𝓝[>] 0) (𝓝[>] 0) :=
    (R3.E3B.Reg.ray (div_pos hβ hk)).congr fun l => (mul_div_assoc _ _ _).symm
  have pp := pi_pos
  have A : Tendsto (fun lc => π ^ 3 * kF ^ 2 * bKept c β kF lc) (𝓝[>] 0) (𝓝 (-(1 / 72) + π ^ 2 / c)) := by
    have B : Tendsto b (𝓝[>] 0) (𝓝 (5 / 72)) := R3.E3B.Reg.b_tendsto
    have h := (B.comp r).add ((s_tendsto.comp r).const_mul (π ^ 2 / c - 1 / 12))
    rw [show 5 / 72 + (π ^ 2 / c - 1 / 12) * 1 = -(1 / 72) + π ^ 2 / c by ring] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    rw [bKept_eq, Coef.kept_value hc hk hβ hd hl, ← b_eq]; simp only [Function.comp]; field_simp
  refine ⟨A, ?_⟩
  have D : Tendsto Coef.d (𝓝[>] 0) (𝓝 (-5 / 36)) := R3.E3B.Reg.d_tendsto
  have h := A.sub ((D.comp r).const_mul (slope β kF))
  rw [show -(1 / 72) + π ^ 2 / c - slope β kF * (-5 / 36) = -(1 / 72) + π ^ 2 / c + 5 / 36 * slope β kF by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  rw [bLeft_eq, bKept_eq, slope_eq, Coef.left_value hc hk hβ hd hl]; simp only [Function.comp]; field_simp

/-- With `c = 12π²` the two limits are `5/72` and `(5/72)(1 + 2 slope)`. -/
theorem limits_twelve (hk : 0 < kF) (hβ : 0 < β kF) (hd : DifferentiableAt ℝ β kF) :
    Tendsto (fun lc => π ^ 3 * kF ^ 2 * bKept (12 * π ^ 2) β kF lc) (𝓝[>] 0) (𝓝 (5 / 72)) ∧
    Tendsto (fun lc => π ^ 3 * kF ^ 2 * bLeft (12 * π ^ 2) β kF lc) (𝓝[>] 0) (𝓝 (5 / 72 * (1 + 2 * slope β kF))) := by
  have pp := pi_pos
  have h := limits (c := 12 * π ^ 2) (by positivity) hk hβ hd
  have e : -(1 / 72) + π ^ 2 / (12 * π ^ 2) = 5 / 72 := by field_simp; norm_num
  rw [e] at h
  refine ⟨h.1, ?_⟩
  rw [show 5 / 72 * (1 + 2 * slope β kF) = 5 / 72 + 5 / 36 * slope β kF by ring]; exact h.2

/-- **The link.** At fixed `λ_c` the coefficient with both parts kept, with `c = 12π²`, is the `k²` coefficient of
the static exchange response at the fixed screening `m = λ_c β(k_F)/k_F` (`k` and `m` in units of `k_F`). -/
theorem same_coefficient (hk : 0 < kF) (hβ : 0 < β kF) (hd : DifferentiableAt ℝ β kF) (hl : 0 < lc) :
    Tendsto (fun k => (resp k (lc * β kF / kF) - Iloc (lc * β kF / kF)) / k ^ 2) (𝓝[>] 0)
      (𝓝 (π ^ 3 * kF ^ 2 * bKept (12 * π ^ 2) β kF lc)) := by
  have pp := pi_pos
  have h := (response_coefficient (m := lc * β kF / kF) (by positivity)).2
  have e : π ^ 3 * kF ^ 2 * bKept (12 * π ^ 2) β kF lc = b (lc * β kF / kF) := by
    rw [bKept_eq, Coef.kept_value (by positivity) hk hβ hd hl, ← b_eq,
      show π ^ 2 / (12 * π ^ 2) - 1 / 12 = 0 by field_simp; norm_num]
    field_simp; ring
  rw [e]; exact h

lemma third_value (hk : 0 < kF) {y : ℝ} (y0 : 0 < y) : π ^ 3 * kF ^ 2 * third kF y
    = 1 / 12 * (1 + (2 + (y / kF) ^ 2) / (4 + (y / kF) ^ 2) - y / kF * arctan (2 / (y / kF))) := by
  rw [third_eq', Coef.third, Coef.N3_eq (Coef.S_a hk y0) (Coef.S_b y0) (Coef.S_c y0 kF) hk, Coef.S1, Coef.S2,
    Coef.At_at hk y0, Coef.Lg1_at, Coef.At1_at y0]
  generalize arctan (2 / (y / kF)) = A
  have pp := pi_pos
  field_simp
  ring

lemma shell_value {c : ℝ} (hc : c ≠ 0) (hk : 0 < kF) {y : ℝ} (y0 : 0 < y) :
    π ^ 3 * kF ^ 2 * Coef.shell c kF y = π ^ 2 / c * Coef.s (y / kF) := by
  have S' : Coef.SigF kF y kF = Coef.S0 kF y kF / kF := by
    rw [eq_div_iff hk.ne']; exact mul_left_cancel₀ hk.ne' (by linear_combination Coef.S_a hk y0 kF hk)
  rw [Coef.shell, S', Coef.S0, Coef.Lg_at hk y0, Coef.At_at hk y0, Coef.s]
  generalize arctan (2 / (y / kF)) = A
  generalize log (1 + 4 / (y / kF) ^ 2) = L
  have pp := pi_pos
  field_simp
  ring

/-- **The single-derivative form of `b'_x`, and `b''_x`, as `λ_c → 0+`.** -/
theorem outer_limits (hk : 0 < kF) (hβ : 0 < β kF) (hd : DifferentiableAt ℝ β kF) :
    Tendsto (fun lc => π ^ 3 * kF ^ 2 * outer β kF lc) (𝓝[>] 0) (𝓝 (-(5 / 36) * (1 - slope β kF))) ∧
    Tendsto (fun lc => π ^ 3 * kF ^ 2 * third kF (lc * β kF)) (𝓝[>] 0) (𝓝 (1 / 8)) := by
  have r : Tendsto (fun lc : ℝ => lc * β kF / kF) (𝓝[>] 0) (𝓝[>] 0) :=
    (R3.E3B.Reg.ray (div_pos hβ hk)).congr fun l => (mul_div_assoc _ _ _).symm
  have T : Tendsto (fun lc => π ^ 3 * kF ^ 2 * third kF (lc * β kF)) (𝓝[>] 0) (𝓝 (1 / 8)) := by
    have q : Tendsto (fun u : ℝ => (2 + u ^ 2) / (4 + u ^ 2)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have c : Continuous fun u : ℝ => (2 + u ^ 2) / (4 + u ^ 2) :=
        Continuous.div (by fun_prop) (by fun_prop) fun u => by positivity
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      norm_num at this ⊢; exact this
    have h := (((q.const_add 1).sub at_tendsto).const_mul (1 / 12)).comp r
    rw [show (1 / 12 * (1 + 1 / 2 - 0) : ℝ) = 1 / 8 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    exact (third_value hk (mul_pos hl hβ)).symm
  refine ⟨?_, T⟩
  have h := (((limits (c := 1) one_ne_zero hk hβ hd).2.sub T).sub ((s_tendsto.comp r).const_mul (π ^ 2 / 1)))
  rw [show -(1 / 72) + π ^ 2 / 1 + 5 / 36 * slope β kF - 1 / 8 - π ^ 2 / 1 * 1 = -(5 / 36) * (1 - slope β kF) by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have e := shell_value one_ne_zero hk (mul_pos hl hβ)
  rw [outer_eq', Coef.outer_eq hk hβ hd hl, bLeft_eq, Coef.bLeft, third_eq']
  simp only [Function.comp]
  linear_combination e

end main

theorem response_coefficient_nonvacuous : ∃ m : ℝ, 0 < m := ⟨1, one_pos⟩
theorem same_coefficient_nonvacuous : ∃ (β : ℝ → ℝ) (kF lc : ℝ),
    0 < kF ∧ 0 < β kF ∧ DifferentiableAt ℝ β kF ∧ 0 < lc :=
  ⟨fun k => k, 1, 1, one_pos, one_pos, differentiableAt_id, one_pos⟩
/-- screening equal to `k_F`: the coefficient is `31/900 + (ln 5)/48` -/
theorem response_coefficient_instance :
    Tendsto (fun k => (resp k 1 - Iloc 1) / k ^ 2) (𝓝[>] 0) (𝓝 (31 / 900 + log 5 / 48)) := by
  have h := (response_coefficient one_pos).2
  rw [b] at h; norm_num at h
  rw [show 31 / 900 + log 5 / 48 = 31 / 900 + 1 / 48 * log 5 by ring]; exact h
theorem same_coefficient_instance :
    Tendsto (fun k => (resp k (1 * (fun k : ℝ => k) 1 / 1) - Iloc (1 * (fun k : ℝ => k) 1 / 1)) / k ^ 2) (𝓝[>] 0)
      (𝓝 (31 / 900 + log 5 / 48)) := by
  have h := same_coefficient (β := fun k : ℝ => k) one_pos one_pos differentiableAt_id one_pos
  have pp := pi_pos
  rw [bKept_eq, Coef.kept_value_instance] at h
  rw [show 31 / 900 + log 5 / 48 = π ^ 3 * 1 ^ 2 * ((31 / 900 + log 5 / 48) / π ^ 3) by field_simp]; exact h
theorem limits_nonvacuous : ∃ (β : ℝ → ℝ) (kF c : ℝ), c ≠ 0 ∧ 0 < kF ∧ 0 < β kF ∧ DifferentiableAt ℝ β kF :=
  ⟨fun k => k, 1, 1, one_ne_zero, one_pos, one_pos, differentiableAt_id⟩
/-- also for `outer_limits` -/
theorem limits_twelve_nonvacuous : ∃ (β : ℝ → ℝ) (kF : ℝ), 0 < kF ∧ 0 < β kF ∧ DifferentiableAt ℝ β kF :=
  ⟨fun k => k, 1, one_pos, one_pos, differentiableAt_id⟩

lemma pw (a : ℝ) : 0 < (fun k : ℝ => k ^ a) 1 ∧ DifferentiableAt ℝ (fun k : ℝ => k ^ a) 1 ∧
    slope (fun k : ℝ => k ^ a) 1 = a := by
  have h := _root_.Real.hasDerivAt_rpow_const (x := (1:ℝ)) (p := a) (Or.inl one_ne_zero)
  refine ⟨by simp, h.differentiableAt, ?_⟩
  rw [slope, h.deriv]; simp

/-- `β(k) = k`, `k_F = 1`, and `c = 12π³` in the shell term. -/
theorem limits_instance :
    Tendsto (fun lc => π ^ 3 * 1 ^ 2 * bKept (12 * π ^ 3) (fun k => k ^ (1:ℝ)) 1 lc) (𝓝[>] 0)
      (𝓝 (-(1 / 72) + 1 / (12 * π))) ∧
    Tendsto (fun lc => π ^ 3 * 1 ^ 2 * bLeft (12 * π ^ 3) (fun k => k ^ (1:ℝ)) 1 lc) (𝓝[>] 0)
      (𝓝 (1 / 8 + 1 / (12 * π))) := by
  have pp := pi_pos
  have h := limits (c := 12 * π ^ 3) (β := fun k : ℝ => k ^ (1:ℝ)) (by positivity) one_pos (pw 1).1 (pw 1).2.1
  rw [(pw 1).2.2, show -(1 / 72) + π ^ 2 / (12 * π ^ 3) + 5 / 36 * 1 = 1 / 8 + 1 / (12 * π) by field_simp; ring,
    show π ^ 2 / (12 * π ^ 3) = 1 / (12 * π) by field_simp] at h
  exact h
/-- `β(k) = k`, `k_F = 1`: the slope is `1`. -/
theorem outer_limits_instance :
    Tendsto (fun lc => π ^ 3 * 1 ^ 2 * outer (fun k => k ^ (1:ℝ)) 1 lc) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun lc => π ^ 3 * 1 ^ 2 * third 1 (lc * (fun k : ℝ => k ^ (1:ℝ)) 1)) (𝓝[>] 0) (𝓝 (1 / 8)) := by
  have h := outer_limits (β := fun k : ℝ => k ^ (1:ℝ)) one_pos (pw 1).1 (pw 1).2.1
  rw [(pw 1).2.2, show -(5 / 36) * (1 - 1) = (0:ℝ) by norm_num] at h
  exact h

/-- `k_F = 1`, `c = 12π²`, and `β(k) = k`, `k^(1/2)`, `k^(-3/10)`: kept, always `5/72`; left out, `5/24`, `5/36`, `1/36`. -/
theorem limits_twelve_instance :
    (Tendsto (fun lc => π ^ 3 * 1 ^ 2 * bKept (12 * π ^ 2) (fun k => k ^ (1:ℝ)) 1 lc) (𝓝[>] 0) (𝓝 (5 / 72)) ∧
      Tendsto (fun lc => π ^ 3 * 1 ^ 2 * bLeft (12 * π ^ 2) (fun k => k ^ (1:ℝ)) 1 lc) (𝓝[>] 0) (𝓝 (5 / 24))) ∧
    (Tendsto (fun lc => π ^ 3 * 1 ^ 2 * bKept (12 * π ^ 2) (fun k => k ^ (1 / 2 : ℝ)) 1 lc) (𝓝[>] 0) (𝓝 (5 / 72)) ∧
      Tendsto (fun lc => π ^ 3 * 1 ^ 2 * bLeft (12 * π ^ 2) (fun k => k ^ (1 / 2 : ℝ)) 1 lc) (𝓝[>] 0) (𝓝 (5 / 36))) ∧
    (Tendsto (fun lc => π ^ 3 * 1 ^ 2 * bKept (12 * π ^ 2) (fun k => k ^ (-(3 / 10) : ℝ)) 1 lc) (𝓝[>] 0) (𝓝 (5 / 72)) ∧
      Tendsto (fun lc => π ^ 3 * 1 ^ 2 * bLeft (12 * π ^ 2) (fun k => k ^ (-(3 / 10) : ℝ)) 1 lc) (𝓝[>] 0) (𝓝 (1 / 36))) := by
  have h := fun a : ℝ => limits_twelve (β := fun k : ℝ => k ^ a) one_pos (pw a).1 (pw a).2.1
  refine ⟨?_, ?_, ?_⟩
  · have := h 1; rw [(pw 1).2.2] at this; norm_num at this ⊢; exact this
  · have := h (1 / 2); rw [(pw (1 / 2)).2.2] at this; norm_num at this ⊢; exact this
  · have := h (-(3 / 10)); rw [(pw (-(3 / 10))).2.2] at this; norm_num at this ⊢; exact this

end R16.Y16B.Final
end

#check @R16.Y16B.Final.response_coefficient
#check @R16.Y16B.Final.same_coefficient
#check @R16.Y16B.Final.limits
#check @R16.Y16B.Final.limits_twelve
#check @R16.Y16B.Final.outer_limits
#print axioms R16.Y16B.Final.response_coefficient
#print axioms R16.Y16B.Final.same_coefficient
#print axioms R16.Y16B.Final.limits
#print axioms R16.Y16B.Final.limits_twelve
#print axioms R16.Y16B.Final.outer_limits
#print axioms R16.Y16B.Final.response_coefficient_instance
#print axioms R16.Y16B.Final.limits_twelve_instance
#print axioms R16.Y16B.Final.limits_instance
#print axioms R16.Y16B.Final.outer_limits_instance
#print axioms R16.Y16B.Final.same_coefficient_instance