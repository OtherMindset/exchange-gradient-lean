import LongTable.P_mybooytb_mjdm6p
import LongTable.P_myb5v7uu_m61s2n
import LongTable.P_mybihdys_3n99sy

/-!
Exchange gradient, Y16A file 3 of 3. The gradient coefficient from box determinants for the BARE Coulomb interaction
`4π/q²`, with no screening at any stage. Orbitals are expanded in all plane waves of a periodic cube; the term with
`q = 0` carries an arbitrary number `c` (`c = 0`: neutralising background), and nothing depends on `c`.
(i) `box_coefficients`; (ii) `response_bare`; (iii) `gradient_coefficient`; and `screening_uniform`: in each box
the screened coefficient is within `C m^(1/4)` of the bare one, `C` independent of the box.
Every definition used in the statements is written out here; the imports serve the proofs. `Pi1` is the integral of
Eq. (4) and `I` the closed form of Eq. (3) of arXiv:1506.08342v2 as transcribed in mybk61ol-cbirjj (times `π³`).
Units: `ħ = m_e = e² = k_F = 1`.
Not covered: `k > 1/2`; boxes whose side is not a multiple of the wavelength.
-/
open Filter Topology Real MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
namespace R16.Y16A.Reader

/-! ### The box -/
/-- Momentum space, third component along the wave vector. -/
abbrev P := (ℝ × ℝ) × ℝ
/-- Labels of the plane waves of a periodic cube: all of them. -/
abbrev Z := ℤ × ℤ × ℤ
/-- `|p|²`. -/
def nsq (p : P) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
/-- The momentum `2π a/L`. -/
def pt (L : ℝ) (a : Z) : P := ((2 * π / L * a.1, 2 * π / L * a.2.1), 2 * π / L * a.2.2)
/-- Fourier transform of the bare Coulomb interaction, with the number `c` at `p = 0`. -/
def bare (c : ℝ) (p : P) : ℝ := if p = 0 then c else 4 * π / nsq p
/-- Fourier transform of the screened interaction. -/
def yuk (m : ℝ) (p : P) : ℝ := 4 * π / (nsq p + m ^ 2)
/-- Label of the wave vector `k = 2πM/L` of the potential. -/
def kv (M : ℕ) : Z := (0, 0, (M : ℤ))
/-- `N` orthonormal orbitals with finite kinetic energy; `φ i a` is the coefficient of the plane wave `a`. -/
def Orbitals (L : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : Prop :=
  (∀ i, Summable (fun a => ‖φ i a‖ ^ 2) ∧ Summable fun a => nsq (pt L a) / 2 * ‖φ i a‖ ^ 2) ∧
  ∀ i j, ∑' a, conj (φ i a) * φ j a = if i = j then 1 else 0
/-- Expectation of `p²/2 + ε · 2cos(k z)` in the determinant of these orbitals. -/
def Energy (L : ℝ) (M : ℕ) (ε : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : ℝ :=
  ∑ i, ∑' a, (nsq (pt L a) / 2 * ‖φ i a‖ ^ 2 + ε * (2 * (conj (φ i a) * φ i (a + kv M)).re))
/-- Number of plane waves with `|p| < 1`: the number of electrons per spin. -/
def Ne (L : ℝ) : ℕ := Nat.card {a : Z // nsq (pt L a) < 1}
/-- A determinant of lowest energy among all determinants of `Ne L` orbitals. -/
def Ground (L : ℝ) (M : ℕ) (ε : ℝ) (φ : Fin (Ne L) → Z → ℂ) : Prop :=
  Orbitals L φ ∧ ∀ φ' : Fin (Ne L) → Z → ℂ, Orbitals L φ' → Energy L M ε φ ≤ Energy L M ε φ'
/-- One-body density matrix for one spin. -/
def dm {N : ℕ} (φ : Fin N → Z → ℂ) (a b : Z) : ℂ := ∑ i, φ i a * conj (φ i b)
/-- A term of the exchange energy for the interaction `w`, at `(a, b, c)`; the fourth label is `b - a + c`. -/
def ExTerm (L : ℝ) (w : P → ℝ) (γ : Z → Z → ℂ) (p : Z × Z × Z) : ℂ :=
  (w (pt L p.1 - pt L p.2.2) : ℂ) * (γ p.1 p.2.1 * conj (γ p.2.2 (p.2.1 - p.1 + p.2.2)))
/-- Exchange energy per volume of the determinant with density matrix `γ` for each of two spins. -/
def Ex (L : ℝ) (w : P → ℝ) (γ : Z → Z → ℂ) : ℝ := -(1 / L ^ 3) ^ 2 * (∑' p, ExTerm L w γ p).re
/-- The density of that determinant has the term `2 rho cos(k z)`. -/
def rho (L : ℝ) (M : ℕ) (γ : Z → Z → ℂ) : ℂ := 2 / (L : ℂ) ^ 3 * ∑' a, γ a (a + kv M)
/-- For every choice of lowest determinants the exchange energy per volume changes by `E ε² + o(ε²)`, and
the density amplitude `rho` is `D ε + o(ε)`. -/
def Expands (L : ℝ) (M : ℕ) (w : P → ℝ) (E D : ℝ) : Prop :=
  ∀ φ : ℝ → Fin (Ne L) → Z → ℂ, (∀ ε, Ground L M ε (φ ε)) →
    Tendsto (fun ε => (Ex L w (dm (φ ε)) - Ex L w (dm (φ 0))) / ε ^ 2) (𝓝[≠] 0) (𝓝 E) ∧
    Tendsto (fun ε : ℝ => rho L M (dm (φ ε)) / ε) (𝓝[≠] 0) (𝓝 (D : ℂ))
/-- `X1`, `X0` are the infinite-volume responses at wave number `k`: the coefficients `E j`, `D j` of the box of
side `2πj/k` exist and tend to `X1`, `X0` as `j → ∞`. -/
def Response (k : ℝ) (w : P → ℝ) (X1 X0 : ℝ) : Prop := ∃ E D : ℕ → ℝ,
  (∀ j : ℕ, 0 < j → Expands (2 * π * j / k) j w (E j) (D j)) ∧ Tendsto E atTop (𝓝 X1) ∧ Tendsto D atTop (𝓝 X0)

/-! ### The integral of Eq. (4) and the closed form -/
/-- Occupation. -/
def n (p : P) : ℝ := if nsq p < 1 then 1 else 0
def en (p : P) : ℝ := nsq p / 2
def up (k : ℝ) (p : P) : P := (p.1, p.2 + k)
def Ig (k : ℝ) (w : ℂ) (p p' : P) : ℂ :=
  ((4 * π / nsq (p - p') * ((n p - n (up k p)) * (n p' - n (up k p'))) : ℝ) : ℂ) / (w + en p - en (up k p))
    * (1 / (w + en p - en (up k p)) - 1 / (w + en p' - en (up k p')))
/-- The first-order exchange response, bare interaction, at complex frequency `w`. -/
def Pi1 (k : ℝ) (w : ℂ) : ℂ := 2 * ∫ p : P, ∫ p' : P, 1 / ((2 * π) ^ 3 * (2 * π) ^ 3) * Ig k w p p'
def l (k : ℝ) : ℝ := log ((1 + k / 2) / (1 - k / 2))
/-- The closed form. -/
def I (k : ℝ) : ℝ := 1 / (2 * k ^ 2) * ((1 + k / 2) * l k ^ 2 * ((1 - k / 2) * l k / 3 + (1 + k / 2))
  + ∫ x in (1 - k / 2) ^ 2..(1 + k / 2) ^ 2, log (x / (1 - k / 2) ^ 2) / (x - (1 - k / 2) ^ 2)
      * ((1 - k / 2) * (1 + k / 2) / 2 * log (x / (1 + k / 2) ^ 2) - k))

/-! ### The gradient functional on a cosine wave -/
/-- Local Fermi wave number. -/
def kF (n : ℝ) : ℝ := (3 * π ^ 2 * n) ^ (1 / 3 : ℝ)
/-- Exchange energy density of the uniform gas. -/
def ex (n : ℝ) : ℝ := -(3 / (4 * π)) * kF n * n
/-- Reduced gradient of a density `n` with derivative `g`. -/
def s (n g : ℝ) : ℝ := |g| / (2 * kF n * n)
/-- A cosine wave of amplitude `a` on the density with `k_F = 1`. -/
def wave (k a x : ℝ) : ℝ := 1 / (3 * π ^ 2) + a * cos (k * x)
/-- Energy per volume of `∫ ex(n) (1 + μ s²)` on the wave. -/
def EG (μ k a : ℝ) : ℝ := k / (2 * π) * ∫ x in (0:ℝ)..(2 * π / k),
  ex (wave k a x) * (1 + μ * s (wave k a x) (deriv (wave k a) x) ^ 2)

/-! ### Proofs -/
variable {L : ℝ} {M : ℕ}
lemma I_eq : I = R14.E14D.Bare.I := rfl
lemma EG_eq : EG = R12.E12C.Grad.EG := rfl
lemma Pi1_eq (k : ℝ) (w : ℂ) : Pi1 k w = R14.E14D.Bare.Pi1 k 0 w := by
  have : ∀ p : P, 4 * π / nsq p = R14.E14D.Bare.v 0 p := fun p => by
    unfold R14.E14D.Bare.v; rw [zero_pow two_ne_zero, add_zero]; rfl
  unfold Pi1 Ig; simp_rw [this]; rfl
/-- The two coefficients as finite sums. -/
def Eb (B : Finset Z) (L m : ℝ) (M : ℕ) : ℝ := 2 * ∑ p ∈ B, ∑ p' ∈ B, (1 / L ^ 3) ^ 2 *
  (R11.E11.Final.Ig (2 * π * ((M:ℤ):ℝ) / L) m 0 (R12.E12C.Box.pt L p) (R12.E12C.Box.pt L p')).re
def Db (B : Finset Z) (L : ℝ) (M : ℕ) : ℝ := 2 * ∑ p ∈ B, 1 / L ^ 3 *
  ((R11.E11.Final.n (R12.E12C.Box.pt L p) - R11.E11.Final.n (R11.E11.Final.up (2 * π * ((M:ℤ):ℝ) / L) (R12.E12C.Box.pt L p)))
    / (R11.E11.Final.en (R12.E12C.Box.pt L p) - R11.E11.Final.en (R11.E11.Final.up (2 * π * ((M:ℤ):ℝ) / L) (R12.E12C.Box.pt L p))))
lemma expands_core (L0 : 0 < L) (M0 : 0 < M) {w : P → ℝ} {m V c : ℝ} (hV : ∀ a, |R12.E12C.Box.vz L m a| ≤ V)
    (hw : ∀ a, w (pt L a) = Box.vc L m c a) {B : Finset Z} (hB : R12.E12C.Reader.Big B L M) :
    Expands L M w (Eb B L m M) (Db B L M) := fun φ h => by
  have t := Box.complete_any L0 M0 hV c hB (R13.E13B.Lat.card_Sf L0) h
  refine ⟨t.1.congr fun ε => ?_, t.2⟩
  have e : ∀ γ : Z → Z → ℂ, ExTerm L w γ = R13.E13B.Orb.qt (Box.vc L m c) γ := fun γ => funext fun p => by
    unfold ExTerm R13.E13B.Orb.qt
    rw [← hw]; congr 3; exact R12.E12C.Box.pt_sub _ _
  unfold Ex; rw [e, e]; rfl
lemma expands_bare (L0 : 0 < L) (M0 : 0 < M) (c : ℝ) {B : Finset Z} (hB : R12.E12C.Reader.Big B L M) :
    Expands L M (bare c) (Eb B L 0 M) (Db B L M) := by
  have p := pi_pos
  have q : 2 * π / L ≠ 0 := by positivity
  refine expands_core L0 M0 (c := c) (Box.vz_bd0 L0) (fun a => ?_) hB
  have z : R12.E12C.Box.vz L 0 a = 4 * π / nsq (pt L a) := by
    unfold R12.E12C.Box.vz R11.E11.Final.v; rw [zero_pow two_ne_zero, add_zero]; rfl
  unfold Box.vc bare
  rw [z]
  by_cases h : a = 0
  · subst h
    have : pt L 0 = 0 := by unfold pt; ext <;> simp
    rw [ite_eq_left this, ite_eq_left rfl, this]; unfold nsq; simp
  · rw [ite_eq_right h, add_zero, ite_eq_right fun x => h ?_]
    have x1 := congrArg (fun p : P => p.1.1) x
    have x2 := congrArg (fun p : P => p.1.2) x
    have x3 := congrArg (fun p : P => p.2) x
    simp only [pt, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, q, false_or, Int.cast_eq_zero] at x1 x2 x3
    exact Prod.ext x1 (Prod.ext x2 x3)
lemma expands_yuk (L0 : 0 < L) (M0 : 0 < M) {m : ℝ} (m0 : 0 < m) {B : Finset Z} (hB : R12.E12C.Reader.Big B L M) :
    Expands L M (yuk m) (Eb B L m M) (Db B L M) :=
  expands_core L0 M0 (c := 0) (R13.E13B.Lat.vz_bd m0) (fun a => by unfold Box.vc; rw [ite_self, add_zero]; rfl) hB
/-- Determinants of lowest energy exist. -/
theorem ground_exists (L0 : 0 < L) (M : ℕ) (ε : ℝ) : ∃ φ, Ground L M ε φ := R13.E13B.Reader.ground_exists L0 M ε
lemma expands_uniq (L0 : 0 < L) {w : P → ℝ} {E D E' D' : ℝ} (h : Expands L M w E D) (h' : Expands L M w E' D') :
    E = E' ∧ D = D' := by
  choose φ hφ using ground_exists L0 M
  exact ⟨tendsto_nhds_unique (h φ hφ).1 (h' φ hφ).1,
    Complex.ofReal_injective (tendsto_nhds_unique (h φ hφ).2 (h' φ hφ).2)⟩

/-- **(i) In each box the two coefficients exist for the bare interaction, and do not depend on the value `c`
given to it at zero momentum transfer.** -/
theorem box_coefficients (L0 : 0 < L) (M0 : 0 < M) :
    ∃ E D : ℝ, ∀ c E' D' : ℝ, Expands L M (bare c) E' D' ↔ E' = E ∧ D' = D := by
  obtain ⟨B, hB⟩ := R12.E12C.Reader.big_exists M L0
  refine ⟨_, _, fun c E' D' => ⟨fun h => expands_uniq L0 h (expands_bare L0 M0 c hB), ?_⟩⟩
  rintro ⟨rfl, rfl⟩; exact expands_bare L0 M0 c hB

lemma pos {k : ℝ} (k0 : 0 < k) {j : ℕ} (j0 : 0 < j) : 0 < 2 * π * j / k := by
  have : (0:ℝ) < j := Nat.cast_pos.2 j0
  have := pi_pos; positivity
/-- **Removing the screening is uniform in the size of the box.** -/
theorem screening_uniform {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) : ∃ C : ℝ, ∀ m : ℝ, 0 < m → ∀ j : ℕ, 0 < j →
    ∀ c E D E' D' : ℝ, Expands (2 * π * j / k) j (yuk m) E D → Expands (2 * π * j / k) j (bare c) E' D' →
      |E' - E| ≤ C * m ^ (1 / 4 : ℝ) ∧ D' = D := by
  refine ⟨Unif.Cu k, fun m m0 j j0 c E D E' D' h h' => ?_⟩
  obtain ⟨B, hB⟩ := R12.E12C.Reader.big_exists j (pos k0 j0)
  obtain ⟨rfl, rfl⟩ := expands_uniq (pos k0 j0) h (expands_yuk (pos k0 j0) j0 m0 hB)
  obtain ⟨rfl, rfl⟩ := expands_uniq (pos k0 j0) h' (expands_bare (pos k0 j0) j0 c hB)
  exact ⟨Unif.uniform k0 k1 m0 j0 hB, rfl⟩

lemma response_val {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (c : ℝ) :
    Response k (bare c) (I k / π ^ 3) (R12.E12C.Grad.Pi0 k) := by
  have ex : ∀ j : ℕ, ∃ B, 0 < j → R12.E12C.Reader.Big B (2 * π * j / k) j := fun j => by
    by_cases j0 : 0 < j
    · exact (R12.E12C.Reader.big_exists j (pos k0 j0)).imp fun B h _ => h
    · exact ⟨∅, fun h => absurd h j0⟩
  choose B hB using ex
  exact ⟨_, _, fun j j0 => expands_bare (pos k0 j0) j0 c (hB j j0), Unif.bare_energy_limit k0 k1 hB,
    R12.E12C.Limit.density_limit k0 k1 hB⟩
lemma response_uniq {k : ℝ} (k0 : 0 < k) {w : P → ℝ} {a b a' b' : ℝ} (h : Response k w a b) (h' : Response k w a' b') :
    a = a' ∧ b = b' := by
  obtain ⟨E, D, x, y, z⟩ := h
  obtain ⟨E', D', x', y', z'⟩ := h'
  have q : ∀ᶠ j in atTop, E' j = E j ∧ D' j = D j := by
    filter_upwards [eventually_gt_atTop 0] with j j0 using expands_uniq (pos k0 j0) (x' j j0) (x j j0)
  exact ⟨tendsto_nhds_unique y (y'.congr' (q.mono fun _ h => h.1)),
    tendsto_nhds_unique z (z'.congr' (q.mono fun _ h => h.2))⟩

/-- **(ii) The infinite-volume response of the box determinants with the bare interaction.** It exists, it is the
static value of the integral of Eq. (4) without screening, and that value is the closed form `I k / π³`. -/
theorem response_bare {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    (∀ c a b : ℝ, Response k (bare c) a b ↔
      a = I k / π ^ 3 ∧ b = -((1 / 2 + (1 - k ^ 2 / 4) / (2 * k) * log ((2 + k) / (2 - k))) / π ^ 2)) ∧
    Tendsto (Pi1 k) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 ((I k / π ^ 3 : ℝ) : ℂ)) := by
  constructor
  · intro c a b
    have r := response_val k0 k1 c
    rw [R12.E12C.Grad.Pi0_eq k0 k1] at r
    exact ⟨fun h => response_uniq k0 h r, fun h => by rw [h.1, h.2]; exact r⟩
  · have p : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_pos.ne'
    have t := (R14.E14D.Bare.bare_closed k0 k1).const_mul (1 / (π : ℂ) ^ 3)
    have e : (1 / (π : ℂ) ^ 3) * (R14.E14D.Bare.I k : ℂ) = ((I k / π ^ 3 : ℝ) : ℂ) := by rw [I_eq]; push_cast; ring
    rw [e] at t
    refine t.congr fun w => ?_
    rw [Pi1_eq]; field_simp

lemma kernel {k X1 X0 c : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (h : Response k (bare c) X1 X0) :
    X1 / X0 ^ 2 = π * (I k / R12.E12C.Grad.fL k ^ 2) := by
  obtain ⟨rfl, rfl⟩ := response_uniq k0 h (response_val k0 k1 c)
  rw [R12.E12C.Grad.Pi0_eq k0 k1]
  have := pi_pos
  rw [neg_sq, div_pow, div_div_eq_mul_div]; field_simp
lemma I_lim : Tendsto I (𝓝[>] 0) (𝓝 (-1)) ∧ Tendsto (fun k => (I k + 1) / k ^ 2) (𝓝[>] 0) (𝓝 (1 / 36)) := by
  have ev : ∀ᶠ k in 𝓝[>] (0:ℝ), R14.E14D.Bare.resp0 k = I k := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1 / 2)] with k hk using R14.E14D.Bare.resp0_eq hk.1 hk.2.le
  exact ⟨R14.E14D.Bare.bare_coefficient.1.congr' ev,
    R14.E14D.Bare.bare_coefficient.2.congr' (ev.mono fun k h => by rw [h])⟩
lemma coeff : Tendsto (fun k => -(8 / 9) * ((I k / R12.E12C.Grad.fL k ^ 2 + 1) / k ^ 2)) (𝓝[>] 0) (𝓝 (10 / 81)) := by
  have f1 := R12.E12C.Grad.f_one
  have f2 := R12.E12C.Grad.f_tend
  have g : Tendsto (fun k : ℝ => (1 / R12.E12C.Grad.fL k ^ 2 - 1) / k ^ 2) (𝓝[>] 0) (𝓝 (1 / 6)) := by
    have := ((f2.mul (f1.add_const 1)).neg).div (f1.pow 2) (by norm_num)
    norm_num at this
    refine this.congr' ?_
    filter_upwards [f1.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num), self_mem_nhdsWithin] with k hk (k0 : 0 < k)
    have : R12.E12C.Grad.fL k ≠ 0 := by linarith
    simp only [Pi.div_apply]
    field_simp; ring
  have t := (I_lim.2.add (I_lim.1.mul g)).const_mul (-(8 / 9))
  norm_num at t
  refine t.congr fun k => ?_
  ring

/-- **(iii) The gradient coefficient with no regulator.** `X1 k`, `X0 k` are the infinite-volume responses for the
bare interaction. The exchange kernel `X1/X0²` tends to `-π` as `k → 0` (the local value). If for each `k` the
functional `∫ ex(n)(1 + ν s²)` with `ν = ν k` has on a cosine wave the second-order energy of the determinants, a
quarter of the kernel times the squared density amplitude, then `ν k → 10/81`. The same holds when `ν` is
defined by the equation of `R12.E12C.Reader.gradient_coefficient`. -/
theorem gradient_coefficient (c : ℝ) (X1 X0 : ℝ → ℝ)
    (hX : ∀ k, 0 < k → k ≤ 1 / 2 → Response k (bare c) (X1 k) (X0 k)) :
    Tendsto (fun k => X1 k / X0 k ^ 2) (𝓝[>] 0) (𝓝 (-π)) ∧
    (∀ ν : ℝ → ℝ, (∀ k, 0 < k → k ≤ 1 / 2 →
      Tendsto (fun a => (EG (ν k) k a - EG (ν k) k 0) / a ^ 2) (𝓝[≠] 0) (𝓝 (X1 k / X0 k ^ 2 / 4))) →
      Tendsto ν (𝓝[>] 0) (𝓝 (10 / 81))) ∧
    (∀ ν : ℝ → ℝ, (∀ k, 0 < k → k ≤ 1 / 2 →
      -(π / 4) * (1 + 9 / 8 * ν k * k ^ 2) - -(π / 4) = (X1 k / X0 k ^ 2 - -π) / 4) →
      Tendsto ν (𝓝[>] 0) (𝓝 (10 / 81))) := by
  have sm : ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k ∧ k < 1 / 2 := Ioo_mem_nhdsGT (by norm_num)
  have p := pi_pos
  have main : ∀ ν : ℝ → ℝ, (∀ k, 0 < k → k ≤ 1 / 2 →
      -(π / 4) * (1 + 9 / 8 * ν k * k ^ 2) - -(π / 4) = (X1 k / X0 k ^ 2 - -π) / 4) →
      Tendsto ν (𝓝[>] 0) (𝓝 (10 / 81)) := fun ν hν => by
    refine coeff.congr' ?_
    filter_upwards [sm] with k hk
    have h := hν k hk.1 hk.2.le
    rw [kernel hk.1 hk.2.le (hX k hk.1 hk.2.le)] at h
    set q := I k / R12.E12C.Grad.fL k ^ 2
    have h' : q + 1 = -(9 / 8) * ν k * k ^ 2 := by
      have : π * (q + 1 + 9 / 8 * ν k * k ^ 2) = 0 := by linear_combination -4 * h
      have := (mul_eq_zero.1 this).resolve_left p.ne'
      linarith
    have k0 := hk.1
    rw [h']; field_simp
  refine ⟨?_, fun ν hν => main ν fun k k0 k1 => ?_, main⟩
  · have t := (I_lim.1.div (R12.E12C.Grad.f_one.pow 2) (by norm_num)).const_mul π
    rw [one_pow, div_one, mul_neg_one] at t
    refine t.congr' ?_
    filter_upwards [sm] with k hk using (kernel hk.1 hk.2.le (hX k hk.1 hk.2.le)).symm
  · have := tendsto_nhds_unique (hν k k0 k1) (R12.E12C.Grad.gradient_second (ν k) k0)
    linarith

/-! ### Witnesses -/
theorem box_coefficients_nonvacuous : ∃ (L : ℝ) (M : ℕ), 0 < L ∧ 0 < M := ⟨1, 1, one_pos, one_pos⟩
theorem ground_exists_nonvacuous : ∃ (L : ℝ) (_ : ℕ) (_ : ℝ), 0 < L := ⟨1, 0, 0, one_pos⟩
theorem screening_uniform_nonvacuous : ∃ k : ℝ, 0 < k ∧ k ≤ 1 / 2 := ⟨1 / 2, by norm_num, le_rfl⟩
theorem response_bare_nonvacuous : ∃ k : ℝ, 0 < k ∧ k ≤ 1 / 2 := ⟨1 / 2, by norm_num, le_rfl⟩
theorem gradient_coefficient_nonvacuous : ∃ (c : ℝ) (X1 X0 : ℝ → ℝ),
    ∀ k, 0 < k → k ≤ 1 / 2 → Response k (bare c) (X1 k) (X0 k) := ⟨0, _, _, fun _ a b => response_val a b 0⟩

/-- Side `2π`, `k = 1`: one electron per spin, in the orbital `1 - 4ε cos z + …`; by hand the energy coefficient is
`-2/π⁵` (twice that of screening `m = 1`, since `4π/1 = 2 · 4π/(1+1)`) and the density coefficient `-1/π³`. -/
theorem box_coefficients_instance :
    Expands (2 * π) 1 (bare 0) (-(2 / π ^ 5)) (-(1 / π ^ 3)) ∧ Expands (2 * π) 1 (bare 7) (-(2 / π ^ 5)) (-(1 / π ^ 3)) := by
  have p := pi_pos
  have q : 2 * π / (2 * π) = 1 := div_self (by positivity)
  let B : Finset Z := {(0, 0, 0), (0, 0, 1), (0, 0, -1)}
  have hB : R12.E12C.Reader.Big B (2 * π) 1 := by
    rintro ⟨x, y, z⟩ h
    unfold R12.E12C.Reader.nsq R12.E12C.Reader.pt at h
    simp only [q, one_mul] at h
    have h' : x ^ 2 + y ^ 2 + z ^ 2 < 1 := by exact_mod_cast h
    have x0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have y0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have z0 : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst x0 y0 z0
    simp [B]
  have ne1 : ((0, 0, 0) : Z) ∉ ({(0, 0, 1), (0, 0, -1)} : Finset Z) := by decide
  have ne2 : ((0, 0, 1) : Z) ∉ ({(0, 0, -1)} : Finset Z) := by decide
  have sm : ∀ f : Z → ℝ, ∑ x ∈ B, f x = f (0, 0, 0) + (f (0, 0, 1) + f (0, 0, -1)) := fun f => by
    simp only [B]; rw [Finset.sum_insert ne1, Finset.sum_insert ne2, Finset.sum_singleton]
  have h := expands_bare (L := 2 * π) (by positivity) one_pos 0 hB
  have e1 : Eb B (2 * π) 0 1 = -(2 / π ^ 5) := by
    unfold Eb
    simp_rw [sm, R12.E12C.Box.Ig_val, Complex.ofReal_re]
    simp only [R12.E12C.Box.fz, R12.E12C.Box.dz, R12.E12C.Box.oz, R12.E12C.Box.ez, R12.E12C.Box.vz, R12.E12C.Box.sh,
      R12.E12C.Box.pt, R11.E11.Final.n, R11.E11.Final.en, R11.E11.Final.nsq, R11.E11.Final.v, q]
    norm_num
    field_simp
    norm_num
  have e2 : Db B (2 * π) 1 = -(1 / π ^ 3) := by
    unfold Db
    simp_rw [sm, R12.E12C.Box.pt_up]
    simp only [R12.E12C.Box.sh, R12.E12C.Box.pt, R11.E11.Final.n, R11.E11.Final.en, R11.E11.Final.nsq, q]
    norm_num
    field_simp
    norm_num
  rw [e1, e2] at h
  obtain ⟨E, D, k⟩ := box_coefficients (L := 2 * π) (M := 1) (by positivity) one_pos
  exact ⟨h, (k 7 _ _).2 ((k 0 _ _).1 h)⟩

/-- In the box of side `4π`, `k = 1/2`, the screened coefficients tend to the bare one as `m → 0+`. -/
theorem screening_uniform_instance : ∃ (E : ℝ → ℝ) (E0 D : ℝ),
    (∀ m, 0 < m → Expands (2 * π * (1:ℕ) / (1 / 2)) 1 (yuk m) (E m) D) ∧
    Expands (2 * π * (1:ℕ) / (1 / 2)) 1 (bare 0) E0 D ∧ Tendsto E (𝓝[>] 0) (𝓝 E0) := by
  obtain ⟨C, h⟩ := screening_uniform (k := 1 / 2) (by norm_num) le_rfl
  have L0 := pos (k := 1 / 2) (by norm_num) one_pos
  obtain ⟨B, hB⟩ := R12.E12C.Reader.big_exists 1 L0
  refine ⟨_, _, _, fun m m0 => expands_yuk L0 one_pos m0 hB, expands_bare L0 one_pos 0 hB, ?_⟩
  have s : Tendsto (fun m : ℝ => C * m ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun m : ℝ => C * m ^ (1 / 4 : ℝ) := continuous_const.mul (Real.continuous_rpow_const (by norm_num))
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [zero_rpow (by norm_num), mul_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ s
  filter_upwards [self_mem_nhdsWithin] with m m0
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact (h m m0 1 one_pos 0 _ _ _ _ (expands_yuk L0 one_pos m0 hB) (expands_bare L0 one_pos 0 hB)).1

/-- At `k = 1/2` the bare response is `x/π³` with `x` within `1/240` of `-143/144`; the density response is Lindhard's. -/
theorem response_bare_instance : ∃ x : ℝ, |x + 143 / 144| ≤ 1 / 240 ∧
    Response (1 / 2) (bare 0) (x / π ^ 3) (-((1 / 2 + 15 / 16 * log (5 / 3)) / π ^ 2)) := by
  have h := R4.E4L.Final.eq3_rate (k := 1 / 2) (by norm_num) le_rfl
  rw [← R14.E14D.Bare.I_eq, ← I_eq] at h
  refine ⟨I (1 / 2), ?_, ((response_bare (by norm_num) le_rfl).1 0 _ _).2 ⟨rfl, by norm_num⟩⟩
  norm_num at h ⊢
  convert h using 2
  ring

/-- There is such a coefficient `ν`, and it tends to `10/81`. -/
theorem gradient_coefficient_instance : ∃ ν X1 X0 : ℝ → ℝ,
    (∀ k, 0 < k → k ≤ 1 / 2 → Response k (bare 0) (X1 k) (X0 k) ∧
      Tendsto (fun a => (EG (ν k) k a - EG (ν k) k 0) / a ^ 2) (𝓝[≠] 0) (𝓝 (X1 k / X0 k ^ 2 / 4))) ∧
    Tendsto ν (𝓝[>] 0) (𝓝 (10 / 81)) := by
  let X1 : ℝ → ℝ := fun k => I k / π ^ 3
  let ν : ℝ → ℝ := fun k => -(8 / (9 * π)) * ((X1 k / R12.E12C.Grad.Pi0 k ^ 2 + π) / k ^ 2)
  have a : ∀ k, 0 < k → k ≤ 1 / 2 →
      Tendsto (fun a => (EG (ν k) k a - EG (ν k) k 0) / a ^ 2) (𝓝[≠] 0) (𝓝 (X1 k / R12.E12C.Grad.Pi0 k ^ 2 / 4)) := by
    intro k k0 _
    have t := R12.E12C.Grad.gradient_second (ν k) k0
    have p := pi_pos
    have e : -(π / 4) * (1 + 9 / 8 * ν k * k ^ 2) = X1 k / R12.E12C.Grad.Pi0 k ^ 2 / 4 := by
      simp only [ν]
      generalize X1 k / R12.E12C.Grad.Pi0 k ^ 2 = y
      field_simp; ring
    rw [e] at t; exact t
  exact ⟨ν, X1, _, fun k k0 k1 => ⟨response_val k0 k1 0, a k k0 k1⟩,
    (gradient_coefficient 0 X1 _ fun k k0 k1 => response_val k0 k1 0).2.1 ν a⟩
end R16.Y16A.Reader
end

#print axioms R16.Y16A.Reader.box_coefficients
#print axioms R16.Y16A.Reader.screening_uniform
#print axioms R16.Y16A.Reader.response_bare
#print axioms R16.Y16A.Reader.gradient_coefficient
#print axioms R16.Y16A.Reader.box_coefficients_instance
#print axioms R16.Y16A.Reader.response_bare_instance
#print axioms R16.Y16A.Reader.gradient_coefficient_instance