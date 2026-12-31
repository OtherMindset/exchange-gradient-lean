import LongTable.P_mybq1wjo_bh39jw
import LongTable.P_myborkd4_7agp1l
import LongTable.P_mybobmjk_vfdj6m
import LongTable.P_mybkqbxl_pnq9uj

/-!
Exchange gradient, Z17A file 4 of 4. From box determinants to the gradient coefficient for a general regulator:
interaction `4π g(|p|²/m²)/|p|²`, with any number `c` at `p = 0`; nothing depends on `c`.
`box_coefficients`: `g` bounded on `[0,∞)`. `response_general`: `g` also continuous on `[0,∞)`, the point `0`
included; the infinite-volume response is the static limit of the integral of Eq. (4) of arXiv:1506.08342v2 with this
interaction (`Pi1`, as in mybobmjk-vfdj6m). `gradient_coefficient`: `g` also in the class `Regulator` of mybkmwm0-txx7vy.
Every definition used in the statements is written out here; the imports serve the proofs.
Units: `ħ = m_e = e² = k_F = 1`. Not covered: `k > 1/2`; discontinuous `g` (a sharp cut-off).
-/
open Filter Topology Real MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
namespace R17.Z17A.Reader

/-! ### The box -/
/-- Momentum space, third component along the wave vector. -/
abbrev P := (ℝ × ℝ) × ℝ
/-- Labels of the plane waves of a periodic cube: all of them. -/
abbrev Z := ℤ × ℤ × ℤ
/-- `|p|²`. -/
def nsq (p : P) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
/-- The momentum `2π a/L`. -/
def pt (L : ℝ) (a : Z) : P := ((2 * π / L * a.1, 2 * π / L * a.2.1), 2 * π / L * a.2.2)
/-- The interaction `4π g(|p|²/m²)/|p|²`, with the number `c` at `p = 0`. -/
def wg (g : ℝ → ℝ) (m c : ℝ) (p : P) : ℝ := if p = 0 then c else 4 * π * g (nsq p / m ^ 2) / nsq p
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

/-! ### The integral of Eq. (4) and its static value -/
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

/-! ### Regulators and limit points -/
/-- Measurable, bounded, tending to `1` at infinity and slowly varying there. -/
def Regulator (g : ℝ → ℝ) : Prop :=
  Measurable g ∧ (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ Tendsto g atTop (𝓝 1) ∧
    ∀ ε > (0 : ℝ), ∃ S > (0 : ℝ), ∀ s s' : ℝ, S ≤ s → s ≤ s' → |g s' - g s| ≤ ε * (s' / s - 1)
/-- The local term. -/
def loc (g : ℝ → ℝ) (m : ℝ) : ℝ := -(1 / 4) * ∫ y in (0 : ℝ)..4, g (y / m ^ 2)
def Phi (g : ℝ → ℝ) (c : ℝ) : ℝ :=
  1 / 36 + 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - g (c ^ 2 * t ^ 2))
/-- `x` is a limit point of `ν` at the origin from the quadrant `k > 0`, `m > 0`. -/
def LimitPoint (ν : ℝ → ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k m : ℝ, 0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧ |ν k m - x| < ε

/-! ### Proofs -/
variable {L : ℝ} {M : ℕ} {g : ℝ → ℝ}
lemma wg_even (m c : ℝ) (a : Z) : wg g m c (pt L (-a)) = wg g m c (pt L a) := by
  have e : pt L (-a) = -pt L a := by unfold pt; ext <;> simp
  have n : nsq (-pt L a) = nsq (pt L a) := by unfold nsq; simp
  unfold wg; rw [e, n]; simp only [neg_eq_zero]
lemma pt_ne (L0 : 0 < L) {a : Z} (h : a ≠ 0) : pt L a ≠ 0 := fun x => h (by
  have p := pi_pos
  have q : 2 * π / L ≠ 0 := by positivity
  have x1 := congrArg (fun p : P => p.1.1) x
  have x2 := congrArg (fun p : P => p.1.2) x
  have x3 := congrArg (fun p : P => p.2) x
  simp only [pt, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, q, false_or, Int.cast_eq_zero] at x1 x2 x3
  exact Prod.ext x1 (Prod.ext x2 x3))
/-- The energy coefficient as a finite sum. -/
def Eb (B : Finset Z) (L : ℝ) (g : ℝ → ℝ) (m c : ℝ) (M : ℕ) : ℝ := Lat.FS B L (fun a => wg g m c (pt L a)) M
abbrev Db := R16.Y16A.Reader.Db
lemma expands_val (L0 : 0 < L) (M0 : 0 < M) (gB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) (m c : ℝ) {B : Finset Z}
    (hB : R12.E12C.Reader.Big B L M) : Expands L M (wg g m c) (Eb B L g m c M) (Db B L M) := fun φ h => by
  obtain ⟨V, hV⟩ := Lim.wg_bd L0 gB m c
  have t := Lat.complete (v := fun a => wg g m c (pt L a)) (wg_even m c) hV L0 M0 hB (R13.E13B.Lat.card_Sf L0) h
  have d := (R16.Y16A.Reader.expands_bare L0 M0 0 hB φ h).2
  refine ⟨t.congr fun ε => ?_, d⟩
  have e : ∀ γ : Z → Z → ℂ, ExTerm L (wg g m c) γ = R13.E13B.Orb.qt (fun a => wg g m c (pt L a)) γ := fun γ => funext fun p => by
    unfold ExTerm R13.E13B.Orb.qt
    congr 3; exact R12.E12C.Box.pt_sub _ _
  unfold Ex; rw [e, e]; rfl
lemma Eb_c (L0 : 0 < L) (B : Finset Z) (m c c' : ℝ) : Eb B L g m c M = Eb B L g m c' M := by
  unfold Eb Lat.FS
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · subst h; ring
  · have : wg g m c (pt L (x - y)) = wg g m c' (pt L (x - y)) := by
      unfold wg; rw [ite_eq_right (pt_ne L0 (sub_ne_zero.2 h)), ite_eq_right (pt_ne L0 (sub_ne_zero.2 h))]
    simp only [this]
lemma expands_uniq (L0 : 0 < L) {w : P → ℝ} {E D E' D' : ℝ} (h : Expands L M w E D) (h' : Expands L M w E' D') :
    E = E' ∧ D = D' := R16.Y16A.Reader.expands_uniq L0 h h'

/-- **(i) In each box the two coefficients exist and do not depend on the value `c` at zero momentum transfer.** -/
theorem box_coefficients (gB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) (L0 : 0 < L) (M0 : 0 < M) (m : ℝ) :
    ∃ E D : ℝ, ∀ c E' D' : ℝ, Expands L M (wg g m c) E' D' ↔ E' = E ∧ D' = D := by
  obtain ⟨B, hB⟩ := R12.E12C.Reader.big_exists M L0
  refine ⟨Eb B L g m 0 M, Db B L M, fun c E' D' => ⟨fun h => ?_, ?_⟩⟩
  · rw [Eb_c L0 B m 0 c]; exact expands_uniq L0 h (expands_val L0 M0 gB m c hB)
  · rintro ⟨rfl, rfl⟩; rw [Eb_c L0 B m 0 c]; exact expands_val L0 M0 gB m c hB

lemma response_val (gc : ContinuousOn g (Set.Ici 0)) (gB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) {k m : ℝ}
    (k0 : 0 < k) (k1 : k ≤ 1 / 2) (c : ℝ) : Response k (wg g m c) (resp g k m / π ^ 3) (R12.E12C.Grad.Pi0 k) := by
  have ex : ∀ j : ℕ, ∃ B, 0 < j → R12.E12C.Reader.Big B (2 * π * j / k) j := fun j => by
    by_cases j0 : 0 < j
    · exact (R12.E12C.Reader.big_exists j (R16.Y16A.Reader.pos k0 j0)).imp fun B h _ => h
    · exact ⟨∅, fun h => absurd h j0⟩
  choose B hB using ex
  refine ⟨_, _, fun j j0 => expands_val (R16.Y16A.Reader.pos k0 j0) j0 gB m c (hB j j0), ?_,
    R12.E12C.Limit.density_limit k0 k1 hB⟩
  have hc : ContinuousOn (fun y => g (y / m ^ 2)) (Set.Icc 0 100) :=
    gc.comp (continuousOn_id.div_const _) fun y hy => div_nonneg hy.1 (sq_nonneg m)
  have t := Lim.limit k0 k1 hB hc
  have e : Lim.La k (fun y => g (y / m ^ 2)) = resp g k m :=
    intervalIntegral.integral_congr fun y _ => by
      show T k y / y * g (y / m ^ 2) = T k y * g (y / m ^ 2) / y
      ring
  rw [e] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j j0
  exact (Lim.FS_S k0 j0 (B j) fun a a0 => ite_eq_right (pt_ne (R16.Y16A.Reader.pos k0 j0) a0)).symm

/-- **(ii) The infinite-volume response for a general interaction.** It exists, does not depend on `c`, and the
exchange coefficient is the static value of the integral of Eq. (4) with this interaction, `resp g k m / π³`. -/
theorem response_general (gc : ContinuousOn g (Set.Ici 0)) (gB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) {k m : ℝ}
    (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    (∀ c a b : ℝ, Response k (wg g m c) a b ↔
      a = resp g k m / π ^ 3 ∧ b = -((1 / 2 + (1 - k ^ 2 / 4) / (2 * k) * log ((2 + k) / (2 - k))) / π ^ 2)) ∧
    ∀ κ : ℝ, 0 < κ → Tendsto (Pi1 g k m) (𝓝[{w : ℂ | 0 < w.im ∧ κ * ‖w‖ ≤ w.im}] 0)
      (𝓝 ((resp g k m / π ^ 3 : ℝ) : ℂ)) := by
  constructor
  · intro c a b
    have r := response_val gc gB (m := m) k0 k1 c
    rw [R12.E12C.Grad.Pi0_eq k0 k1] at r
    exact ⟨fun h => R16.Y16A.Reader.response_uniq k0 h r, fun h => by rw [h.1, h.2]; exact r⟩
  · intro κ κ0
    have m2 : 0 < m ^ 2 := by positivity
    set g' : ℝ → ℝ := fun s => g (max 0 s) with hg
    have cont : Continuous g' := gc.comp_continuous (continuous_const.max continuous_id) fun s => Set.mem_Ici.2 (le_max_left 0 s)
    have ge : ∀ s, 0 ≤ s → g' s = g s := fun s hs => by simp only [hg]; rw [max_eq_right hs]
    have t := R15.X15E.Static.static_limit cont.measurable
      (gB.imp fun B h s hs => by rw [ge s hs]; exact h s hs) k0 k1 m0 κ0
    have e1 : ∀ w, R15.X15E.Static.Pi1 g' k m w = Pi1 g k m w := fun w => by
      have : ∀ p : P, R15.X15E.Static.v g' m p = v g m p := fun p => by
        have : 0 ≤ nsq p / m ^ 2 := by unfold nsq; positivity
        show 4 * π * g' (nsq p / m ^ 2) / nsq p = 4 * π * g (nsq p / m ^ 2) / nsq p
        rw [ge _ this]
      unfold R15.X15E.Static.Pi1 R15.X15E.Static.Ig; simp_rw [this]; rfl
    have e2 : (∫ y in (0:ℝ)..(2 + k) ^ 2, R15.X15E.Static.T k y * g' (y / m ^ 2) / y) = resp g k m :=
      intervalIntegral.integral_congr fun y hy => by
        rw [Set.uIcc_of_le (sq_nonneg _)] at hy
        have := hy.1
        show T k y * g' (y / m ^ 2) / y = T k y * g (y / m ^ 2) / y
        rw [ge _ (by positivity)]
    rw [e2] at t
    simp_rw [e1] at t
    have p : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_pos.ne'
    have t := t.const_mul (1 / (π : ℂ) ^ 3)
    have e : (1 / (π : ℂ) ^ 3) * (resp g k m : ℂ) = ((resp g k m / π ^ 3 : ℝ) : ℂ) := by push_cast; ring
    rw [e] at t
    exact t.congr fun w => by field_simp

open R12.E12C.Grad (fL f_one) in
/-- **(iii) The gradient coefficient for a general regulator.** `ν k m` is the coefficient for which the gradient
functional has the second-order energy of the determinants beyond the local part; `π loc g m` is the limit of
the exchange kernel `X1/X0²` as `k → 0`. -/
theorem gradient_coefficient (gc : ContinuousOn g (Set.Ici 0)) (hg : Regulator g) (c : ℝ) (X1 X0 : ℝ → ℝ → ℝ)
    (hX : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k (wg g m c) (X1 k m) (X0 k m)) :
    (∀ m, 0 < m → Tendsto (fun k => X1 k m / X0 k m ^ 2) (𝓝[>] 0) (𝓝 (π * loc g m))) ∧
    ∀ ν : ℝ → ℝ → ℝ, (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m →
      -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4) = (X1 k m / X0 k m ^ 2 - π * loc g m) / 4) →
    (∀ r, 0 < r → Tendsto (fun m => ν (r * m) m) (𝓝[>] 0) (𝓝 ((12 - 72 * Phi g r) / 81))) ∧
    (∀ x, LimitPoint ν x ↔ x ∈ (fun y => (12 - 72 * y) / 81) '' closure (Phi g '' Set.Ioi 0)) ∧
    ((∀ s, 0 < s → g 0 ≤ g s ∧ g s ≤ 1) → ∀ x, LimitPoint ν x ↔ (7 + 3 * g 0) / 81 ≤ x ∧ x ≤ 10 / 81) := by
  have p := pi_pos
  have sm : ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k ∧ k < 1 / 2 := Ioo_mem_nhdsGT (by norm_num)
  have ker : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → X1 k m / X0 k m ^ 2 = π * (resp g k m / fL k ^ 2) := fun k m k0 k1 m0 => by
    obtain ⟨a, b⟩ := R16.Y16A.Reader.response_uniq k0 (hX k m k0 k1 m0) (response_val gc hg.2.1 k0 k1 c)
    rw [a, b, R12.E12C.Grad.Pi0_eq k0 k1, neg_sq, div_pow, div_div_eq_mul_div]; field_simp
  refine ⟨fun m m0 => ?_, fun ν hν => ?_⟩
  · have t := ((R14.E14C.Reg.local_term hg.1 hg.2.1 m0).div (f_one.pow 2) (by norm_num)).const_mul π
    rw [one_pow, div_one] at t
    refine t.congr' ?_
    filter_upwards [sm] with k hk using (ker k m hk.1 hk.2.le m0).symm
  exact Lim.nu gc hg fun k m k0 k1 m0 => by
    have h := hν k m k0 k1 m0
    rw [ker _ _ k0 k1 m0] at h
    have : π * (resp g k m / fL k ^ 2 - loc g m + 9 / 8 * ν k m * k ^ 2) = 0 := by linear_combination -4 * h
    have := (mul_eq_zero.1 this).resolve_left p.ne'
    show resp g k m / fL k ^ 2 - loc g m = _
    linarith

/-! ### Known interactions -/
/-- Yukawa: `4π yuk(q²/m²)/q² = 4π/(q²+m²)`. -/
def yuk (s : ℝ) : ℝ := s / (1 + s)
/-- `g = yuk` is Yukawa screening and `g = 1` the bare interaction of myborkd4-7agp1l. -/
theorem known_interactions {m : ℝ} (m0 : 0 < m) :
    (wg yuk m (4 * π / m ^ 2) = fun p => 4 * π / (nsq p + m ^ 2)) ∧ ∀ c, wg (fun _ => 1) m c = R16.Y16A.Reader.bare c := by
  constructor
  · funext p
    unfold wg yuk
    split_ifs with h
    · subst h; unfold nsq; simp
    · have n0 : 0 < nsq p := by
        have a := R12.E12B.Geo.sq_le_nsq p
        exact (pow_pos (norm_pos_iff.2 h) 2).trans_le a
      have : m ^ 2 + nsq p ≠ 0 := by positivity
      have : nsq p + m ^ 2 ≠ 0 := by positivity
      field_simp; ring
  · intro c; funext p; unfold wg R16.Y16A.Reader.bare; simp only [mul_one]; rfl
lemma yuk_cont : ContinuousOn yuk (Set.Ici 0) :=
  continuousOn_id.div (continuousOn_const.add continuousOn_id) fun s hs => (show 1 + s ≠ 0 by
    have : (0:ℝ) ≤ s := hs
    positivity)
lemma yuk_bd : ∃ B : ℝ, ∀ s, 0 ≤ s → |yuk s| ≤ B := R14.E14C.Reg.yuk_regulator.2.1
/-- A ramp from `1/2` to `1`. -/
def ramp (s : ℝ) : ℝ := max (1 / 2) (min 1 s)
lemma ramp_cont : Continuous ramp := by unfold ramp; fun_prop
lemma ramp_mem (s : ℝ) : 1 / 2 ≤ ramp s ∧ ramp s ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
lemma ramp_reg : Regulator ramp := R14.E14C.Ends.regulator_of_eventually_one ramp_cont.measurable
  ⟨1, fun s _ => abs_le.2 ⟨by linarith [(ramp_mem s).1], (ramp_mem s).2⟩⟩ (S := 1) fun s hs => by
    unfold ramp; rw [min_eq_left hs]; norm_num

/-! ### Witnesses -/
theorem box_coefficients_nonvacuous : ∃ (L : ℝ) (M : ℕ) (g : ℝ → ℝ) (_ : ℝ),
    (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ 0 < L ∧ 0 < M := ⟨1, 1, yuk, 1, yuk_bd, one_pos, one_pos⟩
theorem response_general_nonvacuous : ∃ (g : ℝ → ℝ) (k m : ℝ), ContinuousOn g (Set.Ici 0) ∧
    (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m :=
  ⟨yuk, 1 / 2, 1, yuk_cont, yuk_bd, by norm_num, le_rfl, one_pos⟩
theorem gradient_coefficient_nonvacuous : ∃ (g : ℝ → ℝ) (c : ℝ) (X1 X0 : ℝ → ℝ → ℝ), ContinuousOn g (Set.Ici 0) ∧
    Regulator g ∧ ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k (wg g m c) (X1 k m) (X0 k m) :=
  ⟨ramp, 0, _, _, ramp_cont.continuousOn, ramp_reg, fun _ _ a b _ => response_val ramp_cont.continuousOn ramp_reg.2.1 a b 0⟩
theorem known_interactions_nonvacuous : ∃ m : ℝ, 0 < m := ⟨1, one_pos⟩

/-- Box of side `2π`, `k = 1`, one electron per spin: `-1/π⁵` for Yukawa at `m = 1`, `-2/π⁵` for the bare
interaction, here with the number `7` at `q = 0`. -/
theorem box_coefficients_instance : Expands (2 * π) 1 (wg yuk 1 7) (-(1 / π ^ 5)) (-(1 / π ^ 3)) ∧
    Expands (2 * π) 1 (wg (fun _ => 1) 1 7) (-(2 / π ^ 5)) (-(1 / π ^ 3)) := by
  have p := pi_pos
  obtain ⟨E, D, h⟩ := box_coefficients yuk_bd (L := 2 * π) (M := 1) (by positivity) one_pos 1
  obtain ⟨E', D', h'⟩ := box_coefficients (g := fun _ => 1) ⟨1, fun _ _ => by simp⟩ (L := 2 * π) (M := 1) (by positivity) one_pos 1
  refine ⟨(h 7 _ _).2 ((h _ _ _).1 (?_ : Expands _ _ (wg yuk 1 (4 * π / 1 ^ 2)) _ _)),
    (h' 7 _ _).2 ((h' 0 _ _).1 ?_)⟩
  · rw [(known_interactions one_pos).1]; exact R13.E13B.Reader.expands_iff_instance
  · rw [(known_interactions one_pos).2]; exact R16.Y16A.Reader.box_coefficients_instance.1
/-- `g = 1`, `k = 1/2`: the static value lies within `1/240` of `-143/144` and is the response of the boxes. -/
theorem response_general_instance : |resp (fun _ => 1) (1 / 2) 1 + 143 / 144| ≤ 1 / 240 ∧ Response (1 / 2) (wg (fun _ => 1) 1 7)
    (resp (fun _ => 1) (1 / 2) 1 / π ^ 3) (-((1 / 2 + 15 / 16 * log (5 / 3)) / π ^ 2)) := by
  have r := (response_general (g := fun _ => 1) continuousOn_const ⟨1, fun _ _ => by simp⟩ (k := 1 / 2) (m := 1)
    (by norm_num) le_rfl one_pos).1
  obtain ⟨x, h1, h2⟩ := R16.Y16A.Reader.response_bare_instance
  rw [← (known_interactions one_pos).2] at h2
  have e := ((r 0 _ _).1 h2).1
  have p : π ^ 3 ≠ 0 := by have := pi_pos; positivity
  rw [div_left_inj' p] at e
  exact ⟨by rw [← e]; exact h1, (r 7 _ _).2 ⟨rfl, by norm_num⟩⟩
theorem known_interactions_instance : wg yuk 1 (4 * π / 1 ^ 2) = fun p => 4 * π / (nsq p + 1 ^ 2) :=
  (known_interactions one_pos).1
/-- `ν` is the gradient coefficient of the box determinants for the regulator `g`, with `0` at `p = 0`. -/
def IsCoeff (g : ℝ → ℝ) (ν : ℝ → ℝ → ℝ) : Prop := ∃ X1 X0 : ℝ → ℝ → ℝ, ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m →
  Response k (wg g m 0) (X1 k m) (X0 k m) ∧
    -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4) = (X1 k m / X0 k m ^ 2 - π * loc g m) / 4
/-- The limit points of the coefficient are exactly `[17/162, 10/81]` for the ramp and `[7/81, 10/81]` for Yukawa. -/
theorem gradient_coefficient_instance : ∃ ν ν' : ℝ → ℝ → ℝ, IsCoeff ramp ν ∧ IsCoeff yuk ν' ∧
    (∀ x, LimitPoint ν x ↔ 17 / 162 ≤ x ∧ x ≤ 10 / 81) ∧ ∀ x, LimitPoint ν' x ↔ 7 / 81 ≤ x ∧ x ≤ 10 / 81 := by
  have mk : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) → Regulator g → (∀ s, 0 < s → g 0 ≤ g s ∧ g s ≤ 1) →
      ∃ ν : ℝ → ℝ → ℝ, IsCoeff g ν ∧ ∀ x, LimitPoint ν x ↔ (7 + 3 * g 0) / 81 ≤ x ∧ x ≤ 10 / 81 := fun g gc hg h => by
    let ν : ℝ → ℝ → ℝ := fun k m =>
      -(8 / (9 * π)) * ((resp g k m / π ^ 3 / R12.E12C.Grad.Pi0 k ^ 2 - π * loc g m) / k ^ 2)
    have e : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4)
        = (resp g k m / π ^ 3 / R12.E12C.Grad.Pi0 k ^ 2 - π * loc g m) / 4 := fun k m k0 _ _ => by
      have := pi_pos
      simp only [ν]; field_simp; ring
    exact ⟨ν, ⟨_, _, fun k m k0 k1 m0 => ⟨response_val gc hg.2.1 k0 k1 0, e k m k0 k1 m0⟩⟩,
      ((gradient_coefficient gc hg 0 _ _ fun _ _ a b _ => response_val gc hg.2.1 a b 0).2 ν e).2.2 h⟩
  have r0 : ramp 0 = 1 / 2 := by unfold ramp; norm_num
  have y0 : yuk 0 = 0 := by unfold yuk; norm_num
  obtain ⟨ν, c, h⟩ := mk ramp ramp_cont.continuousOn ramp_reg fun s _ => by rw [r0]; exact ramp_mem s
  obtain ⟨ν', c', h'⟩ := mk yuk yuk_cont R14.E14C.Reg.yuk_regulator fun s hs => by
    rw [y0]; unfold yuk
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  rw [r0] at h; rw [y0] at h'
  exact ⟨ν, ν', c, c', fun x => by rw [h]; norm_num, fun x => by rw [h']; norm_num⟩
end R17.Z17A.Reader
end

#print axioms R17.Z17A.Reader.box_coefficients
#print axioms R17.Z17A.Reader.response_general
#print axioms R17.Z17A.Reader.gradient_coefficient
#print axioms R17.Z17A.Reader.known_interactions
#print axioms R17.Z17A.Reader.box_coefficients_instance
#print axioms R17.Z17A.Reader.response_general_instance
#print axioms R17.Z17A.Reader.gradient_coefficient_instance