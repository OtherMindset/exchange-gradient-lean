import LongTable.P_mybif6x8_c45b92
/-!
Exchange gradient, E13B file 5 of 5. The box problem with ALL plane waves: orbitals are square-summable families of
coefficients on `ℤ³` with finite kinetic energy, no cutoff. Its determinants of lowest energy have the same second-order
exchange energy and first-order density as those in each finite set of plane waves that is `Big`, so their
infinite-volume responses are the ones of myb5v7uu-m61s2n, and Eq. (4).
Everything in the statements is defined here, except `R12.E12C.Reader.Big`, `.Expands`, `.Response` (finite sets,
myb5v7uu-m61s2n) and `R11.E11.Final.Pi1` (the integral of Eq. (4) of arXiv:1506.08342v2 as transcribed in
myb43i2l-d2o0wy). Units: `ħ = m = e² = k_F = 1`.
Not machine-checked: that square-summable coefficients are the square-integrable functions on the box (Parseval), that
`Ex` is the exchange part of the interaction's expectation, and that this is the first-order energy: myb60d1p-r5dtit.
-/
open Filter Topology Real
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
namespace R13.E13B.Reader

/-- Momentum space (`k_F = 1`, `ħ = m = e² = 1`), third component along the wave vector. -/
abbrev P := (ℝ × ℝ) × ℝ
/-- Labels of the plane waves of a periodic cube: all of them. -/
abbrev Z := ℤ × ℤ × ℤ
/-- `|p|²`. -/
def nsq (p : P) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
/-- The momentum `2π a/L`. -/
def pt (L : ℝ) (a : Z) : P := ((2 * π / L * a.1, 2 * π / L * a.2.1), 2 * π / L * a.2.2)
/-- Fourier transform of the screened interaction. -/
def v (m : ℝ) (p : P) : ℝ := 4 * π / (nsq p + m ^ 2)
/-- Label of the wave vector `k = 2πM/L` of the potential. -/
def kv (M : ℕ) : Z := (0, 0, (M : ℤ))

/-- `N` orthonormal orbitals of the box with finite kinetic energy. `φ i a` is the coefficient of the
plane wave `a` in orbital `i`; `a` runs over all of `ℤ³`. -/
def Orbitals (L : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : Prop :=
  (∀ i, Summable (fun a => ‖φ i a‖ ^ 2) ∧ Summable fun a => nsq (pt L a) / 2 * ‖φ i a‖ ^ 2) ∧
  ∀ i j, ∑' a, conj (φ i a) * φ j a = if i = j then 1 else 0

/-- Expectation of `p²/2 + ε · 2cos(k z)` in the determinant of these orbitals: the potential links `a`
and `a ± kv M`, and the two links are conjugate. -/
def Energy (L : ℝ) (M : ℕ) (ε : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : ℝ :=
  ∑ i, ∑' a, (nsq (pt L a) / 2 * ‖φ i a‖ ^ 2 + ε * (2 * (conj (φ i a) * φ i (a + kv M)).re))

/-- Number of plane waves with `|p| < 1`: the number of electrons per spin. -/
def Ne (L : ℝ) : ℕ := Nat.card {a : Z // nsq (pt L a) < 1}

/-- A determinant of lowest energy among all determinants of `Ne L` orbitals. -/
def Ground (L : ℝ) (M : ℕ) (ε : ℝ) (φ : Fin (Ne L) → Z → ℂ) : Prop :=
  Orbitals L φ ∧ ∀ φ' : Fin (Ne L) → Z → ℂ, Orbitals L φ' → Energy L M ε φ ≤ Energy L M ε φ'

/-- One-body density matrix for one spin. -/
def dm {N : ℕ} (φ : Fin N → Z → ℂ) (a b : Z) : ℂ := ∑ i, φ i a * conj (φ i b)

/-- A term of the exchange energy, at `(a, b, c)`; the fourth label `d = b - a + c` is fixed by `a - c = b - d`. -/
def ExTerm (L m : ℝ) (γ : Z → Z → ℂ) (p : Z × Z × Z) : ℂ :=
  (v m (pt L p.1 - pt L p.2.2) : ℂ) * (γ p.1 p.2.1 * conj (γ p.2.2 (p.2.1 - p.1 + p.2.2)))

/-- Exchange energy per volume of the determinant with density matrix `γ` for each of two spins. -/
def Ex (L m : ℝ) (γ : Z → Z → ℂ) : ℝ := -(1 / L ^ 3) ^ 2 * (∑' p, ExTerm L m γ p).re

/-- The density of that determinant has the term `2 rho cos(k z)`. -/
def rho (L : ℝ) (M : ℕ) (γ : Z → Z → ℂ) : ℂ := 2 / (L : ℂ) ^ 3 * ∑' a, γ a (a + kv M)

/-- For every choice of lowest determinants the exchange energy per volume changes by `E ε² + o(ε²)`, and
the density amplitude is `2 D ε + o(ε)`. -/
def Expands (L : ℝ) (M : ℕ) (m E D : ℝ) : Prop :=
  ∀ φ : ℝ → Fin (Ne L) → Z → ℂ, (∀ ε, Ground L M ε (φ ε)) →
    Tendsto (fun ε => (Ex L m (dm (φ ε)) - Ex L m (dm (φ 0))) / ε ^ 2) (𝓝[≠] 0) (𝓝 E) ∧
    Tendsto (fun ε : ℝ => rho L M (dm (φ ε)) / ε) (𝓝[≠] 0) (𝓝 (D : ℂ))

/-- `X1` and `X0` are the infinite-volume responses at wave number `k`, screening `m`, with all plane waves:
the coefficients `E j`, `D j` of the box of side `2πj/k` exist and tend to `X1`, `X0`. -/
def Response (k m X1 X0 : ℝ) : Prop := ∃ E D : ℕ → ℝ,
  (∀ j : ℕ, 0 < j → Expands (2 * π * j / k) j m (E j) (D j)) ∧ Tendsto E atTop (𝓝 X1) ∧ Tendsto D atTop (𝓝 X0)

/-! ### Theorems -/
variable {L m : ℝ} {M : ℕ}
lemma ground_iff (ε : ℝ) (φ : Fin (Ne L) → Z → ℂ) :
    Ground L M ε φ ↔ Orb.Gr (R12.E12C.Box.ez L) (R12.E12C.Box.sh (M:ℤ)) ε φ := Iff.rfl

/-- Determinants of lowest energy exist in the complete basis, at every strength of the potential. -/
theorem ground_exists (L0 : 0 < L) (M : ℕ) (ε : ℝ) : ∃ φ, Ground L M ε φ := by
  have : ∀ N, N = (Lat.Sf L0).card → ∃ φ : Fin N → Z → ℂ, Orb.Gr (R12.E12C.Box.ez L) (R12.E12C.Box.sh (M:ℤ)) ε φ := by
    rintro N rfl
    exact Orb.exists_gr Lat.ez_nn (Lat.ez_fin L0) _ _ ε
  exact this _ (Lat.card_Sf L0)

lemma ex_eq (γ : Z → Z → ℂ) : Ex L m γ = -(1 / L ^ 3) ^ 2 * (∑' p, Orb.qt (R12.E12C.Box.vz L m) γ p).re := by
  unfold Ex
  have : ∀ p, ExTerm L m γ p = Orb.qt (R12.E12C.Box.vz L m) γ p := fun p => by
    unfold ExTerm Orb.qt R12.E12C.Box.vz
    rw [← R12.E12C.Box.pt_sub]; rfl
  simp_rw [this]

/-- For lowest determinants the exchange series converges absolutely when the potential is weak. -/
theorem exchange_summable (L0 : 0 < L) (M0 : 0 < M) (m0 : 0 < m) (φ : ℝ → Fin (Ne L) → Z → ℂ)
    (h : ∀ ε, Ground L M ε (φ ε)) : ∀ᶠ ε in 𝓝[≠] (0:ℝ), Summable (ExTerm L m (dm (φ ε))) := by
  obtain ⟨B, hB⟩ := R12.E12C.Reader.big_exists M L0
  refine (Lat.complete L0 M0 m0 hB (Lat.card_Sf L0) h).2.2.mono fun ε k => k.congr fun p => ?_
  unfold ExTerm Orb.qt R12.E12C.Box.vz
  rw [← R12.E12C.Box.pt_sub]; rfl

lemma expands_val (L0 : 0 < L) (M0 : 0 < M) (m0 : 0 < m) {B : Finset Z} (hB : R12.E12C.Reader.Big B L M) :
    ∃ E D, Expands L M m E D ∧ R12.E12C.Reader.Expands B L M m E D := by
  exact ⟨_, _, fun φ h =>
    have k := Lat.complete L0 M0 m0 hB (Lat.card_Sf L0) h
    ⟨k.1.congr fun ε => by rw [ex_eq, ex_eq]; rfl, k.2.1⟩,
    fun γ h =>
    have h' := fun ε => (R12.E12C.Reader.ground_iff _ _ _ ε _).1 (h ε)
    ⟨R12.E12C.Box.exchange_second (Int.natCast_pos.2 M0) hB h', R12.E12C.Box.density_first (Int.natCast_pos.2 M0) hB h'⟩⟩

lemma expands_uniq (L0 : 0 < L) {E D E' D' : ℝ} (h : Expands L M m E D) (h' : Expands L M m E' D') : E = E' ∧ D = D' := by
  choose φ hφ using ground_exists L0 M
  exact ⟨tendsto_nhds_unique (h φ hφ).1 (h' φ hφ).1,
    Complex.ofReal_injective (tendsto_nhds_unique (h φ hφ).2 (h' φ hφ).2)⟩

lemma expands_uniq' (B : Finset Z) {E D E' D' : ℝ} (h : R12.E12C.Reader.Expands B L M m E D)
    (h' : R12.E12C.Reader.Expands B L M m E' D') : E = E' ∧ D = D' := by
  choose φ hφ using R12.E12C.Reader.ground_exists B L M
  exact ⟨tendsto_nhds_unique (h φ hφ).1 (h' φ hφ).1,
    Complex.ofReal_injective (tendsto_nhds_unique (h φ hφ).2 (h' φ hφ).2)⟩

/-- **All plane waves or finitely many.** In a box of side `L`, the complete basis has the same coefficients
as each finite set `B` that contains the Fermi sphere and its translates by `± k`. -/
theorem expands_iff (L0 : 0 < L) (M0 : 0 < M) (m0 : 0 < m) {B : Finset Z} (hB : R12.E12C.Reader.Big B L M)
    (E D : ℝ) : Expands L M m E D ↔ R12.E12C.Reader.Expands B L M m E D := by
  obtain ⟨E', D', x, y⟩ := expands_val L0 M0 m0 hB
  constructor <;> intro h
  · obtain ⟨rfl, rfl⟩ := expands_uniq L0 h x; exact y
  · obtain ⟨rfl, rfl⟩ := expands_uniq' B h y; exact x

/-- The infinite-volume responses with all plane waves are those of `R12.E12C.Reader.Response`. -/
theorem response_iff {k m : ℝ} (k0 : 0 < k) (m0 : 0 < m) (X1 X0 : ℝ) :
    Response k m X1 X0 ↔ R12.E12C.Reader.Response k m X1 X0 := by
  have pos : ∀ j : ℕ, 0 < j → 0 < 2 * π * j / k := fun j j0 => by
    have : (0:ℝ) < j := Nat.cast_pos.2 j0
    have := pi_pos; positivity
  constructor
  · rintro ⟨E, D, h, t⟩ B hB
    exact ⟨E, D, fun j j0 => (expands_iff (pos j j0) j0 m0 (hB j j0) _ _).1 (h j j0), t⟩
  · intro h
    have ex : ∀ j : ℕ, ∃ B, 0 < j → R12.E12C.Reader.Big B (2 * π * j / k) j := fun j => by
      by_cases j0 : 0 < j
      · exact (R12.E12C.Reader.big_exists j (pos j j0)).imp fun B h _ => h
      · exact ⟨∅, fun h => absurd h j0⟩
    choose B hB using ex
    obtain ⟨E, D, h, t⟩ := h B hB
    exact ⟨E, D, fun j j0 => (expands_iff (pos j j0) j0 m0 (hB j j0) _ _).2 (h j j0), t⟩

/-- **The exchange response of the box with all its plane waves is Eq. (4).** `Pi1 k m w` is the integral of
Eq. (4), as transcribed in myb43i2l-d2o0wy, at frequency `w`. -/
theorem response_is_eq4 {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    ∃ X1 X0 : ℝ, (∀ a b, Response k m a b ↔ a = X1 ∧ b = X0) ∧
      Tendsto (fun η : ℝ => R11.E11.Final.Pi1 k m (η * Complex.I)) (𝓝[>] 0) (𝓝 (X1 : ℂ)) ∧
      X0 = -((1 / 2 + (1 - k ^ 2 / 4) / (2 * k) * log ((2 + k) / (2 - k))) / π ^ 2) := by
  obtain ⟨X1, X0, h, t⟩ := R12.E12C.Reader.response_is_eq4 k0 k1 m0
  exact ⟨X1, X0, fun a b => (response_iff k0 m0 a b).trans (h a b), t⟩

/-! ### Witnesses -/
theorem ground_exists_nonvacuous : ∃ (L : ℝ) (_ : ℕ) (_ : ℝ), 0 < L := ⟨1, 0, 0, one_pos⟩
theorem exchange_summable_nonvacuous : ∃ (L m : ℝ) (M : ℕ) (φ : ℝ → Fin (Ne L) → Z → ℂ),
    0 < L ∧ 0 < M ∧ 0 < m ∧ ∀ ε, Ground L M ε (φ ε) := by
  choose φ h using ground_exists one_pos 1
  exact ⟨1, 1, 1, φ, one_pos, one_pos, one_pos, h⟩
theorem expands_iff_nonvacuous : ∃ (L m : ℝ) (M : ℕ) (B : Finset Z) (_ _ : ℝ),
    0 < L ∧ 0 < M ∧ 0 < m ∧ R12.E12C.Reader.Big B L M := by
  obtain ⟨B, h⟩ := R12.E12C.Reader.big_exists 1 one_pos
  exact ⟨1, 1, 1, B, 0, 0, one_pos, one_pos, one_pos, h⟩
theorem response_iff_nonvacuous : ∃ (k m _ _ : ℝ), 0 < k ∧ 0 < m := ⟨1, 1, 0, 0, one_pos, one_pos⟩
theorem response_is_eq4_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m :=
  ⟨1 / 2, 1, by norm_num, le_rfl, one_pos⟩

/-- Side `2π`, `k = 1`, `m = 1`: one electron per spin, in the orbital `1 - 4ε cos z + …`; by hand the energy
coefficient is `-1/π⁵` and the density coefficient `-1/π³`. -/
theorem expands_iff_instance : Expands (2 * π) 1 1 (-(1 / π ^ 5)) (-(1 / π ^ 3)) := by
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
  refine (expands_iff (by positivity) one_pos one_pos hB _ _).2 fun γ h => ?_
  have h' := fun ε => (R12.E12C.Reader.ground_iff _ _ _ ε _).1 (h ε)
  have a := R12.E12C.Box.exchange_second (m := 1) (Int.natCast_pos.2 one_pos) hB h'
  have b := R12.E12C.Box.density_first (Int.natCast_pos.2 one_pos) hB h'
  have ne1 : ((0, 0, 0) : Z) ∉ ({(0, 0, 1), (0, 0, -1)} : Finset Z) := by decide
  have ne2 : ((0, 0, 1) : Z) ∉ ({(0, 0, -1)} : Finset Z) := by decide
  have sm : ∀ f : Z → ℝ, ∑ x ∈ B, f x = f (0, 0, 0) + (f (0, 0, 1) + f (0, 0, -1)) := fun f => by
    simp only [B]; rw [Finset.sum_insert ne1, Finset.sum_insert ne2, Finset.sum_singleton]
  constructor
  · refine a.trans (le_of_eq (congrArg 𝓝 ?_))
    simp_rw [sm, R12.E12C.Box.Ig_val, Complex.ofReal_re]
    simp only [R12.E12C.Box.fz, R12.E12C.Box.dz, R12.E12C.Box.oz, R12.E12C.Box.ez, R12.E12C.Box.vz, R12.E12C.Box.sh,
      R12.E12C.Box.pt, R11.E11.Final.n, R11.E11.Final.en, R11.E11.Final.nsq, R11.E11.Final.v, q]
    norm_num
    field_simp
    norm_num
  · refine b.trans (le_of_eq (congrArg 𝓝 (congrArg Complex.ofReal ?_)))
    simp_rw [sm, R12.E12C.Box.pt_up]
    simp only [R12.E12C.Box.sh, R12.E12C.Box.pt, R11.E11.Final.n, R11.E11.Final.en, R11.E11.Final.nsq, q]
    norm_num
    field_simp
    norm_num

/-- At `k = 1/2`, `m = 1` the density response is Lindhard's value. -/
theorem response_is_eq4_instance : ∃ X1 : ℝ, Response (1 / 2) 1 X1 (-((1 / 2 + 15 / 16 * log (5 / 3)) / π ^ 2)) := by
  obtain ⟨X1, X0, h, -, e⟩ := response_is_eq4 (k := 1 / 2) (m := 1) (by norm_num) le_rfl one_pos
  refine ⟨X1, (h _ _).2 ⟨rfl, ?_⟩⟩
  rw [e]; norm_num

/-- Strong screening is a contact interaction `4π/m²`, with exchange kernel `-2π/m²`; with all plane waves too. -/
theorem response_iff_instance : ∃ X1 X0 : ℝ → ℝ, (∀ m, 0 < m → Response (1 / 2) m (X1 m) (X0 m)) ∧
    Tendsto (fun m => m ^ 2 * (X1 m / X0 m ^ 2)) atTop (𝓝 (-(2 * π))) := by
  obtain ⟨X1, X0, h, t⟩ := R12.E12C.Reader.response_is_eq4_instance
  exact ⟨X1, X0, fun m m0 => (response_iff (by norm_num) m0 _ _).2 (h m m0), t⟩

/-- In the box of side `2π` a determinant of lowest energy exists at `ε = 1`, far from weak potential. -/
theorem ground_exists_instance : ∃ φ, Ground (2 * π) 1 1 φ := ground_exists (by have := pi_pos; positivity) 1 1
end R13.E13B.Reader
#print axioms R13.E13B.Reader.ground_exists
#print axioms R13.E13B.Reader.exchange_summable
#print axioms R13.E13B.Reader.expands_iff
#print axioms R13.E13B.Reader.response_iff
#print axioms R13.E13B.Reader.response_is_eq4