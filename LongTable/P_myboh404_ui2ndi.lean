import LongTable.P_mybocmp8_vh7j8x
/-!
Exchange gradient, X15C file 4 of 4 (reader's form). The last step of the identification of Eq. (4) of arXiv:1506.08342v2 with
a first-order energy, for `2N` electrons in a periodic box whose plane waves lie in a finite set `B` that contains the
Fermi sphere and its translates by the wave vector. For small `ε`: (1) without interaction the ground states are the phases times the
determinant of lowest orbitals. (2) The ground energy with `lam` times the pair interaction has, at `lam = 0`, the
derivative `L³ (Direct + Ex)`. (3) That derivative per volume, less the direct energy, has an `ε²` coefficient whose
infinite-volume limit is the static limit of `Pi1`.
Everything in the statements is defined here, except `R11.E11.Final.Pi1` (the integral of Eq. (4), as transcribed in
myb43i2l-d2o0wy). The definitions up to `Ne` repeat R14.E14A.Reader (myblk14d-43zymj). Units: `ħ = mass = e² = k_F = 1`.
Not machine-checked: that functions of plane-wave and spin labels are wave functions of position and spin (Fourier
series). Not treated: all plane waves at once for the interacting problem.
-/
open Filter Topology Real
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
namespace R15.X15C.Reader

/-! ### Definitions: the box and the determinant, as in R14.E14A.Reader -/
/-- Momentum space, third component along the wave vector. -/
abbrev P := (ℝ × ℝ) × ℝ
/-- Labels of the plane waves of a periodic cube: all of them. -/
abbrev Z := ℤ × ℤ × ℤ
/-- `|p|²`. -/
def nsq (p : P) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
/-- The momentum `2π a/L`. -/
def pt (L : ℝ) (a : Z) : P := ((2 * π / L * a.1, 2 * π / L * a.2.1), 2 * π / L * a.2.2)
/-- Fourier transform of the screened interaction `exp(-m r)/r`. -/
def v (m : ℝ) (p : P) : ℝ := 4 * π / (nsq p + m ^ 2)
/-- `N` orthonormal orbitals with finite kinetic energy; `φ i a` is the coefficient of plane wave `a` in orbital `i`. -/
def Orbitals (L : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : Prop :=
  (∀ i, Summable (fun a => ‖φ i a‖ ^ 2) ∧ Summable fun a => nsq (pt L a) / 2 * ‖φ i a‖ ^ 2) ∧
  ∀ i j, ∑' a, conj (φ i a) * φ j a = if i = j then 1 else 0
/-- One-body density matrix for one spin. -/
def dm {N : ℕ} (φ : Fin N → Z → ℂ) (a b : Z) : ℂ := ∑ i, φ i a * conj (φ i b)
/-- A term of the exchange energy, at `(a, b, c)`. -/
def ExTerm (L m : ℝ) (γ : Z → Z → ℂ) (p : Z × Z × Z) : ℂ :=
  (v m (pt L p.1 - pt L p.2.2) : ℂ) * (γ p.1 p.2.1 * conj (γ p.2.2 (p.2.1 - p.1 + p.2.2)))
/-- Exchange energy per volume. -/
def Ex (L m : ℝ) (γ : Z → Z → ℂ) : ℝ := -(1 / L ^ 3) ^ 2 * (∑' p, ExTerm L m γ p).re
/-- Fourier coefficient of the density of both spins. -/
def dens (L : ℝ) (γ : Z → Z → ℂ) (q : Z) : ℂ := 2 / (L : ℂ) ^ 3 * ∑' a, γ (a + q) a
/-- Direct (Hartree) energy per volume: `½ ∑_q v(q) |n_q|²`. -/
def Direct (L m : ℝ) (γ : Z → Z → ℂ) : ℝ := 1 / 2 * ∑' q, v m (pt L q) * ‖dens L γ q‖ ^ 2
/-- State of one electron: a plane wave and a spin direction. -/
abbrev S := Z × Fin 2
/-- The `2N` electrons. -/
abbrev El (N : ℕ) := Fin (N * 2)
/-- The `2N` spin orbitals: number `o` is orbital `(finProdFinEquiv.symm o).1` with spin `(finProdFinEquiv.symm o).2`. -/
def so {N : ℕ} (φ : Fin N → Z → ℂ) (o : El N) (p : S) : ℂ :=
  if p.2 = (finProdFinEquiv.symm o).2 then φ (finProdFinEquiv.symm o).1 p.1 else 0
/-- The determinant: a function of the plane wave and spin of each of the `2N` electrons. -/
def Psi {N : ℕ} (φ : Fin N → Z → ℂ) (x : El N → S) : ℂ :=
  ((1 / √((N * 2).factorial : ℝ) : ℝ) : ℂ) * Matrix.det (Matrix.of fun o e => so φ o (x e))
/-- Electron `i` had momentum lower by `q`, electron `j` higher by `q`; spins as they are. -/
def move {N : ℕ} (x : El N → S) (i j : El N) (q : Z) (e : El N) : S :=
  (if e = i then (x e).1 - q else if e = j then (x e).1 + q else (x e).1, (x e).2)
/-- The pair interaction `∑_{i<j} w(r_i - r_j)`, `w(r) = L⁻³ ∑_q v(q) exp(i q·r)`. Each pair is counted once. -/
def W (L m : ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) (x : El N → S) : ℂ :=
  1 / (L : ℂ) ^ 3 * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), ∑' q, (v m (pt L q) : ℂ) * Ψ (move x i j q)
/-- Expectation `⟨Ψ, W Ψ⟩`. -/
def Mean (L m : ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) : ℂ := ∑' x, conj (Ψ x) * W L m Ψ x
/-- Electron `i` had momentum higher by `q`; spins as they are. -/
def lift {N : ℕ} (x : El N → S) (i : El N) (q : Z) (e : El N) : S := (if e = i then (x e).1 + q else (x e).1, (x e).2)
/-- Label of the wave vector `k = 2πM/L` of the potential. -/
def kv (M : ℕ) : Z := (0, 0, (M : ℤ))
/-- One-body energy of the orbitals, one spin: expectation of `p²/2 + ε · 2cos(k z)`. -/
def Energy (L : ℝ) (M : ℕ) (ε : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : ℝ :=
  ∑ i, ∑' a, (nsq (pt L a) / 2 * ‖φ i a‖ ^ 2 + ε * (2 * (conj (φ i a) * φ i (a + kv M)).re))
/-- Number of plane waves with `|p| < 1`: the number of electrons per spin. -/
def Ne (L : ℝ) : ℕ := Nat.card {a : Z // nsq (pt L a) < 1}

/-! ### Definitions: the many-electron problem in the plane waves `B` -/
/-- `B` contains the Fermi sphere and its translates by the wave vector. -/
def Big (B : Finset Z) (L : ℝ) (M : ℕ) : Prop := ∀ a : Z, nsq (pt L a) < 1 → a ∈ B ∧ a + kv M ∈ B ∧ a - kv M ∈ B
/-- Orbitals in `B` with the lowest one-body energy among all orbitals in `B`. -/
def Lowest (B : Finset Z) (L : ℝ) (M : ℕ) (ε : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : Prop :=
  (Orbitals L φ ∧ ∀ i, ∀ a ∉ B, φ i a = 0) ∧
  ∀ φ' : Fin N → Z → ℂ, (Orbitals L φ' ∧ ∀ i, ∀ a ∉ B, φ' i a = 0) → Energy L M ε φ ≤ Energy L M ε φ'
/-- States: functions that vanish when an electron is outside `B`, are antisymmetric, and have norm 1. -/
def State (B : Finset Z) {N : ℕ} (Ψ : (El N → S) → ℂ) : Prop :=
  (∀ x, (∃ e, (x e).1 ∉ B) → Ψ x = 0) ∧
  (∀ (σ : Equiv.Perm (El N)) (x : El N → S), Ψ (fun e => x (σ e)) = ((σ.sign : ℤ) : ℂ) * Ψ x) ∧
  ∑' x, ‖Ψ x‖ ^ 2 = 1
/-- The Hamiltonian: the sum over electrons of `p²/2 + ε · 2cos(k z)`, plus `lam` times the pair interaction. -/
def Ham (L : ℝ) (M : ℕ) (m ε lam : ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) (x : El N → S) : ℂ :=
  ∑ i, (((nsq (pt L (x i).1) / 2 : ℝ) : ℂ) * Ψ x + (ε : ℂ) * (Ψ (lift x i (kv M)) + Ψ (lift x i (-kv M)))) +
    (lam : ℂ) * W L m Ψ x
/-- `⟨Ψ, Ham Ψ⟩`. For `Ψ` in `B` this is the expectation of the Hamiltonian compressed to `B`. -/
def Q (L : ℝ) (M : ℕ) (m ε lam : ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) : ℝ := (∑' x, conj (Ψ x) * Ham L M m ε lam Ψ x).re
/-- Ground energy of `2 Ne L` electrons in `B`: the infimum of `Q` over states (attained: `ground_energy_attained`). -/
def E (B : Finset Z) (L : ℝ) (M : ℕ) (m ε lam : ℝ) : ℝ :=
  sInf {e | ∃ Ψ : (El (Ne L) → S) → ℂ, State B Ψ ∧ e = Q L M m ε lam Ψ}
/-- Exchange part of the first-order ground energy per volume: the derivative of `E` in `lam` at `0`, over `L³`, less
the direct energy of the density of the orbitals `φ`. -/
def Xc (B : Finset Z) (L : ℝ) (M : ℕ) (m ε : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : ℝ :=
  deriv (E B L M m ε) 0 / L ^ 3 - Direct L m (dm φ)

/-! ### Theorems -/
variable {B : Finset Z} {L m : ℝ} {M : ℕ}

lemma Q_zero (ε : ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) : Q L M m ε 0 Ψ = Free.free L M ε Ψ := by
  unfold Q Ham
  simp only [Complex.ofReal_zero, zero_mul, add_zero]; rfl

/-- **(1) The ground state without interaction.** For small `ε`, orbitals in `B` of lowest one-body energy exist; for any
such orbitals the determinant is a state, no state has less energy at `lam = 0`, and the states with the same energy are
exactly the phases times it. -/
theorem noninteracting_ground (B : Finset Z) (L : ℝ) (M : ℕ) (m : ℝ) (hB : Big B L M) : ∃ ε0 > 0, ∀ ε, |ε| < ε0 →
    (∃ φ : Fin (Ne L) → Z → ℂ, Lowest B L M ε φ) ∧
    ∀ φ : Fin (Ne L) → Z → ℂ, Lowest B L M ε φ → State B (Psi φ) ∧ ∀ Ψ, State B Ψ →
      Q L M m ε 0 (Psi φ) ≤ Q L M m ε 0 Ψ ∧
      (Q L M m ε 0 Ψ = Q L M m ε 0 (Psi φ) ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Ψ x = c * Psi φ x) := by
  simp only [Q_zero]
  exact Free.ground hB

/-- The ground energy is attained, at every `ε` and every strength of the interaction. -/
theorem ground_energy_attained (B : Finset Z) (L : ℝ) (M : ℕ) (m ε lam : ℝ) (hB : Big B L M) :
    ∃ Ψ : (El (Ne L) → S) → ℂ, State B Ψ ∧ E B L M m ε lam = Q L M m ε lam Ψ ∧
      ∀ Ψ' : (El (Ne L) → S) → ℂ, State B Ψ' → E B L M m ε lam ≤ Q L M m ε lam Ψ' := by
  obtain ⟨ε0, e0, h⟩ := Free.ground hB
  obtain ⟨φ, hφ⟩ := (h 0 (by rwa [abs_zero])).1
  exact Free.attained (m := m) (ε := ε) (M := M) ⟨φ, hφ.1⟩ lam

/-- **(2) First order in the interaction.** For small `ε` and any lowest orbitals `φ`, the ground energy is
differentiable in `lam` at `0`; the derivative is the expectation of the interaction in the determinant of `φ`, which is
`L³` times the direct energy plus the exchange term. -/
theorem interaction_derivative (B : Finset Z) (L m : ℝ) (M : ℕ) (L0 : 0 < L) (m0 : 0 < m) (hB : Big B L M) :
    ∃ ε0 > 0, ∀ ε, |ε| < ε0 → ∀ φ : Fin (Ne L) → Z → ℂ, Lowest B L M ε φ →
      HasDerivAt (E B L M m ε) (L ^ 3 * (Direct L m (dm φ) + Ex L m (dm φ))) 0 ∧
      Mean L m (Psi φ) = ((L ^ 3 * (Direct L m (dm φ) + Ex L m (dm φ)) : ℝ) : ℂ) := by
  obtain ⟨ε0, e0, h⟩ := Free.ground hB
  refine ⟨ε0, e0, fun ε hε φ hφ => ?_⟩
  obtain ⟨s, k⟩ := (h ε hε).2 φ hφ
  have me : Mean L m (Psi φ) = ((L ^ 3 * (Direct L m (dm φ) + Ex L m (dm φ)) : ℝ) : ℂ) := by
    have i : Mean L m (Psi φ) / (L : ℂ) ^ 3 = ((Direct L m (dm φ) + Ex L m (dm φ) : ℝ) : ℂ) :=
      R14.E14A.Reader.interaction_energy L0 m0 hφ.1.1
    rw [div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.2 L0.ne'))] at i
    rw [i]; push_cast; ring
  refine ⟨?_, me⟩
  have d : HasDerivAt (E B L M m ε) (Mean L m (Psi φ)).re 0 := Free.deriv_of (m := m) s k
  rwa [me, Complex.ofReal_re] at d

lemma Xc_eq (L0 : 0 < L) (m0 : 0 < m) (hB : Big B L M) : ∃ ε0 > 0, ∀ ε, |ε| < ε0 →
    ∀ φ : Fin (Ne L) → Z → ℂ, Lowest B L M ε φ → Xc B L M m ε φ = Ex L m (dm φ) := by
  obtain ⟨ε0, e0, h⟩ := interaction_derivative B L m M L0 m0 hB
  refine ⟨ε0, e0, fun ε hε φ hφ => ?_⟩
  unfold Xc
  rw [(h ε hε φ hφ).1.deriv]
  field_simp; ring

lemma family (hB : Big B L M) : ∃ φ : ℝ → Fin (Ne L) → Z → ℂ, ∀ᶠ ε in 𝓝 0, Lowest B L M ε (φ ε) := by
  classical
  obtain ⟨ε0, e0, h⟩ := noninteracting_ground B L M 1 hB
  refine ⟨fun ε => if q : |ε| < ε0 then ((h ε q).1).choose else fun _ _ => 0, ?_⟩
  have : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < ε0 := (continuous_abs.tendsto (0:ℝ)).eventually_lt_const (by rwa [abs_zero])
  filter_upwards [this] with ε q
  rw [dite_eq_left q]; exact ((h ε q).1).choose_spec

lemma second (L0 : 0 < L) (m0 : 0 < m) (M0 : 0 < M) (hB : Big B L M) {a b : ℝ}
    (h : R12.E12C.Reader.Expands B L M m a b) {φ : ℝ → Fin (Ne L) → Z → ℂ} (hφ : ∀ᶠ ε in 𝓝 0, Lowest B L M ε (φ ε)) :
    Tendsto (fun ε => (Xc B L M m ε (φ ε) - Xc B L M m 0 (φ 0)) / ε ^ 2) (𝓝[≠] 0) (𝓝 a) := by
  obtain ⟨ε0, e0, x⟩ := Xc_eq L0 m0 hB
  have t : Tendsto (fun ε => (Ex L m (dm (φ ε)) - Ex L m (dm (φ 0))) / ε ^ 2) (𝓝[≠] 0) (𝓝 a) :=
    Free.expands_lowest M0 hB h hφ
  refine t.congr' ?_
  have s : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < ε0 := (continuous_abs.tendsto (0:ℝ)).eventually_lt_const (by rwa [abs_zero])
  filter_upwards [nhdsWithin_le_nhds hφ, nhdsWithin_le_nhds s] with ε q r
  rw [x ε r _ q, x 0 (by rwa [abs_zero]) _ hφ.self_of_nhds]

/-- **(3) Eq. (4) is the exchange part of the first-order ground energy.** Take boxes of side `2πj/k`, `j = 1, 2, …`, each
with a finite set `B j` of plane waves holding the Fermi sphere and its translates by the wave vector. In each box there
are lowest orbitals `φ ε` for all small `ε`, and for any choice of them the exchange part `Xc` of the first-order ground
energy per volume changes by `e j ε² + o(ε²)`. Whatever the sets `B j`, `e j → X1`, the static limit of `Pi1`. -/
theorem first_order_is_eq4 (k m : ℝ) (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) : ∃ X1 : ℝ,
    Tendsto (fun η : ℝ => R11.E11.Final.Pi1 k m (η * Complex.I)) (𝓝[>] 0) (𝓝 (X1 : ℂ)) ∧
    ∀ B : ℕ → Finset Z, (∀ j : ℕ, 0 < j → Big (B j) (2 * π * j / k) j) → ∃ e : ℕ → ℝ,
      (∀ j : ℕ, 0 < j →
        (∃ φ : ℝ → Fin (Ne (2 * π * j / k)) → Z → ℂ, ∀ᶠ ε in 𝓝 0, Lowest (B j) (2 * π * j / k) j ε (φ ε)) ∧
        ∀ φ : ℝ → Fin (Ne (2 * π * j / k)) → Z → ℂ, (∀ᶠ ε in 𝓝 0, Lowest (B j) (2 * π * j / k) j ε (φ ε)) →
          Tendsto (fun ε => (Xc (B j) (2 * π * j / k) j m ε (φ ε) - Xc (B j) (2 * π * j / k) j m 0 (φ 0)) / ε ^ 2)
            (𝓝[≠] 0) (𝓝 (e j))) ∧
      Tendsto e atTop (𝓝 X1) := by
  obtain ⟨X1, X0, h, t, -⟩ := R12.E12C.Reader.response_is_eq4 k0 k1 m0
  refine ⟨X1, t, fun B hB => ?_⟩
  obtain ⟨e, d, x, y, -⟩ := (h X1 X0).2 ⟨rfl, rfl⟩ B hB
  refine ⟨e, fun j j0 => ⟨family (hB j j0), fun φ hφ => ?_⟩, y⟩
  have p : (0:ℝ) < 2 * π * j / k := by
    have : (0:ℝ) < j := Nat.cast_pos.2 j0
    have := pi_pos
    positivity
  exact second p m0 j0 (hB j j0) (x j j0) hφ

/-! ### Witnesses: two electrons, `L = 2π`, `k = 1`, `m = 1`, plane waves `0` and `± k` -/
/-- The plane waves `0`, `k`, `-k`. -/
def B3 : Finset Z := {(0, 0, 0), (0, 0, 1), (0, 0, -1)}
lemma only {a : Z} (h : nsq (pt (2 * π) a) < 1) : a = (0, 0, 0) := by
  have q : 2 * π / (2 * π) = 1 := div_self (by have := pi_pos; positivity)
  obtain ⟨x, y, z⟩ := a
  unfold nsq pt at h
  simp only [q, one_mul] at h
  have h' : x ^ 2 + y ^ 2 + z ^ 2 < 1 := by exact_mod_cast h
  have x0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have y0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have z0 : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  rw [x0, y0, z0]
theorem B3_big : Big B3 (2 * π) 1 := fun a h => by rw [only h]; simp [B3, kv]
lemma Ne_one : Ne (2 * π) = 1 := by
  unfold Ne
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext ((only a.2).trans (only b.2).symm)⟩, ⟨⟨(0, 0, 0), by simp [nsq, pt]⟩⟩⟩
/-- The constant orbital. -/
def one (_ : Fin (Ne (2 * π))) (a : Z) : ℂ := if a = (0, 0, 0) then 1 else 0
lemma one_energy : Energy (2 * π) 1 0 one = 0 := by
  unfold Energy
  refine Finset.sum_eq_zero fun i _ => ?_
  have : ∀ a, nsq (pt (2 * π) a) / 2 * ‖one i a‖ ^ 2 + 0 * (2 * (conj (one i a) * one i (a + kv 1)).re) = 0 := fun a => by
    unfold one
    by_cases h : a = (0, 0, 0)
    · rw [h]; simp [nsq, pt]
    · rw [ite_eq_right h]; simp
  simp_rw [this]; simp
theorem one_lowest : Lowest B3 (2 * π) 1 0 one := by
  have o0 : ∀ i, ∀ a ∉ B3, one i a = 0 := fun i a ha => ite_eq_right fun h => ha (by rw [h]; simp [B3])
  refine ⟨⟨R14.E14A.Reader.orbitals_of_finite _ B3 o0 fun i j => ?_, o0⟩, fun φ' _ => ?_⟩
  · have : i = j := Fin.ext (by have := i.2; have := j.2; have := Ne_one; omega)
    rw [ite_eq_left this]
    simp [one, B3]
  · rw [one_energy]
    unfold Energy
    refine Finset.sum_nonneg fun i _ => tsum_nonneg fun a => ?_
    have : 0 ≤ nsq (pt (2 * π) a) := by unfold nsq; positivity
    rw [zero_mul, add_zero]; positivity

theorem noninteracting_ground_nonvacuous : ∃ (B : Finset Z) (L : ℝ) (M : ℕ) (_ : ℝ), Big B L M :=
  ⟨B3, 2 * π, 1, 1, B3_big⟩
theorem ground_energy_attained_nonvacuous : ∃ (B : Finset Z) (L : ℝ) (M : ℕ) (_ _ _ : ℝ), Big B L M :=
  ⟨B3, 2 * π, 1, 1, 0, 1, B3_big⟩
theorem interaction_derivative_nonvacuous : ∃ (B : Finset Z) (L m : ℝ) (M : ℕ), 0 < L ∧ 0 < m ∧ Big B L M :=
  ⟨B3, 2 * π, 1, 1, by have := pi_pos; positivity, one_pos, B3_big⟩
theorem first_order_is_eq4_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m := ⟨1 / 2, 1, by norm_num, le_rfl, one_pos⟩

lemma one_zero : Q (2 * π) 1 1 0 0 (Psi one) = 0 := by
  rw [Q_zero]
  have : Free.free (2 * π) 1 0 (Psi one) = 2 * Energy (2 * π) 1 0 one := Free.free_psi one_lowest.1
  rw [this, one_energy, mul_zero]
/-- Two electrons, `ε = 0`: the least energy without interaction is `0`, reached exactly at the phases times the
determinant with both electrons in the plane wave `0`. -/
theorem noninteracting_ground_instance : Q (2 * π) 1 1 0 0 (Psi one) = 0 ∧
    ∀ Ψ : (El (Ne (2 * π)) → S) → ℂ, State B3 Ψ → 0 ≤ Q (2 * π) 1 1 0 0 Ψ ∧
      (Q (2 * π) 1 1 0 0 Ψ = 0 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Ψ x = c * Psi one x) := by
  refine ⟨one_zero, ?_⟩
  obtain ⟨ε0, e0, h⟩ := noninteracting_ground B3 (2 * π) 1 1 B3_big
  have := ((h 0 (by rwa [abs_zero])).2 one one_lowest).2
  rwa [one_zero] at this
/-- The same: the ground energy at `lam = 0` is `0`. -/
theorem ground_energy_attained_instance : E B3 (2 * π) 1 1 0 0 = 0 := by
  obtain ⟨Ψ, s, e, le⟩ := ground_energy_attained B3 (2 * π) 1 1 0 0 B3_big
  obtain ⟨ε0, e0, h⟩ := noninteracting_ground B3 (2 * π) 1 1 B3_big
  have k := (h 0 (by rwa [abs_zero])).2 one one_lowest
  have a := le _ k.1
  have b := (k.2 Ψ s).1
  rw [one_zero] at a b
  rw [← e] at b
  exact le_antisymm a b

lemma one_dm (a b : Z) : dm one a b = if a = (0, 0, 0) ∧ b = (0, 0, 0) then 1 else 0 := by
  unfold dm one
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Ne_one, one_smul]
  by_cases h : a = (0, 0, 0) <;> by_cases h' : b = (0, 0, 0) <;> simp [h, h']
/-- Two electrons of opposite spin in the plane wave `0`, `L = 2π`, `m = 1`: one pair with `v(0) = 4π`, so by hand the
derivative is `4π/(2π)³ = 1/(2π²)`. -/
theorem interaction_derivative_instance : HasDerivAt (E B3 (2 * π) 1 1 0) (1 / (2 * π ^ 2)) 0 := by
  have p := pi_pos
  obtain ⟨ε0, e0, h⟩ := interaction_derivative B3 (2 * π) 1 1 (by positivity) one_pos B3_big
  have d := (h 0 (by rwa [abs_zero]) one one_lowest).1
  have v0 : v 1 (pt (2 * π) (0, 0, 0)) = 4 * π := by simp [v, nsq, pt]
  have dr : Direct (2 * π) 1 (dm one) = 8 * π / (2 * π) ^ 6 := by
    unfold Direct
    rw [tsum_eq_single (0, 0, 0) fun q hq => ?_, v0]
    · have : dens (2 * π) (dm one) (0, 0, 0) = ((2 / (2 * π) ^ 3 : ℝ) : ℂ) := by
        unfold dens
        rw [tsum_eq_single (0, 0, 0) fun a ha => by rw [one_dm, ite_eq_right fun h => ha h.2], one_dm]
        push_cast; simp
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp; norm_num
    · have : ∀ a, dm one (a + q) a = 0 := fun a => by
        rw [one_dm]
        refine ite_eq_right fun ⟨h1, h2⟩ => hq ?_
        rw [h2] at h1; exact (zero_add q).symm.trans h1
      unfold dens
      simp_rw [this]; simp
  have x : Ex (2 * π) 1 (dm one) = -(4 * π) / (2 * π) ^ 6 := by
    unfold Ex
    rw [tsum_eq_single ((0, 0, 0), (0, 0, 0), (0, 0, 0)) fun q hq => ?_]
    · unfold ExTerm
      simp only [one_dm, v, nsq, pt]
      norm_num
      field_simp
    · obtain ⟨a, b, c⟩ := q
      unfold ExTerm
      simp only [one_dm]
      by_cases h1 : a = (0, 0, 0) ∧ b = (0, 0, 0)
      · by_cases h2 : c = (0, 0, 0)
        · exact absurd (by rw [h1.1, h1.2, h2]) hq
        · simp [h2]
      · rw [ite_eq_right h1]; simp
  convert d using 1
  rw [dr, x]
  field_simp; norm_num

/-- At `k = 1/2`, `m = 1`, with any admissible sets of plane waves. -/
theorem first_order_is_eq4_instance : ∃ X1 : ℝ,
    Tendsto (fun η : ℝ => R11.E11.Final.Pi1 (1 / 2) 1 (η * Complex.I)) (𝓝[>] 0) (𝓝 (X1 : ℂ)) :=
  (first_order_is_eq4 (1 / 2) 1 (by norm_num) le_rfl one_pos).imp fun _ h => h.1
/-- Two electrons, `k = 1`, `m = 1`: the `ε²` coefficient of the exchange part of the first-order ground energy per
volume is `-1/π⁵` (the hand value of `expands_iff_instance`, mybihdys-3n99sy). -/
theorem two_electrons_response (φ : ℝ → Fin (Ne (2 * π)) → Z → ℂ) (hφ : ∀ᶠ ε in 𝓝 0, Lowest B3 (2 * π) 1 ε (φ ε)) :
    Tendsto (fun ε => (Xc B3 (2 * π) 1 1 ε (φ ε) - Xc B3 (2 * π) 1 1 0 (φ 0)) / ε ^ 2) (𝓝[≠] 0) (𝓝 (-(1 / π ^ 5))) := by
  have p := pi_pos
  exact second (by positivity) one_pos one_pos B3_big
    ((R13.E13B.Reader.expands_iff (by positivity) one_pos one_pos B3_big _ _).1 R13.E13B.Reader.expands_iff_instance) hφ
end R15.X15C.Reader
#print axioms R15.X15C.Reader.noninteracting_ground
#print axioms R15.X15C.Reader.ground_energy_attained
#print axioms R15.X15C.Reader.interaction_derivative
#print axioms R15.X15C.Reader.first_order_is_eq4
#print axioms R15.X15C.Reader.two_electrons_response