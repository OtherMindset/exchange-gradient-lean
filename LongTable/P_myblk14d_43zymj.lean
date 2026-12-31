import LongTable.P_myblexrx_fxi0w5
/-!
Exchange gradient, E14A file 4 of 4. The exchange term `Ex` whose response is Eq. (4) of arXiv:1506.08342v2 (Lean:
mybihdys-3n99sy) is the exchange part of the expectation of the pair interaction in a determinant. `2N` electrons in a
periodic box of side `L`, two of opposite spin in each of `N` orthonormal orbitals; pair interaction with Fourier
transform `4π/(q² + m²)`, `m > 0`. All sums run over all plane waves; orbitals in finitely many plane waves are a special
case (`orbitals_of_finite`). Everything in the statements is defined here, except `R11.E11.Final.Pi1` (the integral of
Eq. (4), as transcribed in myb43i2l-d2o0wy) and the names of mybihdys-3n99sy in `same_definitions`.
Units: `ħ = mass = e² = k_F = 1`.
Not machine-checked: that functions of plane-wave and spin labels are wave functions of position and spin (Fourier
series), and that the first-order change of the ground energy in the interaction is this expectation.
-/
open Filter Topology Real
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
namespace R14.E14A.Reader

/-! ### Definitions: the box, as in R13.E13B.Reader (see `same_definitions`) -/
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
/-- The functional `Ex` whose response is Eq. (4) in R13.E13B.Reader. -/
def Ex (L m : ℝ) (γ : Z → Z → ℂ) : ℝ := -(1 / L ^ 3) ^ 2 * (∑' p, ExTerm L m γ p).re

/-! ### Definitions: `2N` electrons and their interaction -/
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
/-- The pair interaction `∑_{i<j} w(r_i - r_j)`, `w(r) = L⁻³ ∑_q v(q) exp(i q·r)`, on functions of plane-wave and
spin labels: `exp(i q·r)` takes plane wave `a - q` to `a`. Each pair is counted once. -/
def W (L m : ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) (x : El N → S) : ℂ :=
  1 / (L : ℂ) ^ 3 * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), ∑' q, (v m (pt L q) : ℂ) * Ψ (move x i j q)
/-- Expectation `⟨Ψ, W Ψ⟩`: the sum over all plane waves and spins of all electrons. -/
def Mean (L m : ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) : ℂ := ∑' x, conj (Ψ x) * W L m Ψ x
/-- Fourier coefficient of the density of both spins: the density is `∑_q dens L γ q · exp(i q·r)`. -/
def dens (L : ℝ) (γ : Z → Z → ℂ) (q : Z) : ℂ := 2 / (L : ℂ) ^ 3 * ∑' a, γ (a + q) a
/-- Direct (Hartree) energy per volume: `½ ∑_q v(q) |n_q|²`. -/
def Direct (L m : ℝ) (γ : Z → Z → ℂ) : ℝ := 1 / 2 * ∑' q, v m (pt L q) * ‖dens L γ q‖ ^ 2

/-- Electron `i` had momentum higher by `q`; spins as they are. -/
def lift {N : ℕ} (x : El N → S) (i : El N) (q : Z) (e : El N) : S := (if e = i then (x e).1 + q else (x e).1, (x e).2)

/-! ### Definitions: the response, as in R13.E13B.Reader, but with the exchange energy taken from `Mean` -/
/-- Label of the wave vector `k = 2πM/L` of the potential. -/
def kv (M : ℕ) : Z := (0, 0, (M : ℤ))
/-- Expectation of `p²/2 + ε · 2cos(k z)` for one spin. -/
def Energy (L : ℝ) (M : ℕ) (ε : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : ℝ :=
  ∑ i, ∑' a, (nsq (pt L a) / 2 * ‖φ i a‖ ^ 2 + ε * (2 * (conj (φ i a) * φ i (a + kv M)).re))
/-- Number of plane waves with `|p| < 1`: the number of electrons per spin. -/
def Ne (L : ℝ) : ℕ := Nat.card {a : Z // nsq (pt L a) < 1}
/-- Orbitals of lowest energy. -/
def Ground (L : ℝ) (M : ℕ) (ε : ℝ) (φ : Fin (Ne L) → Z → ℂ) : Prop :=
  Orbitals L φ ∧ ∀ φ' : Fin (Ne L) → Z → ℂ, Orbitals L φ' → Energy L M ε φ ≤ Energy L M ε φ'
/-- Exchange energy per volume: the expectation of the interaction in the determinant, less the direct energy. -/
def Exch (L m : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : ℝ := (Mean L m (Psi φ) / (L : ℂ) ^ 3).re - Direct L m (dm φ)
/-- For all lowest orbitals `φ ε` the exchange energy per volume changes by `E ε² + o(ε²)`, and the density has the
term `(D ε + o(ε)) exp(-i k z)`. -/
def Expands (L : ℝ) (M : ℕ) (m E D : ℝ) : Prop :=
  ∀ φ : ℝ → Fin (Ne L) → Z → ℂ, (∀ ε, Ground L M ε (φ ε)) →
    Tendsto (fun ε => (Exch L m (φ ε) - Exch L m (φ 0)) / ε ^ 2) (𝓝[≠] 0) (𝓝 E) ∧
    Tendsto (fun ε : ℝ => dens L (dm (φ ε)) (-kv M) / ε) (𝓝[≠] 0) (𝓝 (D : ℂ))
/-- `X1`, `X0` are the limits of these coefficients for boxes of side `2πj/k`, `j → ∞`. -/
def Response (k m X1 X0 : ℝ) : Prop := ∃ E D : ℕ → ℝ,
  (∀ j : ℕ, 0 < j → Expands (2 * π * j / k) j m (E j) (D j)) ∧ Tendsto E atTop (𝓝 X1) ∧ Tendsto D atTop (𝓝 X0)

/-! ### Theorems -/
variable {L m : ℝ} {N : ℕ} {φ : Fin N → Z → ℂ}

/-- The definitions shared with R13.E13B.Reader (mybihdys-3n99sy) are the same. -/
theorem same_definitions (L m : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) :
    (Orbitals L φ ↔ R13.E13B.Reader.Orbitals L φ) ∧ dm φ = R13.E13B.Reader.dm φ ∧
    Ex L m (dm φ) = R13.E13B.Reader.Ex L m (R13.E13B.Reader.dm φ) := ⟨Iff.rfl, rfl, rfl⟩

lemma core (L0 : 0 < L) (m0 : 0 < m) (h : Orbitals L φ) :
    HasSum (fun x => conj (Psi φ x) * W L m (Psi φ) x) ((L ^ 3 * (Direct L m (dm φ) + Ex L m (dm φ)) : ℝ) : ℂ) ∧
    Summable (ExTerm L m (dm φ)) ∧ Summable fun q => v m (pt L q) * ‖dens L (dm φ) q‖ ^ 2 :=
  Waves.core (φ := φ) h L0 m0

/-- **The interaction energy of the determinant.** Per volume, the expectation of the pair interaction is the direct
energy of the density plus the exchange term. -/
theorem interaction_energy (L0 : 0 < L) (m0 : 0 < m) (h : Orbitals L φ) :
    Mean L m (Psi φ) / (L : ℂ) ^ 3 = ((Direct L m (dm φ) + Ex L m (dm φ) : ℝ) : ℂ) := by
  have l : (L : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 L0.ne')
  unfold Mean
  rw [(core L0 m0 h).1.tsum_eq, div_eq_iff l]; push_cast; ring

/-- Orbitals in a finite set `B` of plane waves, orthonormal there, are `Orbitals`. -/
theorem orbitals_of_finite (L : ℝ) (B : Finset Z) (hB : ∀ i, ∀ a ∉ B, φ i a = 0)
    (on : ∀ i j, ∑ a ∈ B, conj (φ i a) * φ j a = if i = j then 1 else 0) : Orbitals L φ :=
  ⟨fun i => ⟨summable_of_ne_finset_zero (s := B) fun a ha => by rw [hB i a ha]; simp,
    summable_of_ne_finset_zero (s := B) fun a ha => by rw [hB i a ha]; simp⟩, fun i j => by
    rw [← on i j]; exact tsum_eq_sum fun a ha => by rw [hB i a ha]; simp⟩

lemma move_summable (m0 : 0 < m) (h : Orbitals L φ) (x : El N → S) {i j : El N} (ij : i ≠ j) :
    Summable fun q => (v m (pt L q) : ℂ) * Psi φ (move x i j q) := by
  have vb : ∀ q, ‖(v m (pt L q) : ℂ)‖ ≤ 4 * π / m ^ 2 := fun q => by
    have n : 0 ≤ nsq (pt L q) := by unfold nsq; positivity
    have p := pi_pos
    rw [Complex.norm_real, Real.norm_of_nonneg (by unfold v; positivity)]
    unfold v
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have sq1 : ∀ (o : El N) (a : Z) (s : Fin 2), Summable fun q => ‖so φ o (a - q, s)‖ ^ 2 := fun o a s => by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun q => ?_)
      ((Equiv.subLeft a).summable_iff.2 (h.1 (finProdFinEquiv.symm o).1).1)
    unfold so; dsimp only [Function.comp, Equiv.subLeft_apply]
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
  have sq2 : ∀ (o : El N) (a : Z) (s : Fin 2), Summable fun q => ‖so φ o (a + q, s)‖ ^ 2 := fun o a s => by
    refine ((Equiv.neg Z).summable_iff.1 ((sq1 o a s).congr fun q => ?_))
    simp [sub_eq_add_neg]
  refine Summable.of_norm_bounded (g := fun q => 4 * π / m ^ 2 * ‖Psi φ (move x i j q)‖) ?_ fun q => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (vb q) (norm_nonneg _)
  refine Summable.mul_left _ (Summable.norm ?_)
  unfold Psi
  refine Summable.mul_left _ ?_
  simp_rw [Matrix.det_apply']
  refine summable_sum fun σ _ => Summable.mul_left _ ?_
  have e : ∀ q, ∏ e, Matrix.of (fun o e => so φ o (move x i j q e)) (σ e) e =
      (so φ (σ i) ((x i).1 - q, (x i).2) * so φ (σ j) ((x j).1 + q, (x j).2)) *
        ∏ e ∈ (Finset.univ.erase i).erase j, so φ (σ e) (x e) := fun q => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨ij.symm, Finset.mem_univ j⟩), mul_assoc]
    congr 1
    · simp [move]
    · congr 1
      · simp [move, ij.symm]
      · refine Finset.prod_congr rfl fun e he => ?_
        have a := Finset.ne_of_mem_erase he
        have b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he)
        simp [move, a, b]
  simp_rw [e]
  refine Summable.mul_right _ (Summable.of_norm_bounded (((sq1 (σ i) (x i).1 (x i).2).add
    (sq2 (σ j) (x j).1 (x j).2)).div_const 2) fun q => ?_)
  rw [norm_mul]
  nlinarith [sq_nonneg (‖so φ (σ i) ((x i).1 - q, (x i).2)‖ - ‖so φ (σ j) ((x j).1 + q, (x j).2)‖)]

/-- Every infinite sum in `interaction_energy` converges absolutely: over the configurations, over the momentum
transfers in `W`, over the labels in `Ex` and over the wave vectors in `Direct`. -/
theorem sums_converge (L0 : 0 < L) (m0 : 0 < m) (h : Orbitals L φ) :
    Summable (fun x => conj (Psi φ x) * W L m (Psi φ) x) ∧
    (∀ x i j, i ≠ j → Summable fun q => (v m (pt L q) : ℂ) * Psi φ (move x i j q)) ∧
    Summable (ExTerm L m (dm φ)) ∧ Summable fun q => v m (pt L q) * ‖dens L (dm φ) q‖ ^ 2 :=
  ⟨(core L0 m0 h).1.summable, fun x _ _ ij => move_summable m0 h x ij, (core L0 m0 h).2⟩

/-- Exchanging the electrons by a permutation `σ` multiplies the determinant by the sign of `σ`. -/
theorem antisymmetric (φ : Fin N → Z → ℂ) (σ : Equiv.Perm (El N)) (x : El N → S) :
    Psi φ (fun e => x (σ e)) = ((σ.sign : ℤ) : ℂ) * Psi φ x := by
  unfold Psi
  have := Matrix.det_permute' σ (Matrix.of fun o e => so φ o (x e))
  rw [show (Matrix.of fun o e => so φ o (x (σ e))) = (Matrix.of fun o e => so φ o (x e)).submatrix id σ from rfl, this]
  ring

/-- The interaction takes antisymmetric functions to antisymmetric functions. -/
theorem interaction_antisymmetric (L m : ℝ) (Ψ : (El N → S) → ℂ)
    (h : ∀ (σ : Equiv.Perm (El N)) (x : El N → S), Ψ (fun e => x (σ e)) = ((σ.sign : ℤ) : ℂ) * Ψ x)
    (σ : Equiv.Perm (El N)) (x : El N → S) :
    W L m Ψ (fun e => x (σ e)) = ((σ.sign : ℤ) : ℂ) * W L m Ψ x := by
  let g : (El N → S) → El N → El N → ℂ := fun x i j => ∑' q, (v m (pt L q) : ℂ) * Ψ (move x i j q)
  have sym : ∀ x i j, i ≠ j → g x i j = g x j i := fun x i j ij => by
    simp only [g]
    rw [← (Equiv.neg Z).tsum_eq]
    refine tsum_congr fun q => ?_
    rw [Equiv.neg_apply, show move x i j (-q) = move x j i q from Waves.move_neg x ij q,
      show v m (pt L (-q)) = v m (pt L q) from Waves.v_neg q]
  have w : ∀ x, W L m Ψ x = 1 / (L : ℂ) ^ 3 * (1 / 2 * ∑ i, ∑ j ∈ Finset.univ.erase i, g x i j) := fun x => by
    rw [Waves.pairs _ (sym x)]; unfold W; ring
  have c : ∀ i j, g (fun e => x (σ e)) i j = ((σ.sign : ℤ) : ℂ) * g x (σ i) (σ j) := fun i j => by
    simp only [g]
    rw [← tsum_mul_left]
    refine tsum_congr fun q => ?_
    have : move (fun e => x (σ e)) i j q = fun e => move x (σ i) (σ j) q (σ e) := by
      funext e; simp only [move, σ.injective.eq_iff]
    rw [this, h]; ring
  have r : ∑ i, ∑ j ∈ Finset.univ.erase i, g x (σ i) (σ j) = ∑ i, ∑ j ∈ Finset.univ.erase i, g x i j := by
    rw [← Equiv.sum_comp σ fun i => ∑ j ∈ Finset.univ.erase i, g x i j]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_bij (fun j _ => σ j) (fun j hj => ?_) (fun _ _ _ _ e => σ.injective e)
      (fun j hj => ⟨σ⁻¹ j, ?_, by simp⟩) fun _ _ => rfl
    · exact Finset.mem_erase.2 ⟨fun e => Finset.ne_of_mem_erase hj (σ.injective e), Finset.mem_univ _⟩
    · refine Finset.mem_erase.2 ⟨fun e => Finset.ne_of_mem_erase hj ?_, Finset.mem_univ _⟩
      rw [← e]; simp
  rw [w, w]
  simp_rw [c, ← Finset.mul_sum]
  rw [r]; ring

/-- The determinant of orthonormal orbitals is normalised. -/
theorem normalised (h : Orbitals L φ) : HasSum (fun x => ‖Psi φ x‖ ^ 2) 1 := by
  have t := (Slater.norm_rule (fun o => (Waves.so_one (φ := φ) h o).summable) (Waves.so_on (φ := φ) h)).mul_left
    (((1 / √((N * 2).factorial : ℝ) : ℝ) : ℂ) * ((1 / √((N * 2).factorial : ℝ) : ℝ) : ℂ))
  rw [Waves.cc] at t
  have u := Complex.hasSum_re t
  rw [Complex.one_re] at u
  refine u.congr_fun fun x => ?_
  have : ((‖Psi φ x‖ ^ 2 : ℝ) : ℂ) = conj (Psi φ x) * Psi φ x := by rw [Complex.conj_mul']; push_cast; rfl
  rw [← Complex.ofReal_re (‖Psi φ x‖ ^ 2), this]
  congr 1
  rw [show Psi φ x = _ from Waves.psi_eq (φ := φ) x, map_mul, Complex.conj_ofReal]; ring

/-- `dens` is the density: its value at `q` is the expectation of `L⁻³ ∑_i exp(-i q·r_i)` in the determinant. -/
theorem density_is_expectation (h : Orbitals L φ) (q : Z) :
    HasSum (fun x => conj (Psi φ x) * (1 / (L : ℂ) ^ 3 * ∑ i, Psi φ (lift x i q))) (dens L (dm φ) q) := by
  set c : ℂ := ((1 / √((N * 2).factorial : ℝ) : ℝ) : ℂ) with hc
  have t := (Slater.one_body (ψ := Waves.so φ) (α := Waves.sh φ q) (fun o => (Waves.so_one h o).summable)
    (Waves.so_on h) (fun o => (Waves.sh_one h _ o).summable)).mul_left (1 / (L : ℂ) ^ 3 * (c * c))
  convert t using 1
  · funext x
    have e : ∀ i, Psi φ (lift x i q) = c * Slater.amp (Slater.act1 (Waves.so φ) (Waves.sh φ q) i) x := fun i => by
      unfold Psi Slater.amp
      congr 2
      ext o e
      simp only [Matrix.of_apply, Slater.act1, lift]
      split_ifs <;> rfl
    simp_rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Psi φ x = _ from Waves.psi_eq (φ := φ) x, ← hc, map_mul, hc, Complex.conj_ofReal]; ring
  · have d : ∑ o : El N, Slater.ov (Waves.so φ o) (Waves.sh φ q o) = 2 * Waves.D φ q := by
      simp_rw [Waves.ov_sh h, ite_eq_left]
      rw [Waves.sum_el fun o => Waves.A φ q o.1 o.1, Waves.D, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (two_mul _).symm
    have k := Waves.cc (N := N)
    rw [← hc] at k
    have dd : ∑' a, dm φ (a + q) a = Waves.D φ q := Waves.D_eq h q
    unfold dens
    rw [d, dd]
    calc _ = 2 / (L : ℂ) ^ 3 * Waves.D φ q * (c * c * ((Fintype.card (El N)).factorial : ℂ)) := by rw [k, mul_one]
      _ = _ := by ring

lemma expands_iff (L0 : 0 < L) (m0 : 0 < m) (M : ℕ) (E D : ℝ) :
    Expands L M m E D ↔ R13.E13B.Reader.Expands L M m E D := by
  have x : ∀ φ : Fin (Ne L) → Z → ℂ, Orbitals L φ → Exch L m φ = R13.E13B.Reader.Ex L m (R13.E13B.Reader.dm φ) :=
    fun φ h => by
      unfold Exch
      rw [interaction_energy L0 m0 h, Complex.ofReal_re, add_sub_cancel_left]; rfl
  have r : ∀ φ : Fin (Ne L) → Z → ℂ, dens L (dm φ) (-kv M) = R13.E13B.Reader.rho L M (R13.E13B.Reader.dm φ) := fun φ => by
    unfold dens R13.E13B.Reader.rho
    rw [← (Equiv.addRight (kv M)).tsum_eq]
    congr 1
    refine tsum_congr fun a => ?_
    simp only [Equiv.coe_addRight, add_neg_cancel_right]; rfl
  refine forall₂_congr fun φ h => ?_
  simp_rw [x _ (h _).1, r]; rfl

/-- **The exchange response of the interacting determinant is Eq. (4).** Take the determinant of lowest one-body
energy in the potential `2ε cos(kz)`, with all plane waves; subtract the direct energy from the expectation of the pair
interaction. The `ε²` coefficient per volume has a unique infinite-volume limit `X1`, the limit of `Pi1`. -/
theorem response_is_eq4 {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    ∃ X1 X0 : ℝ, (∀ a b, Response k m a b ↔ a = X1 ∧ b = X0) ∧
      Tendsto (fun η : ℝ => R11.E11.Final.Pi1 k m (η * Complex.I)) (𝓝[>] 0) (𝓝 (X1 : ℂ)) ∧
      X0 = -((1 / 2 + (1 - k ^ 2 / 4) / (2 * k) * log ((2 + k) / (2 - k))) / π ^ 2) := by
  obtain ⟨X1, X0, h, t⟩ := R13.E13B.Reader.response_is_eq4 k0 k1 m0
  refine ⟨X1, X0, fun a b => Iff.trans ?_ (h a b), t⟩
  refine exists₂_congr fun E D => and_congr_left fun _ => forall₂_congr fun j j0 => expands_iff ?_ m0 _ _ _
  have : (0:ℝ) < j := Nat.cast_pos.2 j0
  have := pi_pos
  positivity

/-! ### Witnesses -/
/-- Two orbitals: the plane waves with labels `(0,0,0)` and `(0,0,1)`. -/
def two (i : Fin 2) (a : Z) : ℂ := if a = (0, 0, ((i : ℕ) : ℤ)) then 1 else 0
theorem two_orbitals (L : ℝ) : Orbitals L two := by
  refine orbitals_of_finite L {(0, 0, 0), (0, 0, 1)} (fun i a ha => ?_) fun i j => ?_
  · unfold two
    refine ite_eq_right fun e => ha ?_
    subst e; fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp [two]

theorem interaction_energy_nonvacuous : ∃ (L m : ℝ) (N : ℕ) (φ : Fin N → Z → ℂ), 0 < L ∧ 0 < m ∧ Orbitals L φ :=
  ⟨1, 1, 2, two, one_pos, one_pos, two_orbitals 1⟩
theorem sums_converge_nonvacuous : ∃ (L m : ℝ) (N : ℕ) (φ : Fin N → Z → ℂ), 0 < L ∧ 0 < m ∧ Orbitals L φ :=
  interaction_energy_nonvacuous
theorem normalised_nonvacuous : ∃ (L : ℝ) (N : ℕ) (φ : Fin N → Z → ℂ), Orbitals L φ := ⟨1, 2, two, two_orbitals 1⟩
theorem density_is_expectation_nonvacuous : ∃ (L : ℝ) (N : ℕ) (φ : Fin N → Z → ℂ) (_ : Z), Orbitals L φ :=
  ⟨1, 2, two, 0, two_orbitals 1⟩
theorem interaction_antisymmetric_nonvacuous : ∃ (N : ℕ) (_ _ : ℝ) (Ψ : (El N → S) → ℂ) (_ : Equiv.Perm (El N))
    (_ : El N → S), ∀ (σ : Equiv.Perm (El N)) (x : El N → S), Ψ (fun e => x (σ e)) = ((σ.sign : ℤ) : ℂ) * Ψ x :=
  ⟨2, 1, 1, Psi two, 1, fun _ => 0, antisymmetric two⟩
theorem orbitals_of_finite_nonvacuous : ∃ (N : ℕ) (φ : Fin N → Z → ℂ) (_ : ℝ) (B : Finset Z),
    (∀ i, ∀ a ∉ B, φ i a = 0) ∧ ∀ i j, ∑ a ∈ B, conj (φ i a) * φ j a = if i = j then 1 else 0 :=
  ⟨0, fun _ _ => 0, 1, ∅, fun i => i.elim0, fun i => i.elim0⟩
theorem response_is_eq4_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m := ⟨1 / 2, 1, by norm_num, le_rfl, one_pos⟩

lemma two_dm (a b : Z) : dm two a b = if a = b ∧ (a = (0, 0, 0) ∨ a = (0, 0, 1)) then 1 else 0 := by
  unfold dm two
  rw [Fin.sum_univ_two]
  by_cases h0 : a = (0, 0, 0)
  · subst h0; by_cases h : b = (0, 0, 0)
    · subst h; simp
    · simp [h, Ne.symm h]
  · by_cases h1 : a = (0, 0, 1)
    · subst h1; by_cases h : b = (0, 0, 1)
      · subst h; simp
      · simp [h, Ne.symm h]
    · simp [h0, h1]

lemma two_trace : ∑' a, dm two (a + 0) a = 2 := by
  rw [tsum_eq_sum (s := {(0, 0, 0), (0, 0, 1)}) fun a ha => ?_]
  · rw [Finset.sum_pair (by decide), two_dm, two_dm]; norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [two_dm, add_zero, ite_eq_right fun h => ha h.2]

/-- Four electrons in the box of side `2π`, `m = 1`: both spins in the plane waves `0` and `(0,0,1)`. By hand: six
pairs with `v(0) = 4π`, less two pairs of equal spin with `v(1) = 2π`, over `(2π)³`: `20π/(2π)³ = 5/(2π²)`. -/
theorem interaction_energy_instance : Mean (2 * π) 1 (Psi two) = ((5 / (2 * π ^ 2) : ℝ) : ℂ) := by
  have p := pi_pos
  have h := interaction_energy (L := 2 * π) (m := 1) (by positivity) one_pos (two_orbitals _)
  have d : Direct (2 * π) 1 (dm two) = 32 * π / (2 * π) ^ 6 := by
    unfold Direct
    rw [tsum_eq_single 0 fun q hq => ?_]
    · unfold dens
      rw [two_trace]
      have : ‖2 / ((2 * π : ℝ) : ℂ) ^ 3 * 2‖ = 4 / (2 * π) ^ 3 := by
        rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_ofNat]
        ring
      rw [this]
      simp only [v, nsq, pt, Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
      field_simp; norm_num
    · have : ∀ a, dm two (a + q) a = 0 := fun a => by
        rw [two_dm, ite_eq_right fun h => hq (by simpa using h.1)]
      unfold dens
      simp_rw [this]; simp
  have x : Ex (2 * π) 1 (dm two) = -(12 * π) / (2 * π) ^ 6 := by
    let T : Finset Z := {(0, 0, 0), (0, 0, 1)}
    have mem : ∀ a, a ∉ T → ∀ b, dm two a b = 0 := fun a ha b => by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
      rw [two_dm, ite_eq_right fun h => ha h.2]
    have s : ∑' q, ExTerm (2 * π) 1 (dm two) q = ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ExTerm (2 * π) 1 (dm two) (a, b, c) := by
      rw [tsum_eq_sum (s := T ×ˢ (T ×ˢ T)) fun q hq => ?_]
      · simp_rw [Finset.sum_product]
      · obtain ⟨a, b, c⟩ := q
        unfold ExTerm
        dsimp only
        by_cases ha : a ∈ T
        · by_cases hc : c ∈ T
          · have hb : b ∉ T := fun hb => hq (Finset.mem_product.2 ⟨ha, Finset.mem_product.2 ⟨hb, hc⟩⟩)
            rw [two_dm a b, ite_eq_right fun h : a = b ∧ _ => hb (h.1 ▸ ha), zero_mul, mul_zero]
          · rw [mem c hc, map_zero, mul_zero, mul_zero]
        · rw [mem a ha, zero_mul, mul_zero]
    have one : 2 * π / (2 * π) = 1 := div_self (by positivity)
    unfold Ex
    rw [s]
    simp only [T, Finset.sum_pair (show ((0, 0, 0) : Z) ≠ (0, 0, 1) by decide), ExTerm, two_dm, v, nsq, pt, one]
    norm_num
    field_simp; norm_num
  rw [d, x, div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (by positivity)))] at h
  rw [h, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  field_simp; norm_num

/-- At `k = 1/2`, `m = 1` the density response is Lindhard's value. -/
theorem response_is_eq4_instance : ∃ X1 : ℝ, Response (1 / 2) 1 X1 (-((1 / 2 + 15 / 16 * log (5 / 3)) / π ^ 2)) := by
  obtain ⟨X1, X0, h, -, e⟩ := response_is_eq4 (k := 1 / 2) (m := 1) (by norm_num) le_rfl one_pos
  refine ⟨X1, (h _ _).2 ⟨rfl, ?_⟩⟩
  rw [e]; norm_num
/-- For the four electrons the terms of `Ex` are summable. -/
theorem sums_converge_instance : Summable (ExTerm (2 * π) 1 (dm two)) :=
  (sums_converge (by have := pi_pos; positivity) one_pos (two_orbitals _)).2.2.1
/-- Two electrons in the same state: the determinant vanishes. -/
theorem antisymmetric_instance : Psi two (fun _ => (0, 0)) = 0 := by
  have h := antisymmetric two (Equiv.swap 0 1) fun _ => (0, 0)
  rw [Equiv.Perm.sign_swap (by decide)] at h
  have : (2:ℂ) * Psi two (fun _ => (0, 0)) = 0 := by
    rw [two_mul]; nth_rewrite 1 [h]; simp
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero
/-- The probabilities of all configurations of the four electrons sum to 1. -/
theorem normalised_instance : ∑' x, ‖Psi two x‖ ^ 2 = 1 := (normalised (two_orbitals 1)).tsum_eq
/-- The four electrons again: `dens` at `q = 0` is the number of electrons over the volume, `4/L³`. -/
theorem density_is_expectation_instance : HasSum (fun x => conj (Psi two x) * (1 / ((1:ℝ) : ℂ) ^ 3 *
    ∑ i, Psi two (lift x i 0))) 4 := by
  convert density_is_expectation (two_orbitals 1) 0 using 1
  unfold dens; rw [two_trace]; norm_num
end R14.E14A.Reader
#print axioms R14.E14A.Reader.interaction_energy
#print axioms R14.E14A.Reader.sums_converge
#print axioms R14.E14A.Reader.antisymmetric
#print axioms R14.E14A.Reader.interaction_antisymmetric
#print axioms R14.E14A.Reader.normalised
#print axioms R14.E14A.Reader.density_is_expectation
#print axioms R14.E14A.Reader.response_is_eq4