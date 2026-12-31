import LongTable.P_mybqf15j_l6pwk4
import LongTable.P_myboh404_ui2ndi
import LongTable.P_myborkd4_7agp1l
/-!
Exchange gradient, Z17D file 4 of 4 (reader's form). The first-order ground energy of `2N` interacting electrons in a
periodic box with ALL plane waves at once, for the screened interaction `4π/(q² + m²)` and for the bare one `4π/q²`.
For small `ε`: (1) without interaction the ground states are the phases times the determinant of lowest orbitals;
(2) with `lam` times the interaction the energy is bounded below for small `|lam|`, and its infimum has at `lam = 0` the
(two-sided) derivative `L³ (Direct + Ex)`; (3), (4) that derivative per volume, less the direct energy, has an `ε²`
coefficient whose infinite-volume limit is the static limit of the integral of Eq. (4) of arXiv:1506.08342v2.
States admitted: square-summable antisymmetric functions of the plane waves and spins of `2N` electrons, norm 1, finite
kinetic energy (`State`). Everything in the statements is defined here, except the transcriptions of Eq. (4),
`R11.E11.Final.Pi1` (screened, myb43i2l-d2o0wy) and `R16.Y16A.Reader.Pi1` (bare), and the closed form
`R16.Y16A.Reader.I` (both myborkd4-7agp1l). Definitions up to `Ground` repeat R14.E14A.Reader (myblk14d-43zymj), with a
general interaction `w`. Units: `ħ = mass = e² = k_F = 1`.
Not machine-checked: that functions of plane-wave and spin labels are wave functions of position and spin (Fourier
series). Not shown: that the infimum is attained for `lam ≠ 0`.
-/
open Filter Topology Real
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
namespace R17.Z17D.Reader

/-! ### Definitions: the box, the interaction and the determinant -/
/-- Momentum space, third component along the wave vector. -/
abbrev P := (ℝ × ℝ) × ℝ
/-- Labels of the plane waves of a periodic cube: all of them. -/
abbrev Z := ℤ × ℤ × ℤ
/-- `|p|²`. -/
def nsq (p : P) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
/-- The momentum `2π a/L`. -/
def pt (L : ℝ) (a : Z) : P := ((2 * π / L * a.1, 2 * π / L * a.2.1), 2 * π / L * a.2.2)
/-- Fourier transform of the screened interaction `exp(-m r)/r`. -/
def yuk (m : ℝ) (p : P) : ℝ := 4 * π / (nsq p + m ^ 2)
/-- Fourier transform of the bare interaction `1/r`, with the number `c` at `p = 0` (`c = 0`: neutralising background). -/
def bare (c : ℝ) (p : P) : ℝ := if p = 0 then c else 4 * π / nsq p
/-- The interactions covered. -/
def Coulomb (w : P → ℝ) : Prop := (∃ m, 0 < m ∧ w = yuk m) ∨ ∃ c, 0 ≤ c ∧ w = bare c
/-- `N` orthonormal orbitals with finite kinetic energy; `φ i a` is the coefficient of plane wave `a` in orbital `i`. -/
def Orbitals (L : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : Prop :=
  (∀ i, Summable (fun a => ‖φ i a‖ ^ 2) ∧ Summable fun a => nsq (pt L a) / 2 * ‖φ i a‖ ^ 2) ∧
  ∀ i j, ∑' a, conj (φ i a) * φ j a = if i = j then 1 else 0
/-- One-body density matrix for one spin. -/
def dm {N : ℕ} (φ : Fin N → Z → ℂ) (a b : Z) : ℂ := ∑ i, φ i a * conj (φ i b)
/-- A term of the exchange energy, at `(a, b, c)`. -/
def ExTerm (L : ℝ) (w : P → ℝ) (γ : Z → Z → ℂ) (p : Z × Z × Z) : ℂ :=
  (w (pt L p.1 - pt L p.2.2) : ℂ) * (γ p.1 p.2.1 * conj (γ p.2.2 (p.2.1 - p.1 + p.2.2)))
/-- Exchange energy per volume. -/
def Ex (L : ℝ) (w : P → ℝ) (γ : Z → Z → ℂ) : ℝ := -(1 / L ^ 3) ^ 2 * (∑' p, ExTerm L w γ p).re
/-- Fourier coefficient of the density of both spins. -/
def dens (L : ℝ) (γ : Z → Z → ℂ) (q : Z) : ℂ := 2 / (L : ℂ) ^ 3 * ∑' a, γ (a + q) a
/-- Direct (Hartree) energy per volume: `½ ∑_q w(q) |n_q|²`. -/
def Direct (L : ℝ) (w : P → ℝ) (γ : Z → Z → ℂ) : ℝ := 1 / 2 * ∑' q, w (pt L q) * ‖dens L γ q‖ ^ 2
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
/-- The pair interaction `∑_{i<j} W(r_i - r_j)`, `W(r) = L⁻³ ∑_q w(q) exp(i q·r)`. Each pair is counted once. -/
def W (L : ℝ) (w : P → ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) (x : El N → S) : ℂ :=
  1 / (L : ℂ) ^ 3 * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), ∑' q, (w (pt L q) : ℂ) * Ψ (move x i j q)
/-- Expectation `⟨Ψ, W Ψ⟩`. -/
def Mean (L : ℝ) (w : P → ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) : ℂ := ∑' x, conj (Ψ x) * W L w Ψ x
/-- Electron `i` had momentum higher by `q`; spins as they are. -/
def lift {N : ℕ} (x : El N → S) (i : El N) (q : Z) (e : El N) : S := (if e = i then (x e).1 + q else (x e).1, (x e).2)
/-- Label of the wave vector `k = 2πM/L` of the potential. -/
def kv (M : ℕ) : Z := (0, 0, (M : ℤ))
/-- One-body energy of the orbitals, one spin: expectation of `p²/2 + ε · 2cos(k z)`. -/
def Energy (L : ℝ) (M : ℕ) (ε : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : ℝ :=
  ∑ i, ∑' a, (nsq (pt L a) / 2 * ‖φ i a‖ ^ 2 + ε * (2 * (conj (φ i a) * φ i (a + kv M)).re))
/-- Number of plane waves with `|p| < 1`: the number of electrons per spin. -/
def Ne (L : ℝ) : ℕ := Nat.card {a : Z // nsq (pt L a) < 1}
/-- Orbitals of lowest one-body energy, over all plane waves. -/
def Ground (L : ℝ) (M : ℕ) (ε : ℝ) (φ : Fin (Ne L) → Z → ℂ) : Prop :=
  Orbitals L φ ∧ ∀ φ' : Fin (Ne L) → Z → ℂ, Orbitals L φ' → Energy L M ε φ ≤ Energy L M ε φ'

/-! ### Definitions: the many-electron problem -/
/-- States: antisymmetric functions of norm 1 and finite kinetic energy, over all plane waves. -/
def State (L : ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) : Prop :=
  (Summable fun x => (∑ i, nsq (pt L (x i).1) / 2) * ‖Ψ x‖ ^ 2) ∧
  (∀ (σ : Equiv.Perm (El N)) (x : El N → S), Ψ (fun e => x (σ e)) = ((σ.sign : ℤ) : ℂ) * Ψ x) ∧
  ∑' x, ‖Ψ x‖ ^ 2 = 1
/-- The Hamiltonian: the sum over electrons of `p²/2 + ε · 2cos(k z)`, plus `lam` times the pair interaction. -/
def Ham (L : ℝ) (M : ℕ) (w : P → ℝ) (ε lam : ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) (x : El N → S) : ℂ :=
  ∑ i, (((nsq (pt L (x i).1) / 2 : ℝ) : ℂ) * Ψ x + (ε : ℂ) * (Ψ (lift x i (kv M)) + Ψ (lift x i (-kv M)))) +
    (lam : ℂ) * W L w Ψ x
/-- `⟨Ψ, Ham Ψ⟩`; the sum converges on states (`energy_converges`). -/
def Q (L : ℝ) (M : ℕ) (w : P → ℝ) (ε lam : ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) : ℝ :=
  (∑' x, conj (Ψ x) * Ham L M w ε lam Ψ x).re
/-- Ground energy of `2 Ne L` electrons: the infimum of `Q` over the states. -/
def E (L : ℝ) (M : ℕ) (w : P → ℝ) (ε lam : ℝ) : ℝ :=
  sInf {e | ∃ Ψ : (El (Ne L) → S) → ℂ, State L Ψ ∧ e = Q L M w ε lam Ψ}
/-- Exchange part of the first-order ground energy per volume: the derivative of `E` in `lam` at `0`, over `L³`, less
the direct energy of the density of the orbitals `φ`. -/
def Xc (L : ℝ) (M : ℕ) (w : P → ℝ) (ε : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : ℝ :=
  deriv (E L M w ε) 0 / L ^ 3 - Direct L w (dm φ)
/-- In boxes of side `2πj/k` the exchange part `Xc`, along any lowest orbitals, changes by `e j ε² + o(ε²)`, and
`e j → X` as `j → ∞`. -/
def FirstOrderResponse (k : ℝ) (w : P → ℝ) (X : ℝ) : Prop := ∃ e : ℕ → ℝ, (∀ j : ℕ, 0 < j →
    ∀ φ : ℝ → Fin (Ne (2 * π * j / k)) → Z → ℂ, (∀ ε, Ground (2 * π * j / k) j ε (φ ε)) →
      Tendsto (fun ε => (Xc (2 * π * j / k) j w ε (φ ε) - Xc (2 * π * j / k) j w 0 (φ 0)) / ε ^ 2) (𝓝[≠] (0:ℝ)) (𝓝 (e j))) ∧
  Tendsto e atTop (𝓝 X)

/-! ### Proofs -/
variable {L : ℝ} {M : ℕ} {w : P → ℝ}
lemma ok (L0 : 0 < L) (h : Coulomb w) : Pair.Ok L fun q=>w (pt L q):=by
 have p:=pi_pos
 have nn : ∀ q,0≤nsq (pt L q):=fun q=>by unfold nsq; positivity
 have ev : ∀ q,nsq (pt L (-q)) = nsq (pt L q):=fun q=>by
  unfold nsq pt; simp only [Prod.fst_neg,Prod.snd_neg,Int.cast_neg]; ring
 have wt : ∀ q,R13.E13B.Lat.wt L q = 1+nsq (pt L q)/2:=fun q=>rfl
 have bd : ∀ {n b : ℝ} (s : ℝ),0≤n → 0 < b → b≤n+s → n≤n+s → 4*π/(n+s)≤4*π*(1/b+1/2)*(1/(1+n/2)):=
  fun {n b} s n0 b0 h1 h2=>by
   have h3 : 0 < n+s:=by linarith
   have h4 : 0 < 1+n/2:=by linarith
   rw [mul_one_div,div_le_div_iff₀ h3 h4,mul_assoc (4*π) (1/b+1/2)]
   refine mul_le_mul_of_nonneg_left ?_ (by positivity)
   have : 1≤1/b*(n+s):=by rw [one_div_mul_eq_div,le_div_iff₀ b0]; linarith
   linarith
 rcases h with ⟨m,m0,rfl⟩ | ⟨c,c0,rfl⟩
 ·have y0 : ∀ q,0≤yuk m (pt L q):=fun q=>div_nonneg (by positivity) (by have:=nn q; positivity)
  refine ⟨y0,fun q=>by unfold yuk; rw [ev],4*π*(1/m^2+1/2),by positivity,fun q=>?_⟩
  rw [abs_of_nonneg (y0 q),wt]
  exact bd (m^2) (nn q) (by positivity) (by linarith [nn q]) (by linarith [sq_nonneg m])
 ·have z : ∀ q,pt L q = 0 ↔ q = 0:=fun q=>by
   have r : 2*π/L ≠ 0:=by positivity
   constructor
   ·intro x
    have x1:=congrArg (fun p : P=>p.1.1) x
    have x2:=congrArg (fun p : P=>p.1.2) x
    have x3:=congrArg (fun p : P=>p.2) x
    simp only [pt,Prod.fst_zero,Prod.snd_zero,mul_eq_zero,r,false_or,Int.cast_eq_zero] at x1 x2 x3
    exact Prod.ext x1 (Prod.ext x2 x3)
   ·rintro rfl; unfold pt; ext <;> simp
  have b0 : ∀ q,0≤bare c (pt L q):=fun q=>by
   unfold bare; split_ifs
   ·exact c0
   ·exact div_nonneg (by positivity) (nn q)
  refine ⟨b0,fun q=>?_,c+4*π*(1/(2*π/L)^2+1/2),by positivity,fun q=>?_⟩
  ·have : (pt L (-q) = 0) = (pt L q = 0):=by rw [z,z,neg_eq_zero]
   unfold bare; simp only [ev,this]
  ·rw [abs_of_nonneg (b0 q),wt]
   have i0 : 0 < 1/(1+nsq (pt L q)/2):=by have:=nn q; positivity
   unfold bare
   by_cases h : q = 0
   ·rw [ite_eq_left ((z q).2 h),h,show nsq (pt L 0) = 0 by unfold nsq pt; simp]
    have : 0≤4*π*(1/(2*π/L)^2+1/2):=by positivity
    norm_num at this ⊢; linarith
   ·rw [ite_eq_right fun x=>h ((z q).1 x)]
    have l : (2*π/L)^2≤nsq (pt L q):=by
     have e : nsq (pt L q) = (2*π/L)^2*((q.1^2+q.2.1^2+q.2.2^2 : ℤ) : ℝ):=by
      unfold nsq pt; push_cast; ring
     rw [e]
     refine le_mul_of_one_le_right (sq_nonneg _) ?_
     have : 0 < q.1^2+q.2.1^2+q.2.2^2:=by
      by_contra k
      have a:=sq_nonneg q.1; have b:=sq_nonneg q.2.1; have d:=sq_nonneg q.2.2
      have a' : q.1^2 = 0:=by omega
      have b' : q.2.1^2 = 0:=by omega
      have d' : q.2.2^2 = 0:=by omega
      exact h (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 a') (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 b')
       (pow_eq_zero_iff two_ne_zero |>.1 d')))
     exact_mod_cast this
    have:=bd 0 (nn q) (by positivity : 0 < (2*π/L)^2) (by linarith) (by linarith)
    rw [add_zero] at this
    rw [add_mul]; linarith [mul_nonneg c0 i0.le]

lemma State.fk {N : ℕ} {Ψ : (El N → S) → ℂ} (h : State L Ψ) : Form.Fk L Ψ:=by
 have s : Summable fun x=>‖Ψ x‖^2:=by
  by_contra k; have:=h.2.2; rw [tsum_eq_zero_of_not_summable k] at this; exact zero_ne_one this
 exact (s.add h.1).congr fun x=>by unfold Form.om; exact (one_add_mul _ _).symm
lemma state_psi {N : ℕ} {φ : Fin N → Z → ℂ} (h : Orbitals L φ) : State L (Psi φ):=
 ⟨(Key.kin_psi h).summable,R14.E14A.Reader.antisymmetric φ,(R14.E14A.Reader.normalised h).tsum_eq⟩
lemma Q_sum (L0 : 0 < L) (hw : Coulomb w) (ε lam : ℝ) {N : ℕ} {Ψ : (El N → S) → ℂ} (h : State L Ψ) :
  HasSum (fun x=>conj (Ψ x)*Ham L M w ε lam Ψ x)
   (Form.Hf L M ε Ψ Ψ+lam*Form.Wf L (fun q=>w (pt L q)) Ψ Ψ):=by
 obtain ⟨C,C0,b⟩:=(ok L0 hw).bd
 refine ((Form.T_form (M:=M) (ε:=ε) h.fk).add ((Form.W_form L0 C0 b h.fk).mul_left (lam : ℂ))).congr_fun fun x=>?_
 exact (mul_add _ _ _).trans (congrArg _ (mul_left_comm _ _ _))
lemma Q_eq (L0 : 0 < L) (hw : Coulomb w) (ε lam : ℝ) {N : ℕ} {Ψ : (El N → S) → ℂ} (h : State L Ψ) :
  Q L M w ε lam Ψ = R15.X15C.Free.free L M ε Ψ+lam*(Form.Wf L (fun q=>w (pt L q)) Ψ Ψ).re:=by
 unfold Q
 rw [(Q_sum L0 hw ε lam h).tsum_eq,Complex.add_re,Complex.re_ofReal_mul,Key.free_H h.fk]
lemma Mean_eq (L0 : 0 < L) (hw : Coulomb w) {N : ℕ} {φ : Fin N → Z → ℂ} (h : Orbitals L φ) :
  Mean L w (Psi φ) = ((L^3*(Direct L w (dm φ)+Ex L w (dm φ)) : ℝ) : ℂ) ∧
  Form.Wf L (fun q=>w (pt L q)) (Psi φ) (Psi φ) = Mean L w (Psi φ) ∧ Summable (ExTerm L w (dm φ)) ∧
  Summable fun q=>w (pt L q)*‖dens L (dm φ) q‖^2:=by
 obtain ⟨C,C0,b⟩:=(ok L0 hw).bd
 obtain ⟨c1,c2,c3⟩:=Pair.core (φ:=φ) h (ok L0 hw) L0
 have e : ExTerm L w (dm φ) = Pair.Xt (fun q=>w (pt L q)) (dm φ):=funext fun p=>by
  have : pt L p.1 - pt L p.2.2 = pt L (p.1 - p.2.2):=by
   unfold pt; ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub] <;> ring
  unfold ExTerm; rw [this]; rfl
 refine ⟨?_,(Form.W_form L0 C0 b (state_psi h).fk).unique (Summable.hasSum c1.summable),e ▸ c2,c3⟩
 have : Ex L w (dm φ) = Pair.Exu L (fun q=>w (pt L q)) (dm φ):=by unfold Ex; rw [e]; rfl
 rw [this]; exact c1.tsum_eq

/-! ### Theorems -/
/-- Orbitals of lowest one-body energy exist, at every `ε`. -/
theorem ground_exists (L : ℝ) (M : ℕ) (ε : ℝ) (L0 : 0 < L) : ∃ φ, Ground L M ε φ := R13.E13B.Reader.ground_exists L0 M ε

/-- The sum over configurations that defines `Q` converges on every state. -/
theorem energy_converges (L : ℝ) (M : ℕ) (w : P → ℝ) (ε lam : ℝ) (N : ℕ) (Ψ : (El N → S) → ℂ) (L0 : 0 < L) (hw : Coulomb w)
    (h : State L Ψ) : Summable fun x => conj (Ψ x) * Ham L M w ε lam Ψ x := (Q_sum L0 hw ε lam h).summable

/-- **(1) The ground state without interaction.** For small `ε` the determinant of lowest orbitals is a state of least
energy among all states, and the states with the same energy are exactly the phases times it. -/
theorem noninteracting_ground (L : ℝ) (M : ℕ) (w : P → ℝ) (L0 : 0 < L) (M0 : 0 < M) (hw : Coulomb w) :
    ∃ ε0 > 0, ∀ ε, |ε| < ε0 → ∀ φ, Ground L M ε φ → State L (Psi φ) ∧ ∀ Ψ, State L Ψ →
      Q L M w ε 0 (Psi φ) ≤ Q L M w ε 0 Ψ ∧
      (Q L M w ε 0 Ψ = Q L M w ε 0 (Psi φ) ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Ψ x = c * Psi φ x) := by
  obtain ⟨ε0, e0, h⟩ := Key.unique L0 M0
  refine ⟨ε0, e0, fun ε hε φ hφ => ⟨state_psi hφ.1, fun Ψ s => ?_⟩⟩
  obtain ⟨a, b⟩ := h ε hε φ hφ Ψ s.fk s.2.1 s.2.2
  rw [Q_eq L0 hw _ _ s, Q_eq L0 hw _ _ (state_psi hφ.1), zero_mul, zero_mul, add_zero, add_zero]
  refine ⟨a, b, fun ⟨c, c1, hc⟩ => ?_⟩
  rw [show Ψ = fun x => c * Psi φ x from funext hc]
  exact R15.X15C.Free.free_smul c1 _

/-- **(2) First order in the interaction, all plane waves.** For small `ε` and any lowest orbitals `φ`: the energies of
the states are bounded below for small `|lam|`, so the ground energy is a true infimum; it is differentiable in `lam` at
`0`; the derivative is the expectation of the interaction in the determinant of `φ`, which is `L³` times the direct
energy plus the exchange term; the sums in these converge absolutely. -/
theorem interaction_derivative (L : ℝ) (M : ℕ) (w : P → ℝ) (L0 : 0 < L) (M0 : 0 < M) (hw : Coulomb w) :
    ∃ ε0 > 0, ∀ ε, |ε| < ε0 → ∀ φ, Ground L M ε φ →
      (∃ l0 > 0, ∀ lam, |lam| < l0 → BddBelow {e | ∃ Ψ : (El (Ne L) → S) → ℂ, State L Ψ ∧ e = Q L M w ε lam Ψ}) ∧
      HasDerivAt (E L M w ε) (L ^ 3 * (Direct L w (dm φ) + Ex L w (dm φ))) 0 ∧
      Mean L w (Psi φ) = ((L ^ 3 * (Direct L w (dm φ) + Ex L w (dm φ)) : ℝ) : ℂ) ∧
      Summable (ExTerm L w (dm φ)) ∧ Summable fun q => w (pt L q) * ‖dens L (dm φ) q‖ ^ 2 := by
  obtain ⟨ε0, e0, h⟩ := Key.first_order L0 M0
  obtain ⟨C', C0', b'⟩ := (ok L0 hw).bd
  obtain ⟨K, hK⟩ := Form.sq_W (N := Ne L) L0 C0' b'
  refine ⟨ε0, e0, fun ε hε φ hφ => ?_⟩
  obtain ⟨C, C0, l0, l00, k⟩ := h ε hε φ hφ hK
  obtain ⟨m1, m2, m3⟩ := Mean_eq L0 hw hφ.1
  set d := L ^ 3 * (Direct L w (dm φ) + Ex L w (dm φ)) with hd
  set f := R15.X15C.Free.free L M ε (Psi φ) with hf
  have wr : (Form.Wf L (fun q => w (pt L q)) (Psi φ) (Psi φ)).re = d := by rw [m2, m1, Complex.ofReal_re]
  have lo : ∀ lam, |lam| < l0 → ∀ e ∈ {e | ∃ Ψ : (El (Ne L) → S) → ℂ, State L Ψ ∧ e = Q L M w ε lam Ψ},
      f + lam * d - C * lam ^ 2 ≤ e := by
    rintro lam hl _ ⟨Ψ, s, rfl⟩
    rw [Q_eq L0 hw _ _ s, ← wr]; exact k lam hl Ψ s.fk s.2.1 s.2.2
  have me : ∀ lam, f + lam * d ∈ {e | ∃ Ψ : (El (Ne L) → S) → ℂ, State L Ψ ∧ e = Q L M w ε lam Ψ} := fun lam =>
    ⟨Psi φ, state_psi hφ.1, by rw [Q_eq L0 hw _ _ (state_psi hφ.1), wr]⟩
  refine ⟨⟨l0, l00, fun lam hl => ⟨_, lo lam hl⟩⟩, ?_, m1, m3⟩
  have up : ∀ lam, |lam| < l0 → E L M w ε lam ≤ f + lam * d := fun lam hl => csInf_le ⟨_, lo lam hl⟩ (me lam)
  have dn : ∀ lam, |lam| < l0 → f + lam * d - C * lam ^ 2 ≤ E L M w ε lam := fun lam hl => le_csInf ⟨_, me lam⟩ (lo lam hl)
  have z0 : |(0:ℝ)| < l0 := by rwa [abs_zero]
  have v0 : E L M w ε 0 = f := by have a := up 0 z0; have b := dn 0 z0; norm_num at a b; exact le_antisymm a b
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun x : ℝ => x ^ 2) (Asymptotics.IsBigO.of_bound C ?_) ?_
  · have : ∀ᶠ x : ℝ in 𝓝 0, |x| < l0 := (continuous_abs.tendsto (0:ℝ)).eventually_lt_const z0
    filter_upwards [this] with x hx
    rw [zero_add, v0, smul_eq_mul, norm_eq_abs, norm_of_nonneg (sq_nonneg x), abs_le]
    constructor <;> nlinarith [up x hx, dn x hx, mul_nonneg C0 (sq_nonneg x)]
  · simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)

lemma second (L0 : 0 < L) (M0 : 0 < M) (hw : Coulomb w) {a : ℝ} {φ : ℝ → Fin (Ne L) → Z → ℂ} (hφ : ∀ ε, Ground L M ε (φ ε))
    (t : Tendsto (fun ε => (Ex L w (dm (φ ε)) - Ex L w (dm (φ 0))) / ε ^ 2) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (fun ε => (Xc L M w ε (φ ε) - Xc L M w 0 (φ 0)) / ε ^ 2) (𝓝[≠] 0) (𝓝 a) := by
  obtain ⟨ε0, e0, h⟩ := interaction_derivative L M w L0 M0 hw
  have x : ∀ ε, |ε| < ε0 → Xc L M w ε (φ ε) = Ex L w (dm (φ ε)) := fun ε hε => by
    unfold Xc; rw [(h ε hε _ (hφ ε)).2.1.deriv]; field_simp; ring
  refine t.congr' ?_
  have s : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < ε0 := (continuous_abs.tendsto (0:ℝ)).eventually_lt_const (by rwa [abs_zero])
  filter_upwards [nhdsWithin_le_nhds s] with ε r
  rw [x ε r, x 0 (by rwa [abs_zero])]

/-- **(3) Screened interaction: Eq. (4) is the exchange part of the first-order ground energy**, all plane waves. -/
theorem first_order_is_eq4 (k m : ℝ) (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) : ∃ X1 : ℝ,
    FirstOrderResponse k (yuk m) X1 ∧
    Tendsto (fun η : ℝ => R11.E11.Final.Pi1 k m (η * Complex.I)) (𝓝[>] 0) (𝓝 (X1 : ℂ)) := by
  obtain ⟨X1, X0, h, t, -⟩ := R13.E13B.Reader.response_is_eq4 k0 k1 m0
  obtain ⟨e, d, x, y, -⟩ := (h X1 X0).2 ⟨rfl, rfl⟩
  exact ⟨X1, ⟨e, fun j j0 φ hφ => second (R16.Y16A.Reader.pos k0 j0) j0 (Or.inl ⟨m, m0, rfl⟩) hφ (x j j0 φ hφ).1, y⟩, t⟩

/-- **(4) Bare Coulomb interaction: the same, with no screening at any stage.** For every value `c ≥ 0` given to the
interaction at zero momentum transfer the limit is `I k / π³`, the static value of the bare integral of Eq. (4). -/
theorem first_order_is_eq4_bare (k c : ℝ) (k0 : 0 < k) (k1 : k ≤ 1 / 2) (c0 : 0 ≤ c) :
    FirstOrderResponse k (bare c) (R16.Y16A.Reader.I k / π ^ 3) ∧
    Tendsto (R16.Y16A.Reader.Pi1 k) (𝓝[{z : ℂ | 0 < z.im}] 0) (𝓝 ((R16.Y16A.Reader.I k / π ^ 3 : ℝ) : ℂ)) := by
  obtain ⟨h, t⟩ := R16.Y16A.Reader.response_bare k0 k1
  obtain ⟨e, d, x, y, -⟩ := (h c _ _).2 ⟨rfl, rfl⟩
  exact ⟨⟨e, fun j j0 φ hφ => second (R16.Y16A.Reader.pos k0 j0) j0 (Or.inr ⟨c, c0, rfl⟩) hφ (x j j0 φ hφ).1, y⟩, t⟩

/-! ### Witnesses: two electrons, `L = 2π`, `k = 1` -/
/-- The constant orbital. -/
def one (_ : Fin (Ne (2 * π))) (a : Z) : ℂ := if a = (0, 0, 0) then 1 else 0
lemma one_energy : Energy (2 * π) 1 0 one = 0 := R15.X15C.Reader.one_energy
theorem one_ground : Ground (2 * π) 1 0 one := by
  refine ⟨R15.X15C.Reader.one_lowest.1.1, fun φ' _ => ?_⟩
  rw [one_energy]
  unfold Energy
  refine Finset.sum_nonneg fun i _ => tsum_nonneg fun a => ?_
  have : 0 ≤ nsq (pt (2 * π) a) := by unfold nsq; positivity
  rw [zero_mul, add_zero]; positivity
lemma y1 : Coulomb (yuk 1) := Or.inl ⟨1, one_pos, rfl⟩
lemma tp : 0 < 2 * π := by have := pi_pos; positivity

theorem ground_exists_nonvacuous : ∃ (L : ℝ) (_ : ℕ) (_ : ℝ), 0 < L := ⟨1, 0, 0, one_pos⟩
theorem energy_converges_nonvacuous : ∃ (L : ℝ) (_ : ℕ) (w : P → ℝ) (_ _ : ℝ) (N : ℕ) (Ψ : (El N → S) → ℂ),
    0 < L ∧ Coulomb w ∧ State L Ψ := ⟨2 * π, 1, yuk 1, 0, 1, _, Psi one, tp, y1, state_psi one_ground.1⟩
theorem noninteracting_ground_nonvacuous : ∃ (L : ℝ) (M : ℕ) (w : P → ℝ), 0 < L ∧ 0 < M ∧ Coulomb w :=
  ⟨1, 1, yuk 1, one_pos, one_pos, y1⟩
theorem interaction_derivative_nonvacuous : ∃ (L : ℝ) (M : ℕ) (w : P → ℝ), 0 < L ∧ 0 < M ∧ Coulomb w :=
  ⟨1, 1, bare 0, one_pos, one_pos, Or.inr ⟨0, le_rfl, rfl⟩⟩
theorem first_order_is_eq4_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m := ⟨1 / 2, 1, by norm_num, le_rfl, one_pos⟩
theorem first_order_is_eq4_bare_nonvacuous : ∃ k c : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 ≤ c := ⟨1 / 2, 0, by norm_num, le_rfl, le_rfl⟩

/-- Two electrons, `ε = 0`: the least energy without interaction is `0`, reached exactly at the phases times the
determinant with both electrons in the plane wave `0`. -/
theorem noninteracting_ground_instance : Q (2 * π) 1 (yuk 1) 0 0 (Psi one) = 0 ∧
    ∀ Ψ : (El (Ne (2 * π)) → S) → ℂ, State (2 * π) Ψ → 0 ≤ Q (2 * π) 1 (yuk 1) 0 0 Ψ ∧
      (Q (2 * π) 1 (yuk 1) 0 0 Ψ = 0 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Ψ x = c * Psi one x) := by
  have z : Q (2 * π) 1 (yuk 1) 0 0 (Psi one) = 0 := by
    rw [Q_eq tp y1 _ _ (state_psi one_ground.1), zero_mul, add_zero]
    have : R15.X15C.Free.free (2 * π) 1 0 (Psi one) = 2 * Energy (2 * π) 1 0 one := Key.psi_energy tp one_ground.1
    rw [this, one_energy, mul_zero]
  refine ⟨z, ?_⟩
  obtain ⟨ε0, e0, h⟩ := noninteracting_ground (2 * π) 1 (yuk 1) tp one_pos y1
  have := (h 0 (by rwa [abs_zero]) one one_ground).2
  rwa [z] at this
/-- Two electrons of opposite spin in the plane wave `0`, `m = 1`: one pair with `w(0) = 4π`, so by hand the derivative
is `4π/(2π)³ = 1/(2π²)`. -/
theorem interaction_derivative_instance : HasDerivAt (E (2 * π) 1 (yuk 1) 0) (1 / (2 * π ^ 2)) 0 := by
  obtain ⟨ε0, e0, h⟩ := interaction_derivative (2 * π) 1 (yuk 1) tp one_pos y1
  obtain ⟨ε1, e1, h'⟩ := R15.X15C.Reader.interaction_derivative R15.X15C.Reader.B3 (2 * π) 1 1 tp one_pos R15.X15C.Reader.B3_big
  have a := (h 0 (by rwa [abs_zero]) one one_ground).2.1
  have b := (h' 0 (by rwa [abs_zero]) one R15.X15C.Reader.one_lowest).1.unique R15.X15C.Reader.interaction_derivative_instance
  rw [← b]; exact a
/-- Two electrons: the `ε²` coefficient of the exchange part of the first-order ground energy per volume is `-1/π⁵` for
`m = 1` and `-2/π⁵` for the bare interaction (hand values). -/
theorem two_electrons (φ : ℝ → Fin (Ne (2 * π)) → Z → ℂ) (hφ : ∀ ε, Ground (2 * π) 1 ε (φ ε)) :
    Tendsto (fun ε => (Xc (2 * π) 1 (yuk 1) ε (φ ε) - Xc (2 * π) 1 (yuk 1) 0 (φ 0)) / ε ^ 2) (𝓝[≠] 0) (𝓝 (-(1 / π ^ 5))) ∧
    Tendsto (fun ε => (Xc (2 * π) 1 (bare 0) ε (φ ε) - Xc (2 * π) 1 (bare 0) 0 (φ 0)) / ε ^ 2) (𝓝[≠] 0) (𝓝 (-(2 / π ^ 5))) :=
  ⟨second tp one_pos y1 hφ (R13.E13B.Reader.expands_iff_instance φ hφ).1,
    second tp one_pos (Or.inr ⟨0, le_rfl, rfl⟩) hφ (R16.Y16A.Reader.box_coefficients_instance.1 φ hφ).1⟩
/-- At `k = 1/2` the bare limit is `x/π³` with `x` within `1/240` of `-143/144`. -/
theorem first_order_is_eq4_bare_instance : ∃ x : ℝ, |x + 143 / 144| ≤ 1 / 240 ∧ FirstOrderResponse (1 / 2) (bare 0) (x / π ^ 3) := by
  obtain ⟨x, hx, r⟩ := R16.Y16A.Reader.response_bare_instance
  have a := (first_order_is_eq4_bare (1 / 2) 0 (by norm_num) le_rfl le_rfl).1
  have b := ((R16.Y16A.Reader.response_bare (k := 1 / 2) (by norm_num) le_rfl).1 0 _ _).1 r
  exact ⟨x, hx, by rw [b.1]; exact a⟩
/-- At `k = 1/2`, `m = 1` (existence of the limit only). -/
theorem first_order_is_eq4_instance : ∃ X1 : ℝ, FirstOrderResponse (1 / 2) (yuk 1) X1 :=
  (first_order_is_eq4 (1 / 2) 1 (by norm_num) le_rfl one_pos).imp fun _ h => h.1
end R17.Z17D.Reader
#print axioms R17.Z17D.Reader.energy_converges
#print axioms R17.Z17D.Reader.noninteracting_ground
#print axioms R17.Z17D.Reader.interaction_derivative
#print axioms R17.Z17D.Reader.first_order_is_eq4
#print axioms R17.Z17D.Reader.first_order_is_eq4_bare
#print axioms R17.Z17D.Reader.two_electrons