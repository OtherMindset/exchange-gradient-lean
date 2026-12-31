import LongTable.P_mybl7565_sxmqwp
import LongTable.P_mybihdys_3n99sy
/-!
Exchange gradient, E14A file 2 of 4 (supporting). Sums over the plane waves of a periodic box: overlaps `A φ q i j` of
orbitals moved by `q` are summable against the interaction `v`, and the spin orbitals `so` are orthonormal. The
definitions are repeated, with the headline theorems, in file 4 (Reader). Lattice sum `w_sum` and weights: mybif6x8-c45b92.
-/
open Filter Topology Real
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
namespace R14.E14A.Waves

/-! ### Definitions: the box, as in R13.E13B.Reader -/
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

/-! ### Sums over plane waves -/
open R13.E13B.Lat (wt w_sum ez_nn)
open R13.E13B.Orb (hw hw_nn mul_bd sum_pair sq_shift)
open R14.E14A.Slater
variable {L m : ℝ} {N : ℕ} {φ : Fin N → Z → ℂ}

lemma v_nn (q : Z) : 0 ≤ v m (pt L q) := by unfold v nsq; positivity
lemma wt_pos (a : Z) : 0 < wt L a := by unfold wt; linarith [ez_nn (L := L) a]

lemma pair_sum (L0 : 0 < L) (m0 : 0 < m) {f g : Z → ℂ} (hf : Summable fun a => wt L a * ‖f a‖ ^ 2)
    (hg : Summable fun a => wt L a * ‖g a‖ ^ 2) :
    Summable fun p : Z × Z => v m (pt L p.1) * (‖f p.2‖ * ‖g (p.2 + p.1)‖) := by
  have w := w_sum L0
  have nf : ∀ a, 0 ≤ wt L a * ‖f a‖ ^ 2 := fun a => mul_nonneg (wt_pos a).le (sq_nonneg _)
  have ng : ∀ a, 0 ≤ wt L a * ‖g a‖ ^ 2 := fun a => mul_nonneg (wt_pos a).le (sq_nonneg _)
  let e1 : Z × Z ≃ Z × Z := ⟨fun p => (p.2, p.2 + p.1), fun r => (r.2 - r.1, r.1), fun p => by simp, fun p => by simp⟩
  let e2 : Z × Z ≃ Z × Z := ⟨fun p => (p.1, p.2 + p.1), fun r => (r.1, r.2 - r.1), fun p => by simp, fun p => by simp⟩
  have s1 := e1.summable_iff.2 (hf.mul_of_nonneg hg nf ng)
  have s2 : Summable fun p : Z × Z => hw (wt L) p.1 * hw (wt L) p.2 := w.mul_of_nonneg w (fun a => hw_nn a) (fun a => hw_nn a)
  have s3 := e2.summable_iff.2 s2
  set K := 4 * π * (1 / m ^ 2 + 1 / 2) with hK
  have p0 := pi_pos
  have K0 : 0 < K := by positivity
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (v_nn _) (by positivity)) (fun p => ?_)
    (((s1.mul_left (1 / 2)).add ((s2.add s3).mul_left (1 / 4))).mul_left K)
  have vb : v m (pt L p.1) ≤ K * (1 / wt L p.1) := by
    have e : wt L p.1 = 1 + nsq (pt L p.1) / 2 := rfl
    have n0 : 0 ≤ nsq (pt L p.1) := by unfold nsq; positivity
    rw [e, hK]; unfold v
    generalize nsq (pt L p.1) = n at *
    have k : 1 + n / 2 ≤ (1 / m ^ 2 + 1 / 2) * (n + m ^ 2) := by
      have : (1 / m ^ 2 + 1 / 2) * (n + m ^ 2) = 1 + n / 2 + (n / m ^ 2 + m ^ 2 / 2) := by field_simp; ring
      rw [this]; linarith [div_nonneg n0 (sq_nonneg m), sq_nonneg m]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ 4 * π * ((1 / m ^ 2 + 1 / 2) * (n + m ^ 2)) := mul_le_mul_of_nonneg_left k (by positivity)
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_right vb (by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ K0.le
  simp only [Function.comp, e1, e2, Equiv.coe_fn_mk, hw]
  have u := wt_pos (L := L) p.2
  have t := wt_pos (L := L) (p.2 + p.1)
  have z := wt_pos (L := L) p.1
  generalize wt L p.2 = A at *
  generalize wt L (p.2 + p.1) = B at *
  generalize wt L p.1 = C at *
  generalize ‖f p.2‖ = F
  generalize ‖g (p.2 + p.1)‖ = G
  have h1 : 1 / C * (F * G) ≤ 1 / 2 * (A * F ^ 2 * (B * G ^ 2)) + 1 / 2 * ((1 / C) ^ 2 * (1 / A * (1 / B))) := by
    have : 0 ≤ (A * B * (F * G) - 1 / C) ^ 2 / (2 * (A * B)) := by positivity
    have e : (A * B * (F * G) - 1 / C) ^ 2 / (2 * (A * B)) = 1 / 2 * (A * F ^ 2 * (B * G ^ 2)) +
      1 / 2 * ((1 / C) ^ 2 * (1 / A * (1 / B))) - 1 / C * (F * G) := by field_simp; ring
    linarith
  have h2 : (1 / C) ^ 2 * (1 / A * (1 / B)) ≤ (1 / C) ^ 2 * (((1 / A) ^ 2 + (1 / B) ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 / A - 1 / B)]) (sq_nonneg _)
  have h3 : 1 / C ^ 2 * (1 / A ^ 2) + 1 / C ^ 2 * (1 / B ^ 2) = (1 / C) ^ 2 * ((1 / A) ^ 2 + (1 / B) ^ 2) := by
    simp only [div_pow, one_pow]; ring
  rw [h3]; linarith

lemma Orbitals.wsum (h : Orbitals L φ) (i : Fin N) : Summable fun a => wt L a * ‖φ i a‖ ^ 2 :=
  ((h.1 i).1.add (h.1 i).2).congr fun a => by
    have e : wt L a = 1 + nsq (pt L a) / 2 := rfl
    rw [e]; ring
lemma Orbitals.unit_sum (h : Orbitals L φ) (i : Fin N) : HasSum (fun a => ‖φ i a‖ ^ 2) 1 := by
  have e : ∑' a, ‖φ i a‖ ^ 2 = 1 := by
    have := h.2 i i
    rw [ite_eq_left rfl] at this
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum, Complex.ofReal_one, ← this]
    exact tsum_congr fun a => by rw [Complex.conj_mul']; push_cast; rfl
  exact e ▸ (h.1 i).1.hasSum

/-- Overlap of orbital `i` with orbital `j` moved down by `q`. -/
def A (φ : Fin N → Z → ℂ) (q : Z) (i j : Fin N) : ℂ := ∑' a, conj (φ i a) * φ j (a + q)
/-- The same with absolute values. -/
def R (φ : Fin N → Z → ℂ) (q : Z) (i j : Fin N) : ℝ := ∑' a, ‖φ i a‖ * ‖φ j (a + q)‖

section
variable (h : Orbitals L φ)
include h
lemma shift_one (q : Z) (j : Fin N) : HasSum (fun a => ‖φ j (a + q)‖ ^ 2) 1 :=
  (Equiv.addRight q).hasSum_iff.2 (h.unit_sum j)
lemma R_sum (q : Z) (i j : Fin N) : Summable fun a => ‖φ i a‖ * ‖φ j (a + q)‖ :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun a => by
    nlinarith [sq_nonneg (‖φ i a‖ - ‖φ j (a + q)‖)]) (((h.unit_sum i).summable.add (shift_one h q j).summable).div_const 2)
lemma A_sum (q : Z) (i j : Fin N) : Summable fun a => conj (φ i a) * φ j (a + q) :=
  Summable.of_norm ((R_sum h q i j).congr fun a => by rw [norm_mul, RCLike.norm_conj])
omit h in
lemma A_le (q : Z) (i j : Fin N) : ‖A φ q i j‖ ≤ R φ q i j := by
  by_cases s : Summable fun a => ‖conj (φ i a) * φ j (a + q)‖
  · exact (norm_tsum_le_tsum_norm s).trans (le_of_eq (tsum_congr fun a => by rw [norm_mul, RCLike.norm_conj]))
  · unfold A; rw [tsum_eq_zero_of_not_summable (fun t => s t.norm), norm_zero]
    exact tsum_nonneg fun _ => by positivity
lemma R_le (q : Z) (i j : Fin N) : R φ q i j ≤ 1 := by
  have t := ((h.unit_sum i).add (shift_one h q j)).div_const 2
  exact ((R_sum h q i j).tsum_le_tsum (fun a => by nlinarith [sq_nonneg (‖φ i a‖ - ‖φ j (a + q)‖)]) t.summable).trans
    (le_of_eq (t.tsum_eq.trans (by norm_num)))
lemma vR (L0 : 0 < L) (m0 : 0 < m) (i j : Fin N) : Summable fun q => v m (pt L q) * R φ q i j :=
  (pair_sum L0 m0 (h.wsum i) (h.wsum j)).prod.congr fun q => by
    unfold R; dsimp only; rw [tsum_mul_left]
lemma vA (L0 : 0 < L) (m0 : 0 < m) (i j : Fin N) : Summable fun q => v m (pt L q) * ‖A φ q i j‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun q => mul_nonneg (v_nn q) (sq_nonneg _)) (fun q => mul_le_mul_of_nonneg_left
    (by nlinarith [A_le (φ := φ) q i j, R_le h q i j, norm_nonneg (A φ q i j)]) (v_nn q)) (vR h L0 m0 i j)
end
lemma A_neg (q : Z) (i j : Fin N) : A φ (-q) i j = conj (A φ q j i) := by
  unfold A
  rw [Complex.conj_tsum, ← (Equiv.addRight q).tsum_eq]
  refine tsum_congr fun a => ?_
  simp only [Equiv.coe_addRight, add_neg_cancel_right, map_mul, Complex.conj_conj]; ring
lemma v_neg (q : Z) : v m (pt L (-q)) = v m (pt L q) := by
  unfold v nsq pt; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring_nf

/-! ### Spin orbitals -/
lemma spin {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {g : Z → E} {s : E} (t : Fin 2) (h : HasSum g s) :
    HasSum (fun p : S => if p.2 = t then g p.1 else 0) s := by
  have inj : Function.Injective fun a : Z => ((a, t) : S) := fun a b h => (Prod.mk.inj h).1
  refine (inj.hasSum_iff fun p hp => ite_eq_right fun e => hp ⟨p.1, by rw [← e]⟩).1 ?_
  simpa [Function.comp_def] using h

/-- One spin orbital moved down by `q`. -/
def sh (φ : Fin N → Z → ℂ) (q : Z) (o : El N) (p : S) : ℂ := so φ o (p.1 + q, p.2)
section
variable (h : Orbitals L φ)
include h
lemma sh_one (q : Z) (o : El N) : HasSum (fun p => ‖sh φ q o p‖ ^ 2) 1 := by
  refine (spin (finProdFinEquiv.symm o).2 (shift_one h q (finProdFinEquiv.symm o).1)).congr_fun fun p => ?_
  unfold sh so; dsimp only; split_ifs <;> simp
lemma so_one (o : El N) : HasSum (fun p => ‖so φ o p‖ ^ 2) 1 := by
  simpa [sh] using sh_one h 0 o
lemma ov_sh (q : Z) (o o' : El N) : ov (so φ o) (sh φ q o') = if (finProdFinEquiv.symm o).2 = (finProdFinEquiv.symm o').2
    then A φ q (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o').1 else 0 := by
  unfold ov
  split_ifs with e
  · refine ((spin (finProdFinEquiv.symm o).2 (A_sum h q _ _).hasSum).congr_fun fun p => ?_).tsum_eq
    unfold sh so; dsimp only; rw [← e]; split_ifs <;> simp
  · refine (tsum_congr fun p => ?_).trans tsum_zero
    unfold sh so; dsimp only
    by_cases a : p.2 = (finProdFinEquiv.symm o).2
    · rw [ite_eq_right (fun b => e (a.symm.trans b)), mul_zero]
    · rw [ite_eq_right a, map_zero, zero_mul]
lemma R_sh (q : Z) (o o' : El N) :
    ∑' p, ‖so φ o p‖ * ‖sh φ q o' p‖ ≤ R φ q (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o').1 := by
  have t := spin (finProdFinEquiv.symm o).2 (R_sum h q (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o').1).hasSum
  have b : ∀ p : S, ‖so φ o p‖ * ‖sh φ q o' p‖ ≤ if p.2 = (finProdFinEquiv.symm o).2 then
      ‖φ (finProdFinEquiv.symm o).1 p.1‖ * ‖φ (finProdFinEquiv.symm o').1 (p.1 + q)‖ else 0 := fun p => by
    unfold sh so; dsimp only
    split_ifs
    · exact le_rfl
    · rw [norm_zero, mul_zero]; positivity
    · rw [norm_zero, zero_mul]
    · rw [norm_zero, zero_mul]
  exact ((Summable.of_nonneg_of_le (fun _ => by positivity) b t.summable).tsum_le_tsum b t.summable).trans
    (le_of_eq t.tsum_eq)
lemma so_on : ON (so φ) := fun o o' => by
  have z : sh φ 0 o' = so φ o' := by funext p; unfold sh; rw [add_zero]
  have t : A φ 0 (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o').1 = _ :=
    (tsum_congr fun a => by rw [add_zero]).trans (h.2 _ _)
  rw [← z, ov_sh h, t]
  by_cases e : o = o'
  · subst e; simp
  · rw [ite_eq_right e]
    split_ifs with a b
    · exact absurd (finProdFinEquiv.symm.injective (Prod.ext b a)) e
    · rfl
    · rfl
end
lemma sum_el (f : Fin N × Fin 2 → ℂ) : ∑ o : El N, f (finProdFinEquiv.symm o) = ∑ i, (f (i, 0) + f (i, 1)) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm f, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]

/-! ### The determinant and the moves -/
lemma psi_eq (x : El N → S) : Psi φ x = ((1 / √((N * 2).factorial : ℝ) : ℝ) : ℂ) * amp (fun _ => so φ) x := rfl
lemma psi_move (x : El N → S) {i j : El N} (_ : i ≠ j) (q : Z) : Psi φ (move x i j q) =
    ((1 / √((N * 2).factorial : ℝ) : ℝ) : ℂ) * amp (act2 (so φ) (sh φ (-q)) (sh φ q) i j) x := by
  unfold Psi amp
  congr 2
  ext o e
  simp only [Matrix.of_apply, act2, move]
  split_ifs <;> simp [sh, sub_eq_add_neg]
lemma cc : ((1 / √((N * 2).factorial : ℝ) : ℝ) : ℂ) * ((1 / √((N * 2).factorial : ℝ) : ℝ) : ℂ) *
    ((Fintype.card (El N)).factorial : ℂ) = 1 := by
  rw [Fintype.card_fin]
  have p : (0:ℝ) < (N * 2).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have : 1 / √((N * 2).factorial : ℝ) * (1 / √((N * 2).factorial : ℝ)) * ((N * 2).factorial : ℝ) = 1 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt p.le, one_div, inv_mul_cancel₀ p.ne']
  exact_mod_cast this

end R14.E14A.Waves
#print axioms R14.E14A.Waves.pair_sum
#print axioms R14.E14A.Waves.so_on