import LongTable.P_mybo77fh_4ddwl7
import LongTable.P_myblk14d_43zymj
/-!
Exchange gradient, X15C file 2 of 4 (supporting). Electrons in a finite set `B` of plane waves of a periodic
box: configurations as a finite set (`box_sum`), the sum of one-body operators in the form of file 1 (`T_op`), its
expectation in a determinant (`free_psi`), the one-body form at small `ε` (`form`), the density matrix of orbitals in `B`.
`Psi`, `W`, `lift` and the box are those of R14.E14A.Reader (myblk14d-43zymj). Headlines and reader's form: file 4.
-/
open Finset Real
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
namespace R15.X15C.Free
open R14.E14A.Reader R15.X15C.Fock
open R14.E14A (Slater.amp Slater.act1)

/-- Sum over electrons of `p²/2 + ε · 2cos(k z)`. -/
def T (L : ℝ) (M : ℕ) (ε : ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) (x : El N → S) : ℂ :=
  ∑ i, (((nsq (pt L (x i).1) / 2 : ℝ) : ℂ) * Ψ x + (ε : ℂ) * (Ψ (lift x i (kv M)) + Ψ (lift x i (-kv M))))
/-- `Ψ` uses only the plane waves of `B`. -/
def Supp (B : Finset Z) {N : ℕ} (Ψ : (El N → S) → ℂ) : Prop := ∀ x, (∃ e, (x e).1 ∉ B) → Ψ x = 0
/-- Normalised antisymmetric functions in the plane waves `B`. -/
def State (B : Finset Z) {N : ℕ} (Ψ : (El N → S) → ℂ) : Prop :=
  Supp B Ψ ∧ (∀ (σ : Equiv.Perm (El N)) (x : El N → S), Ψ (fun e => x (σ e)) = ((σ.sign : ℤ) : ℂ) * Ψ x) ∧
    ∑' x, ‖Ψ x‖ ^ 2 = 1
/-- Orbitals in `B`. -/
def In (B : Finset Z) (L : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : Prop := Orbitals L φ ∧ ∀ i, ∀ a ∉ B, φ i a = 0
/-- Orbitals in `B` of lowest one-body energy. -/
def Lowest (B : Finset Z) (L : ℝ) (M : ℕ) (ε : ℝ) {N : ℕ} (φ : Fin N → Z → ℂ) : Prop :=
  In B L φ ∧ ∀ φ' : Fin N → Z → ℂ, In B L φ' → Energy L M ε φ ≤ Energy L M ε φ'
/-- Energy without interaction. -/
def free (L : ℝ) (M : ℕ) (ε : ℝ) {N : ℕ} (Ψ : (El N → S) → ℂ) : ℝ := (∑' x, conj (Ψ x) * T L M ε Ψ x).re

variable {B : Finset Z} {L ε : ℝ} {M N : ℕ} {φ : Fin N → Z → ℂ} {Ψ : (El N → S) → ℂ}

/-! ### Functions on the finite set of configurations -/
/-- A configuration in `B` as a configuration. -/
def em (x : El N → B × Fin 2) (e : El N) : S := ((x e).1, (x e).2)
lemma em_inj : Function.Injective (em (B := B) (N := N)) := fun x y h => funext fun e => by
  have := congrFun h e
  simp only [em, Prod.mk.injEq] at this
  exact Prod.ext (Subtype.ext this.1) this.2
lemma em_range {x : El N → S} (h : x ∉ Set.range (em (B := B) (N := N))) : ∃ e, (x e).1 ∉ B := by
  by_contra k
  push Not at k
  exact h ⟨fun e => (⟨(x e).1, k e⟩, (x e).2), rfl⟩
lemma box_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {f : (El N → S) → E}
    (h : ∀ x, (∃ e, (x e).1 ∉ B) → f x = 0) : HasSum f (∑ y : El N → B × Fin 2, f (em y)) :=
  (em_inj.hasSum_iff fun x hx => h x (em_range hx)).1 (hasSum_fintype _)

/-- One-body Hamiltonian for one spin in the plane waves `B`. -/
def A (B : Finset Z) (L : ℝ) (M : ℕ) (ε : ℝ) : Matrix B B ℂ := fun a b =>
  (if (b : Z) = a then ((nsq (pt L a) / 2 : ℝ) : ℂ) else 0) +
    (ε : ℂ) * ((if (b : Z) = a + kv M then 1 else 0) + if (b : Z) = a + -kv M then 1 else 0)

lemma A_row {G : Z → ℂ} (hG : ∀ b ∉ B, G b = 0) (a : B) : ∑ b : B, A B L M ε a b * G b =
    ((nsq (pt L a) / 2 : ℝ) : ℂ) * G a + (ε : ℂ) * (G (a + kv M) + G (a + -kv M)) := by
  have s : ∀ c : Z, ∑ b : B, (if (b : Z) = c then (1:ℂ) else 0) * G b = G c := fun c => by
    rw [sum_coe_sort B fun b => (if b = c then (1:ℂ) else 0) * G b]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (hG c h).symm
  rw [← s a, ← s (a + kv M), ← s (a + -kv M), mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold A
  split_ifs <;> ring

lemma A_herm : (A B L M ε).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  unfold A
  have c1 : ((a : Z) = b + kv M) = ((b : Z) = a + -kv M) := propext ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  have c2 : ((a : Z) = b + -kv M) = ((b : Z) = a + kv M) := propext ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  simp only [c1, c2, star_add, star_mul']
  rw [Complex.star_def, Complex.conj_ofReal]
  by_cases e : (b : Z) = a
  · rw [e]; simp only [ite_true, apply_ite (starRingEnd ℂ), map_one, map_zero, Complex.conj_ofReal]; ring
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
    simp only [apply_ite (starRingEnd ℂ), map_one, map_zero]; ring

lemma T_op (h : Supp B Ψ) (x : El N → B × Fin 2) :
    T L M ε Ψ (em x) = op (hs (A B L M ε)) (fun y => Ψ (em y)) x := by
  unfold T op
  refine sum_congr rfl fun i _ => ?_
  let G : Z → ℂ := fun b => Ψ fun e => if e = i then (b, (x i).2) else em x e
  have hG : ∀ b ∉ B, G b = 0 := fun b hb => h _ ⟨i, by simpa using hb⟩
  have g0 : Ψ (em x) = G (x i).1 := congrArg Ψ (funext fun e => by split_ifs with q <;> [(subst q; rfl); rfl])
  have g1 : ∀ q, Ψ (lift (em x) i q) = G ((x i).1 + q) := fun q => congrArg Ψ (funext fun e => by
    unfold lift; split_ifs with r <;> [(subst r; rfl); rfl])
  rw [g0, g1, g1]
  refine (A_row hG (x i).1).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  unfold hs
  rw [sum_eq_single (x i).2 (fun s _ hs => by rw [ite_eq_right hs.symm, zero_mul]) (by simp), ite_eq_left rfl]
  congr 1
  refine congrArg Ψ (funext fun e => ?_)
  unfold em
  by_cases q : e = i
  · subst q; simp
  · simp [q]

lemma free_op (h : Supp B Ψ) :
    free L M ε Ψ = (∑ x : El N → B × Fin 2, conj (Ψ (em x)) * op (hs (A B L M ε)) (fun y => Ψ (em y)) x).re := by
  unfold free
  rw [(box_sum (B := B) (f := fun x => conj (Ψ x) * T L M ε Ψ x) fun x hx => by rw [h x hx]; simp).tsum_eq]
  simp_rw [T_op h]

lemma State.sum (h : State B Ψ) : ∑ x : El N → B × Fin 2, ‖Ψ (em x)‖ ^ 2 = 1 := by
  rw [← h.2.2, (box_sum (B := B) (f := fun x => ‖Ψ x‖ ^ 2) fun x hx => by rw [h.1 x hx]; simp).tsum_eq]
lemma State.anti (h : State B Ψ) : Anti fun y : El N → B × Fin 2 => Ψ (em y) := fun σ x => h.2.1 σ (em x)

/-- The determinant of orbitals in `B` is a state. -/
lemma psi_state (h : In B L φ) : State B (Psi φ) := by
  refine ⟨fun x ⟨e, he⟩ => ?_, antisymmetric φ, (normalised h.1).tsum_eq⟩
  unfold Psi
  rw [Matrix.det_eq_zero_of_column_eq_zero e fun o => ?_, mul_zero]
  simp only [Matrix.of_apply, so]
  split_ifs
  · exact h.2 _ _ he
  · rfl

/-! ### The energy of a determinant is the one-body energy of its orbitals, for each spin -/
/-- The one-body operator on a spin orbital. -/
def al (L : ℝ) (M : ℕ) (ε : ℝ) (φ : Fin N → Z → ℂ) (o : El N) (p : S) : ℂ :=
  ((nsq (pt L p.1) / 2 : ℝ) : ℂ) * so φ o p + (ε : ℂ) * (so φ o (p.1 + kv M, p.2) + so φ o (p.1 + -kv M, p.2))

lemma fin_sum {f : S → ℂ} (h : ∀ p, p.1 ∉ B → f p = 0) : HasSum f (∑ p ∈ B ×ˢ (univ : Finset (Fin 2)), f p) :=
  hasSum_sum_of_ne_finset_zero fun p hp => h p fun q => hp (mem_product.2 ⟨q, mem_univ _⟩)

lemma T_psi (x : El N → S) : T L M ε (Psi φ) x = ∑ i, ((1 / √((N * 2).factorial : ℝ) : ℝ) : ℂ) *
    R14.E14A.Slater.amp (R14.E14A.Slater.act1 (so φ) (al L M ε φ) i) x := by
  unfold T
  refine sum_congr rfl fun i _ => ?_
  set c : ℂ := ((1 / √((N * 2).factorial : ℝ) : ℝ) : ℂ)
  have k : ∀ (y : El N → S), (∀ e, e ≠ i → y e = x e) → Psi φ y = c * ∑ σ : Equiv.Perm (El N),
      ((σ.sign : ℤ) : ℂ) * (so φ (σ i) (y i) * ∏ e ∈ univ.erase i, so φ (σ e) (x e)) := fun y hy => by
    unfold Psi
    rw [Matrix.det_apply']
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ i)]
    congr 2
    exact prod_congr rfl fun e he => by rw [Matrix.of_apply, hy e (ne_of_mem_erase he)]
  have li : ∀ q, lift x i q i = ((x i).1 + q, (x i).2) := fun q => by unfold lift; rw [ite_eq_left rfl]
  have lj : ∀ q e, e ≠ i → lift x i q e = x e := fun q e he => by unfold lift; rw [ite_eq_right he]
  rw [k x fun _ _ => rfl, k _ (lj (kv M)), k _ (lj (-kv M)), li, li, R14.E14A.Slater.amp_apply]
  have r : ∀ σ : Equiv.Perm (El N), ∏ e, R14.E14A.Slater.act1 (so φ) (al L M ε φ) i e (σ e) (x e) =
      al L M ε φ (σ i) (x i) * ∏ e ∈ univ.erase i, so φ (σ e) (x e) := fun σ => by
    rw [← mul_prod_erase univ _ (mem_univ i)]
    congr 1
    · unfold R14.E14A.Slater.act1; rw [ite_eq_left rfl]
    · exact prod_congr rfl fun e he => by unfold R14.E14A.Slater.act1; rw [ite_eq_right (ne_of_mem_erase he)]
  simp_rw [r]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  unfold al; ring

/-- The one-body form of a function on the plane waves `B`. -/
lemma one_en {χ : Z → ℂ} (z : ∀ a ∉ B, χ a = 0) : (∑ a ∈ B, conj (χ a) *
    (((nsq (pt L a) / 2 : ℝ) : ℂ) * χ a + (ε : ℂ) * (χ (a + kv M) + χ (a + -kv M)))).re =
    ∑' a, (nsq (pt L a) / 2 * ‖χ a‖ ^ 2 + ε * (2 * (conj (χ a) * χ (a + kv M)).re)) := by
  have e2 : (∑ a ∈ B, conj (χ a) * χ (a + -kv M)).re = (∑ a ∈ B, conj (χ a) * χ (a + kv M)).re := by
    have t1 : HasSum (fun a => conj (χ a) * χ (a + -kv M)) (∑ a ∈ B, conj (χ a) * χ (a + -kv M)) :=
      hasSum_sum_of_ne_finset_zero fun a ha => by rw [z a ha]; simp
    have t2 : HasSum (fun a => conj (χ a) * χ (a + kv M)) (∑ a ∈ B, conj (χ a) * χ (a + kv M)) :=
      hasSum_sum_of_ne_finset_zero fun a ha => by rw [z a ha]; simp
    have t3 := (Equiv.hasSum_iff (Equiv.addRight (kv M))).2 t1
    have t4 := Complex.hasSum_re t3
    have t5 := Complex.hasSum_re t2
    refine HasSum.unique t4 (t5.congr_fun fun a => ?_)
    simp only [Function.comp, Equiv.coe_addRight, add_neg_cancel_right]
    rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  rw [tsum_eq_sum (s := B) fun a ha => by rw [z a ha]; simp]
  have e3 : ∀ a, conj (χ a) * (((nsq (pt L a) / 2 : ℝ) : ℂ) * χ a + (ε : ℂ) * (χ (a + kv M) + χ (a + -kv M))) =
      ((nsq (pt L a) / 2 * ‖χ a‖ ^ 2 : ℝ) : ℂ) + (ε : ℂ) * (conj (χ a) * χ (a + kv M)) +
        (ε : ℂ) * (conj (χ a) * χ (a + -kv M)) := fun a => by
    have : ((‖χ a‖ ^ 2 : ℝ) : ℂ) = conj (χ a) * χ a := by rw [Complex.conj_mul']; push_cast; rfl
    rw [Complex.ofReal_mul, this]; ring
  simp_rw [e3]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, Complex.add_re,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, e2, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.re_sum]
  ring

lemma ov_al (h : In B L φ) (o : El N) : (R14.E14A.Slater.ov (so φ o) (al L M ε φ o)).re =
    ∑' a, (nsq (pt L a) / 2 * ‖φ (finProdFinEquiv.symm o).1 a‖ ^ 2 + ε * (2 *
      (conj (φ (finProdFinEquiv.symm o).1 a) * φ (finProdFinEquiv.symm o).1 (a + kv M)).re)) := by
  set i := (finProdFinEquiv.symm o).1 with hi
  set s := (finProdFinEquiv.symm o).2 with hs
  have z := h.2 i
  rw [← one_en z]
  congr 1
  unfold R14.E14A.Slater.ov
  rw [(fin_sum (B := B) fun p hp => ?_).tsum_eq, sum_product]
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single s (fun t _ ht => ?_) (by simp)]
    · unfold al so; simp only [← hs, ← hi, ite_true]
    · unfold so; simp only [← hs]; rw [ite_eq_right ht]; simp
  · unfold so
    simp only [← hi, z _ hp]; simp

/-- Two electrons in each orbital: the energy without interaction is twice the energy of the orbitals. -/
theorem free_psi (h : In B L φ) : free L M ε (Psi φ) = 2 * Energy L M ε φ := by
  set c : ℂ := ((1 / √((N * 2).factorial : ℝ) : ℝ) : ℂ) with hc
  have t := (R14.E14A.Slater.one_body (ψ := so φ) (α := al L M ε φ) (fun o => (R14.E14A.Waves.so_one h.1 o).summable)
    (R14.E14A.Waves.so_on h.1) (fun o => summable_of_ne_finset_zero (s := B ×ˢ (univ : Finset (Fin 2)) ∪
      (B.image (· + -kv M) ∪ B.image (· + kv M)) ×ˢ (univ : Finset (Fin 2))) fun p hp => ?_)).mul_left (c * c)
  · have e : ∀ x, conj (Psi φ x) * T L M ε (Psi φ) x = c * c * ∑ i, conj (R14.E14A.Slater.amp (fun _ => so φ) x) *
        R14.E14A.Slater.amp (R14.E14A.Slater.act1 (so φ) (al L M ε φ) i) x := fun x => by
      rw [T_psi, show Psi φ x = c * R14.E14A.Slater.amp (fun _ => so φ) x from rfl, map_mul, hc, Complex.conj_ofReal, ← hc,
        ← mul_sum, ← mul_sum]; ring
    unfold free
    simp_rw [e]
    rw [t.tsum_eq, ← mul_assoc, R14.E14A.Waves.cc, one_mul, Complex.re_sum]
    simp_rw [ov_al h]
    rw [Equiv.sum_comp finProdFinEquiv.symm fun p : Fin N × Fin 2 => ∑' a, (nsq (pt L a) / 2 * ‖φ p.1 a‖ ^ 2 + ε * (2 *
      (conj (φ p.1 a) * φ p.1 (a + kv M)).re)), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    unfold Energy
    rw [mul_sum]
    exact sum_congr rfl fun i _ => (two_mul _).symm
  · simp only [mem_union, mem_product, mem_image, mem_univ, and_true, not_or, not_exists, not_and] at hp
    have a1 : p.1 + kv M ∉ B := fun q => hp.2.1 _ q (by abel)
    have a2 : p.1 + -kv M ∉ B := fun q => hp.2.2 _ q (by abel)
    unfold al so
    simp only [h.2 _ _ hp.1, h.2 _ _ a1, h.2 _ _ a2]; simp

local notation "NF" => R14.E14A.Reader.Ne
/-- `B` contains the Fermi sphere and its translates by the wave vector. -/
def Big (B : Finset Z) (L : ℝ) (M : ℕ) : Prop := ∀ a : Z, nsq (pt L a) < 1 → a ∈ B ∧ a + kv M ∈ B ∧ a - kv M ∈ B
variable {m : ℝ}

/-! ### The one-body gap at small `ε` -/
lemma shift_le {f : Z → ℝ} (f0 : ∀ a, 0 ≤ f a) (h : ∀ a ∉ B, f a = 0) (q : Z) : ∑ a ∈ B, f (a + q) ≤ ∑ a ∈ B, f a := by
  have t : HasSum f (∑ a ∈ B, f a) := hasSum_sum_of_ne_finset_zero h
  exact sum_le_hasSum B (fun _ _ => f0 _) ((Equiv.hasSum_iff (Equiv.addRight q)).2 t)

lemma form (ψ : B → ℂ) : |qf (A B L M ε) ψ - ∑ a : B, nsq (pt L a) / 2 * ‖ψ a‖ ^ 2| ≤ 2 * |ε| * ∑ a, ‖ψ a‖ ^ 2 := by
  let G : Z → ℂ := fun a => if h : a ∈ B then ψ ⟨a, h⟩ else 0
  have hG : ∀ b ∉ B, G b = 0 := fun b hb => dite_eq_right hb
  have g : ∀ b : B, ψ b = G b := fun b => by simp [G]
  have q0 : qf (A B L M ε) ψ - ∑ a : B, nsq (pt L a) / 2 * ‖ψ a‖ ^ 2 =
      ∑ a : B, ε * (conj (G a) * (G (a + kv M) + G (a + -kv M))).re := by
    unfold qf
    rw [Complex.re_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [g]
    rw [A_row hG, mul_add, mul_left_comm, mul_left_comm (conj (G a)), Complex.conj_mul', Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  rw [q0]
  have b : ∀ a : B, |ε * (conj (G a) * (G (a + kv M) + G (a + -kv M))).re| ≤
      |ε| * (‖G a‖ ^ 2 + (‖G (a + kv M)‖ ^ 2 + ‖G (a + -kv M)‖ ^ 2) / 2) := fun a => by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _)
    rw [norm_mul, RCLike.norm_conj]
    have := norm_add_le (G (a + kv M)) (G (a + -kv M))
    nlinarith [norm_nonneg (G a), sq_nonneg (‖G a‖ - ‖G (a + kv M)‖), sq_nonneg (‖G a‖ - ‖G (a + -kv M)‖),
      mul_le_mul_of_nonneg_left this (norm_nonneg (G a))]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => b a).trans ?_)
  have n : ∑ a : B, ‖ψ a‖ ^ 2 = ∑ a ∈ B, ‖G a‖ ^ 2 := by
    simp_rw [g]; exact sum_coe_sort B fun a => ‖G a‖ ^ 2
  have s : ∀ q, ∑ a ∈ B, ‖G (a + q)‖ ^ 2 ≤ ∑ a ∈ B, ‖G a‖ ^ 2 :=
    shift_le (f := fun a => ‖G a‖ ^ 2) (fun _ => sq_nonneg _) fun a ha => by simp [hG a ha]
  rw [n, ← mul_sum, sum_coe_sort B fun a => ‖G a‖ ^ 2 + (‖G (a + kv M)‖ ^ 2 + ‖G (a + -kv M)‖ ^ 2) / 2, sum_add_distrib,
    ← sum_div, sum_add_distrib]
  nlinarith [s (kv M), s (-kv M), abs_nonneg ε]

lemma occ_card (hB : Big B L M) : (univ.filter fun a : B => nsq (pt L a) < 1).card = NF L := by
  unfold R14.E14A.Reader.Ne
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun a => ⟨a.1, a.2⟩, fun a => ⟨⟨a.1, (hB a.1 a.2).1⟩, a.2⟩, fun _ => rfl, fun _ => rfl⟩

/-! ### The density matrix -/
/-- The density matrix on `B`. -/
def gam (B : Finset Z) {N : ℕ} (φ : Fin N → Z → ℂ) : Matrix B B ℂ := fun a b => dm φ a b
lemma gam_apply (a b : B) : gam B φ a b = ∑ i, φ i a * conj (φ i b) := rfl

lemma H_eq (M0 : 0 < M) : R12.E12C.Reader.H B L M ε = A B L M ε := by
  ext a b
  unfold R12.E12C.Reader.H A
  have c0 : ((b : Z) = a) = (a = b) := propext ⟨fun h => Subtype.ext h.symm, fun h => by rw [h]⟩
  have c2 : ((b : Z) = a + -kv M) = ((a : Z) = b + kv M) := propext ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  have x : ¬ ((b : Z) = a + kv M ∧ (a : Z) = b + kv M) := fun ⟨p, q⟩ => by
    have r := congrArg (fun z : Z => z.2.2) (p.trans (congrArg (· + kv M) q))
    simp only [kv, Prod.snd_add] at r
    omega
  simp only [c0, c2]
  show (if a = b then ((nsq (pt L a) / 2 : ℝ) : ℂ) else 0) + (ε : ℂ) *
    (if (b : Z) = a + kv M ∨ (a : Z) = b + kv M then 1 else 0) = _
  congr 2
  by_cases p : (b : Z) = a + kv M <;> by_cases q : (a : Z) = b + kv M
  · exact absurd ⟨p, q⟩ x
  · rw [ite_eq_left (Or.inl p), ite_eq_left p, ite_eq_right q, add_zero]
  · rw [ite_eq_left (Or.inr q), ite_eq_right p, ite_eq_left q, zero_add]
  · rw [ite_eq_right (not_or.2 ⟨p, q⟩), ite_eq_right p, ite_eq_right q, add_zero]

lemma trace_energy (h : ∀ i, ∀ a ∉ B, φ i a = 0) : (A B L M ε * gam B φ).trace.re = Energy L M ε φ := by
  have : (A B L M ε * gam B φ).trace = ∑ i, ∑ a ∈ B, conj (φ i a) *
      (((nsq (pt L a) / 2 : ℝ) : ℂ) * φ i a + (ε : ℂ) * (φ i (a + kv M) + φ i (a + -kv M))) := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, gam_apply, mul_sum]
    have : ∀ a : B, ∑ b : B, ∑ i, A B L M ε a b * (φ i b * conj (φ i a)) = ∑ i, conj (φ i a) *
        (((nsq (pt L a) / 2 : ℝ) : ℂ) * φ i a + (ε : ℂ) * (φ i (a + kv M) + φ i (a + -kv M))) := fun a => by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← A_row (h i) a, mul_sum]
      exact sum_congr rfl fun b _ => by ring
    simp_rw [this]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_coe_sort B fun a => conj (φ i a) *
      (((nsq (pt L a) / 2 : ℝ) : ℂ) * φ i a + (ε : ℂ) * (φ i (a + kv M) + φ i (a + -kv M)))
  rw [this, Complex.re_sum]
  exact sum_congr rfl fun i _ => one_en (h i)

lemma on_box (h : In B L φ) (i j : Fin N) : ∑ a : B, conj (φ i a) * φ j a = if i = j then 1 else 0 := by
  rw [← h.1.2 i j, sum_coe_sort B fun a => conj (φ i a) * φ j a]
  exact (tsum_eq_sum fun a ha => by rw [h.2 i a ha]; simp).symm

lemma gam_proj (h : In B L φ) : (gam B φ).IsHermitian ∧ gam B φ * gam B φ = gam B φ ∧ (gam B φ).trace = N := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    rw [Matrix.conjTranspose_apply]
    simp only [gam_apply]
    rw [Complex.star_def, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_conj, mul_comm]
  · ext a b
    rw [Matrix.mul_apply]
    simp only [gam_apply]
    have : ∀ c : B, (∑ i, φ i a * conj (φ i c)) * ∑ j, φ j c * conj (φ j b) =
        ∑ i, ∑ j, φ i a * conj (φ j b) * (conj (φ i c) * φ j c) := fun c => by
      rw [sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp_rw [← mul_sum, on_box h]; simp
  · unfold Matrix.trace
    simp only [Matrix.diag_apply, gam_apply]
    rw [sum_comm]
    have : ∀ i, ∑ a : B, φ i a * conj (φ i a) = 1 := fun i => by
      have := on_box h i i
      rw [ite_eq_left rfl] at this
      rw [← this]; exact sum_congr rfl fun a _ => mul_comm _ _
    simp_rw [this]; simp

end R15.X15C.Free
#print axioms R15.X15C.Free.free_psi
#print axioms R15.X15C.Free.form
#print axioms R15.X15C.Free.trace_energy