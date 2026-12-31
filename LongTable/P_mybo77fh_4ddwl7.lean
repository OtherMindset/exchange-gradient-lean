import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!
Exchange gradient, X15C file 1 of 4 (supporting). Antisymmetric functions of `n` particles, each with a finite set `X` of labels, and a
sum over particles of one-body operators with a gap between the `n`-th and the next one-body level: the energy above the
filled level is at least the gap times the weight outside the determinant of the `n` lowest orbitals (`gap_ineq`, `minimum`). Then: how many eigenvalues of a Hermitian
matrix lie below a value separating two blocks (`count`), two spin directions (`spin`), the filled levels (`fill`).
Headline theorems and reader's form: file 4.
-/
open Finset
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace R15.X15C.Fock
variable {ι X J : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

/-- Product of orbitals: particle `i` in orbital `j i`. -/
def pr (u : J → X → ℂ) (j : ι → J) (x : ι → X) : ℂ := ∏ i, u (j i) (x i)
/-- Coefficient of `Ψ` along a product of orbitals. -/
def co (u : J → X → ℂ) (Ψ : (ι → X) → ℂ) (j : ι → J) : ℂ := ∑ x, conj (pr u j x) * Ψ x
/-- Sum over the particles of the one-body operator `h`. -/
def op (h : X → X → ℂ) (Ψ : (ι → X) → ℂ) (x : ι → X) : ℂ := ∑ i, ∑ y, h (x i) y * Ψ (Function.update x i y)
/-- Antisymmetric functions. -/
def Anti {Y : Type*} (Ψ : (ι → Y) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm ι) (x : ι → Y), Ψ (fun e => x (σ e)) = ((σ.sign : ℤ) : ℂ) * Ψ x
/-- `u` is an orthonormal basis of eigenvectors of `h` with eigenvalues `e`. -/
structure Eig (h : X → X → ℂ) (u : J → X → ℂ) (e : J → ℝ) : Prop where
  on : ∀ j j', ∑ x, conj (u j x) * u j' x = if j = j' then 1 else 0
  cp : ∀ x y, ∑ j, u j x * conj (u j y) = if x = y then 1 else 0
  ev : ∀ j x, ∑ y, h x y * u j y = e j * u j x

variable {h : X → X → ℂ} {u : J → X → ℂ} {e : J → ℝ} {Ψ : (ι → X) → ℂ}

lemma pr_on (H : Eig h u e) (j j' : ι → J) : ∑ x, conj (pr u j x) * pr u j' x = if j = j' then 1 else 0 := by
  have : ∀ x : ι → X, conj (pr u j x) * pr u j' x = ∏ i, (conj (u (j i) (x i)) * u (j' i) (x i)) := fun x => by
    unfold pr; rw [map_prod, prod_mul_distrib]
  simp_rw [this]
  have t := (prod_univ_sum (fun _ : ι => (univ : Finset X)) fun i y => conj (u (j i) y) * u (j' i) y).symm
  rw [Fintype.piFinset_univ] at t
  rw [t]
  simp_rw [H.on]
  by_cases q : j = j'
  · subst q; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 q
    rw [ite_eq_right q]; exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma pr_cp (H : Eig h u e) (x y : ι → X) : ∑ j : ι → J, pr u j x * conj (pr u j y) = if x = y then 1 else 0 := by
  have : ∀ j : ι → J, pr u j x * conj (pr u j y) = ∏ i, (u (j i) (x i) * conj (u (j i) (y i))) := fun j => by
    unfold pr; rw [map_prod, prod_mul_distrib]
  simp_rw [this]
  have t := (prod_univ_sum (fun _ : ι => (univ : Finset J)) fun i l => u l (x i) * conj (u l (y i))).symm
  rw [Fintype.piFinset_univ] at t
  rw [t]
  simp_rw [H.cp]
  by_cases q : x = y
  · subst q; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 q
    rw [ite_eq_right q]; exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma expand (H : Eig h u e) (Ψ : (ι → X) → ℂ) (x : ι → X) : Ψ x = ∑ j : ι → J, co u Ψ j * pr u j x := by
  unfold co
  simp_rw [sum_mul]
  rw [sum_comm]
  have : ∀ y : ι → X, ∑ j : ι → J, conj (pr u j y) * Ψ y * pr u j x = Ψ y * if x = y then 1 else 0 := fun y => by
    rw [← pr_cp H x y, mul_sum]; exact sum_congr rfl fun j _ => by ring
  simp_rw [this]; simp

lemma inner (H : Eig h u e) (c d : (ι → J) → ℂ) :
    ∑ x : ι → X, conj (∑ j, c j * pr u j x) * ∑ j, d j * pr u j x = ∑ j, conj (c j) * d j := by
  have : ∀ x : ι → X, conj (∑ j, c j * pr u j x) * ∑ j, d j * pr u j x =
      ∑ j, ∑ j', conj (c j) * d j' * (conj (pr u j x) * pr u j' x) := fun x => by
    rw [map_sum, sum_mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by rw [map_mul]; ring
  simp_rw [this]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, pr_on H]; simp

lemma nsum (H : Eig h u e) (Ψ : (ι → X) → ℂ) : ∑ x, ‖Ψ x‖ ^ 2 = ∑ j : ι → J, ‖co u Ψ j‖ ^ 2 := by
  have s : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := fun z => by rw [Complex.conj_mul']; push_cast; rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [s]
  rw [← inner H]
  exact sum_congr rfl fun x _ => by rw [← expand H]

lemma op_pr (H : Eig h u e) (j : ι → J) (x : ι → X) :
    op h (pr u j) x = ((∑ i, e (j i) : ℝ) : ℂ) * pr u j x := by
  unfold op
  rw [Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have : ∀ y, h (x i) y * pr u j (Function.update x i y) = h (x i) y * u (j i) y * ∏ k ∈ univ.erase i, u (j k) (x k) :=
    fun y => by
      unfold pr
      rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self, mul_assoc]
      congr 2
      exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  simp_rw [this]
  rw [← sum_mul, H.ev]
  unfold pr
  rw [← mul_prod_erase univ _ (mem_univ i)]; ring

lemma op_expand (H : Eig h u e) (Ψ : (ι → X) → ℂ) (x : ι → X) :
    op h Ψ x = ∑ j : ι → J, ((∑ i, e (j i) : ℝ) : ℂ) * co u Ψ j * pr u j x := by
  have : ∀ j : ι → J, ((∑ i, e (j i) : ℝ) : ℂ) * co u Ψ j * pr u j x = co u Ψ j * op h (pr u j) x := fun j => by
    rw [op_pr H]; ring
  simp_rw [this]
  unfold op
  simp_rw [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  symm
  rw [expand H Ψ (Function.update x i y), mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- The energy in the basis of products of eigenvectors. -/
lemma energy (H : Eig h u e) (Ψ : (ι → X) → ℂ) :
    ∑ x, conj (Ψ x) * op h Ψ x = ((∑ j : ι → J, (∑ i, e (j i)) * ‖co u Ψ j‖ ^ 2 : ℝ) : ℂ) := by
  have : ∀ x, conj (Ψ x) * op h Ψ x = conj (∑ j : ι → J, co u Ψ j * pr u j x) *
      ∑ j : ι → J, ((∑ i, e (j i) : ℝ) : ℂ) * co u Ψ j * pr u j x := fun x => by rw [← expand H, op_expand H]
  simp_rw [this]
  rw [inner H, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul]
  have : ((‖co u Ψ j‖ ^ 2 : ℝ) : ℂ) = conj (co u Ψ j) * co u Ψ j := by rw [Complex.conj_mul']; push_cast; rfl
  rw [this]; ring

lemma co_perm (a : Anti Ψ) (σ : Equiv.Perm ι) (j : ι → J) :
    co u Ψ (fun i => j (σ i)) = ((σ.sign : ℤ) : ℂ) * co u Ψ j := by
  unfold co
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ⁻¹ (Equiv.refl X)), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have q : (Equiv.arrowCongr σ⁻¹ (Equiv.refl X)) x = fun i => x (σ i) := by
    funext i; simp [Equiv.arrowCongr, Equiv.Perm.inv_def]
  rw [q, a]
  have : pr u (fun i => j (σ i)) (fun i => x (σ i)) = pr u j x := Equiv.prod_comp σ fun i => u (j i) (x i)
  rw [this]; ring

lemma co_inj (a : Anti Ψ) {j : ι → J} (nj : ¬ Function.Injective j) : co u Ψ j = 0 := by
  unfold Function.Injective at nj
  push Not at nj
  obtain ⟨p, q, e, ne⟩ := nj
  have t := co_perm (u := u) a (Equiv.swap p q) j
  have s : (fun i => j (Equiv.swap p q i)) = j := by
    funext i
    rcases eq_or_ne i p with rfl | h1
    · rw [Equiv.swap_apply_left, e]
    · rcases eq_or_ne i q with rfl | h2
      · rw [Equiv.swap_apply_right, e]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [s, Equiv.Perm.sign_swap ne] at t
  have t : co u Ψ j = -co u Ψ j := by simpa using t
  have : (2:ℂ) * co u Ψ j = 0 := by linear_combination t
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-- Choosing other levels than the filled ones costs at least the gap. -/
lemma levels {F G : Finset J} (c : G.card = F.card) {a g : ℝ} (g0 : 0 ≤ g) (h1 : ∀ j ∈ F, e j ≤ a)
    (h2 : ∀ j ∉ F, a + g ≤ e j) (ne : G ≠ F) : ∑ j ∈ F, e j + g ≤ ∑ j ∈ G, e j := by
  have s1 := sum_inter_add_sum_sdiff G F e
  have s2 := sum_inter_add_sum_sdiff F G e
  rw [inter_comm] at s2
  have k : (G \ F).card = (F \ G).card := card_sdiff_comm c
  have k0 : (1:ℝ) ≤ (G \ F).card := by
    have : (G \ F).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro z
      exact ne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.1 z) c.ge)
    exact_mod_cast this.card_pos
  have b1 : ((G \ F).card : ℝ) * (a + g) ≤ ∑ j ∈ G \ F, e j := by
    rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun j hj => h2 j (mem_sdiff.1 hj).2
  have b2 : ∑ j ∈ F \ G, e j ≤ ((F \ G).card : ℝ) * a := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun j hj => h1 j (mem_sdiff.1 hj).1
  rw [← k] at b2
  nlinarith

/-- **The gap inequality.** `F` holds the `n` lowest levels. The energy of an antisymmetric `Ψ` exceeds the filled level
times the norm by at least the gap times the weight of `Ψ` outside the configurations of `F`. -/
theorem gap_ineq (H : Eig h u e) (a : Anti Ψ) {F : Finset J} (c : F.card = Fintype.card ι) {t g : ℝ} (g0 : 0 ≤ g)
    (h1 : ∀ j ∈ F, e j ≤ t) (h2 : ∀ j ∉ F, t + g ≤ e j) :
    (∑ j ∈ F, e j) * ∑ x, ‖Ψ x‖ ^ 2 + g * ∑ j ∈ univ.filter (fun j : ι → J => univ.image j ≠ F), ‖co u Ψ j‖ ^ 2 ≤
      (∑ x, conj (Ψ x) * op h Ψ x).re := by
  rw [energy H, Complex.ofReal_re, nsum H, mul_sum, mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases i : Function.Injective j
  · have s : ∑ i, e (j i) = ∑ l ∈ univ.image j, e l := (sum_image fun _ _ _ _ h => i h).symm
    rw [s]
    split_ifs with q
    · have := levels (e := e) (F := F) (G := univ.image j) (by rw [card_image_of_injective _ i, c]; rfl) g0 h1 h2 q
      nlinarith [sq_nonneg ‖co u Ψ j‖]
    · rw [not_not.1 q, add_zero]
  · rw [co_inj a i]; simp

/-- A function without weight outside `F` is a multiple of the determinant of the orbitals of `F`. -/
theorem is_det (H : Eig h u e) (a : Anti Ψ) (j0 : ι → J) (i0 : Function.Injective j0)
    (z : ∀ j : ι → J, univ.image j ≠ univ.image j0 → co u Ψ j = 0) (x : ι → X) :
    Ψ x = co u Ψ j0 * Matrix.det (Matrix.of fun o i => u (j0 o) (x i)) := by
  rw [expand H Ψ x, Matrix.det_apply', mul_sum]
  symm
  refine sum_of_injOn (fun σ : Equiv.Perm ι => fun i => j0 (σ i)) ?_ (fun _ _ => mem_coe.2 (mem_univ _)) ?_ ?_
  · intro σ _ τ _ h
    exact Equiv.ext fun i => i0 (congrFun h i)
  · intro j _ hj
    by_cases i : Function.Injective j
    · by_cases q : univ.image j = univ.image j0
      · exfalso
        apply hj
        have m : ∀ i, ∃ k, j0 k = j i := fun i => by
          have : j i ∈ univ.image j0 := q ▸ mem_image_of_mem j (mem_univ i)
          obtain ⟨k, -, hk⟩ := mem_image.1 this
          exact ⟨k, hk⟩
        choose s hs using m
        have si : Function.Injective s := fun p q h => i (by rw [← hs, ← hs, h])
        exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 si), mem_coe.2 (mem_univ _), funext hs⟩
      · rw [z j q, zero_mul]
    · rw [co_inj a i, zero_mul]
  · intro σ _
    rw [co_perm a]
    unfold pr
    simp only [Matrix.of_apply]; ring

/-- **The minimum.** With a gap, a normalised antisymmetric function whose energy is at most the filled level is a phase
times the normalised determinant `Φ` of the filled orbitals; and no normalised antisymmetric function goes below. -/
theorem minimum (H : Eig h u e) (j0 : ι → J) (i0 : Function.Injective j0) {t g : ℝ} (g0 : 0 < g)
    (h1 : ∀ i, e (j0 i) ≤ t) (h2 : ∀ j, (∀ i, j ≠ j0 i) → t + g ≤ e j) (a : Anti Ψ) (n : ∑ x, ‖Ψ x‖ ^ 2 = 1) :
    ∑ i, e (j0 i) ≤ (∑ x, conj (Ψ x) * op h Ψ x).re ∧
    ((∑ x, conj (Ψ x) * op h Ψ x).re ≤ ∑ i, e (j0 i) →
      ∀ x, Ψ x = co u Ψ j0 * Matrix.det (Matrix.of fun o i => u (j0 o) (x i))) := by
  have k := gap_ineq H a (F := univ.image j0) (by rw [card_image_of_injective _ i0]; rfl) g0.le
    (fun j hj => by obtain ⟨i, -, rfl⟩ := mem_image.1 hj; exact h1 i)
    (fun j hj => h2 j fun i q => hj (q ▸ mem_image_of_mem j0 (mem_univ i)))
  rw [n, mul_one, sum_image fun _ _ _ _ h => i0 h] at k
  set R := ∑ j ∈ univ.filter (fun j : ι → J => univ.image j ≠ univ.image j0), ‖co u Ψ j‖ ^ 2 with hR
  have R0 : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by nlinarith, fun l => is_det H a j0 i0 fun j hj => ?_⟩
  have z : R = 0 := by nlinarith
  have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 z j (mem_filter.2 ⟨mem_univ _, hj⟩)
  simpa using this

/-- The determinant of the filled orbitals is an eigenfunction. -/
lemma op_det (H : Eig h u e) (j0 : ι → J) (x : ι → X) :
    op h (fun y => Matrix.det (Matrix.of fun o i => u (j0 o) (y i))) x =
      ((∑ i, e (j0 i) : ℝ) : ℂ) * Matrix.det (Matrix.of fun o i => u (j0 o) (x i)) := by
  have d : ∀ y : ι → X, Matrix.det (Matrix.of fun o i => u (j0 o) (y i)) =
      ∑ σ : Equiv.Perm ι, ((σ.sign : ℤ) : ℂ) * pr u (fun i => j0 (σ i)) y := fun y => Matrix.det_apply' _
  simp_rw [d]
  have : ∀ σ : Equiv.Perm ι, ((∑ i, e (j0 i) : ℝ) : ℂ) * (((σ.sign : ℤ) : ℂ) * pr u (fun i => j0 (σ i)) x) =
      ((σ.sign : ℤ) : ℂ) * op h (pr u fun i => j0 (σ i)) x := fun σ => by
    rw [op_pr H, Equiv.sum_comp σ fun i => e (j0 i)]; ring
  rw [mul_sum]
  simp_rw [this]
  unfold op
  simp_rw [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun σ _ => by ring
end R15.X15C.Fock

/-! ### One-particle levels -/
namespace R15.X15C.Fock
variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The eigenvectors of a Hermitian matrix. -/
lemma eig_exists (A : Matrix β β ℂ) (hA : A.IsHermitian) : ∃ (w : β → β → ℂ) (l : β → ℝ), Eig A w l := by
  have U := hA.eigenvectorUnitary.2
  have U1 := Matrix.mem_unitaryGroup_iff'.1 U
  have U2 := Matrix.mem_unitaryGroup_iff.1 U
  refine ⟨fun j x => (hA.eigenvectorUnitary : Matrix β β ℂ) x j, hA.eigenvalues, fun j j' => ?_, fun x y => ?_, fun j x => ?_⟩
  · have := congrFun (congrFun U1 j) j'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]; rfl
  · have := congrFun (congrFun U2 x) y
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]; rfl
  · have := congrFun (hA.mulVec_eigenvectorBasis j) x
    simpa [Matrix.mulVec, dotProduct] using this

/-- The real form of `A`. -/
def qf (A : Matrix β β ℂ) (ψ : β → ℂ) : ℝ := (∑ a, conj (ψ a) * ∑ b, A a b * ψ b).re

variable {A : Matrix β β ℂ} {w : β → β → ℂ} {l : β → ℝ}

lemma comb_inner (H : Eig A w l) (c d : β → ℂ) :
    ∑ x, conj (∑ j, c j * w j x) * ∑ j, d j * w j x = ∑ j, conj (c j) * d j := by
  have : ∀ x, conj (∑ j, c j * w j x) * ∑ j, d j * w j x = ∑ j, ∑ j', conj (c j) * d j' * (conj (w j x) * w j' x) :=
    fun x => by
      rw [map_sum, sum_mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by rw [map_mul]; ring
  simp_rw [this]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, H.on]; simp

lemma comb_norm (H : Eig A w l) (c : β → ℂ) : ∑ x, ‖∑ j, c j * w j x‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  have s : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := fun z => by rw [Complex.conj_mul']; push_cast; rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [s]
  exact comb_inner H c c

lemma comb_qf (H : Eig A w l) (c : β → ℂ) : qf A (fun x => ∑ j, c j * w j x) = ∑ j, l j * ‖c j‖ ^ 2 := by
  have : ∀ a, ∑ b, A a b * ∑ j, c j * w j b = ∑ j, (l j * c j) * w j a := fun a => by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have := H.ev j a
    rw [mul_right_comm, ← this, sum_mul]
    exact sum_congr rfl fun b _ => by ring
  unfold qf
  simp_rw [this]
  rw [comb_inner H c fun j => l j * c j, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- More vectors than conditions: a combination that vanishes on `O`. -/
lemma vanish (w : β → β → ℂ) {G O : Finset β} (h : O.card < G.card) :
    ∃ c : β → ℂ, c ≠ 0 ∧ (∀ j ∉ G, c j = 0) ∧ ∀ a ∈ O, ∑ j, c j * w j a = 0 := by
  let f : (G → ℂ) →ₗ[ℂ] (O → ℂ) :=
    { toFun := fun c a => ∑ j : G, c j * w j a
      map_add' := fun c d => by ext a; simp [add_mul, sum_add_distrib]
      map_smul' := fun r c => by ext a; simp [mul_sum, mul_assoc] }
  have k : LinearMap.ker f ≠ ⊥ := f.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  refine ⟨fun j => if q : j ∈ G then c ⟨j, q⟩ else 0, ?_, fun j hj => dite_eq_right hj, fun a ha => ?_⟩
  · intro z
    apply c0
    funext j
    have := congrFun z j
    simpa using this
  · have := congrFun (LinearMap.mem_ker.1 hc) ⟨a, ha⟩
    have e : ∑ j : G, c j * w j a = 0 := this
    refine Eq.trans ?_ e
    rw [← sum_subset (subset_univ G) fun j _ hj => by simp [hj], ← sum_coe_sort G]
    exact sum_congr rfl fun j _ => by simp

/-- **Counting the levels below `μ`.** -/
theorem count (H : Eig A w l) {O : Finset β} {μ d : ℝ} (d0 : 0 < d)
    (lo : ∀ ψ : β → ℂ, (∀ a ∉ O, ψ a = 0) → qf A ψ ≤ (μ - d) * ∑ a, ‖ψ a‖ ^ 2)
    (hi : ∀ ψ : β → ℂ, (∀ a ∈ O, ψ a = 0) → (μ + d) * ∑ a, ‖ψ a‖ ^ 2 ≤ qf A ψ) :
    (univ.filter fun j => l j < μ).card = O.card := by
  have pos : ∀ c : β → ℂ, c ≠ 0 → 0 < ∑ j, ‖c j‖ ^ 2 := fun c c0 => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 c0
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, by have : c j ≠ 0 := hj; positivity⟩
  apply le_antisymm
  · by_contra k
    obtain ⟨c, c0, c1, c2⟩ := vanish w (not_le.1 k)
    have a := hi _ c2
    rw [comb_norm H, comb_qf H] at a
    have b : ∑ j, l j * ‖c j‖ ^ 2 ≤ μ * ∑ j, ‖c j‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      by_cases q : l j < μ
      · exact mul_le_mul_of_nonneg_right q.le (sq_nonneg _)
      · rw [c1 j (by simpa using q)]; simp
    nlinarith [pos c c0]
  · by_contra k
    have k : (Oᶜ : Finset β).card < (univ.filter fun j => l j < μ)ᶜ.card := by
      have a := card_add_card_compl O
      have b := card_add_card_compl (univ.filter fun j => l j < μ)
      omega
    obtain ⟨c, c0, c1, c2⟩ := vanish w k
    have a := lo _ fun a ha => c2 a (mem_compl.2 ha)
    rw [comb_norm H, comb_qf H] at a
    have b : μ * ∑ j, ‖c j‖ ^ 2 ≤ ∑ j, l j * ‖c j‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      by_cases q : l j < μ
      · rw [c1 j (by simpa using q)]; simp
      · exact mul_le_mul_of_nonneg_right (not_lt.1 q) (sq_nonneg _)
    nlinarith [pos c c0]

/-- Two spin directions. -/
def hs (A : Matrix β β ℂ) (p q : β × Fin 2) : ℂ := if p.2 = q.2 then A p.1 q.1 else 0
def us (w : β → β → ℂ) (j p : β × Fin 2) : ℂ := if p.2 = j.2 then w j.1 p.1 else 0

lemma spin (H : Eig A w l) : Eig (hs A) (us w) fun j => l j.1 := by
  refine ⟨fun j j' => ?_, fun x y => ?_, fun j x => ?_⟩
  · unfold us
    rw [Fintype.sum_prod_type_right]
    have : ∀ s : Fin 2, ∑ a, conj (if s = j.2 then w j.1 a else 0) * (if s = j'.2 then w j'.1 a else 0) =
        if s = j.2 ∧ s = j'.2 then (if j.1 = j'.1 then 1 else 0) else 0 := fun s => by
      rw [← H.on]
      by_cases a : s = j.2
      · by_cases b : s = j'.2
        · rw [ite_eq_left ⟨a, b⟩]; exact sum_congr rfl fun _ _ => by rw [ite_eq_left a, ite_eq_left b]
        · rw [ite_eq_right fun h => b h.2]; exact sum_eq_zero fun _ _ => by rw [ite_eq_right b, mul_zero]
      · rw [ite_eq_right fun h => a h.1]; exact sum_eq_zero fun _ _ => by rw [ite_eq_right a, map_zero, zero_mul]
    simp only [this]
    by_cases q : j.2 = j'.2
    · rw [sum_eq_single j.2 (fun s _ hs => ite_eq_right fun h => hs h.1) (by simp), ite_eq_left ⟨rfl, q⟩]
      simp [Prod.ext_iff, q]
    · rw [sum_eq_zero fun s _ => ite_eq_right fun h => q (h.1.symm.trans h.2), ite_eq_right]
      exact fun h => q (by rw [h])
  · unfold us
    rw [Fintype.sum_prod_type_right]
    have : ∀ s : Fin 2, ∑ a, (if x.2 = s then w a x.1 else 0) * conj (if y.2 = s then w a y.1 else 0) =
        if x.2 = s ∧ y.2 = s then (if x.1 = y.1 then 1 else 0) else 0 := fun s => by
      rw [← H.cp]
      by_cases a : x.2 = s <;> by_cases b : y.2 = s <;> simp [a, b]
    simp only [this]
    by_cases q : x.2 = y.2
    · rw [sum_eq_single x.2 (fun s _ hs => ite_eq_right fun h => hs h.1.symm) (by simp), ite_eq_left ⟨rfl, q.symm⟩]
      simp [Prod.ext_iff, q]
    · rw [sum_eq_zero fun s _ => ite_eq_right fun h => q (h.1.trans h.2.symm), ite_eq_right]
      exact fun h => q (by rw [h])
  · unfold hs us
    rw [Fintype.sum_prod_type_right]
    by_cases q : x.2 = j.2
    · rw [sum_eq_single x.2 (fun s _ hs => sum_eq_zero fun a _ => by simp [hs.symm]) (by simp)]
      simp only [q, ite_true]; exact H.ev _ _
    · rw [ite_eq_right q, mul_zero]
      refine sum_eq_zero fun s _ => sum_eq_zero fun a _ => ?_
      by_cases r : x.2 = s
      · subst r; simp [q]
      · simp [r]

/-- The lowest `N` levels, each with both spins, numbered by `Fin (N * 2)`, and the gap above them. -/
theorem fill (H : Eig A w l) {O : Finset β} {μ d : ℝ} (d0 : 0 < d) {N : ℕ} (N0 : O.card = N)
    (lo : ∀ ψ : β → ℂ, (∀ a ∉ O, ψ a = 0) → qf A ψ ≤ (μ - d) * ∑ a, ‖ψ a‖ ^ 2)
    (hi : ∀ ψ : β → ℂ, (∀ a ∈ O, ψ a = 0) → (μ + d) * ∑ a, ‖ψ a‖ ^ 2 ≤ qf A ψ) :
    ∃ (f : Fin N → β) (t g : ℝ), Function.Injective f ∧ 0 < g ∧ (∀ i, l (f i) ≤ t) ∧ ∀ j, (∀ i, j ≠ f i) → t + g ≤ l j := by
  set F := univ.filter fun j => l j < μ with hF
  have c : F.card = N := (count H d0 lo hi).trans N0
  have : ∃ t < μ, ∀ j ∈ F, l j ≤ t := by
    refine ⟨(insert (μ - 1) (F.image l)).max' (insert_nonempty _ _), ?_, fun j hj => le_max' _ _
      (mem_insert_of_mem (mem_image_of_mem _ hj))⟩
    rw [max'_lt_iff]
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · linarith
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 hj).2
  obtain ⟨t, tm, ht⟩ := this
  let q := (F.equivFinOfCardEq c).symm
  refine ⟨fun i => q i, t, μ - t, fun a b h => q.injective (Subtype.ext h), by linarith, fun i => ht _ (q i).2, fun j hj => ?_⟩
  have : j ∉ F := fun h => hj (q.symm ⟨j, h⟩) (by simp)
  have : ¬ l j < μ := by simpa [hF] using this
  linarith
end R15.X15C.Fock
#print axioms R15.X15C.Fock.gap_ineq
#print axioms R15.X15C.Fock.minimum
#print axioms R15.X15C.Fock.count
#print axioms R15.X15C.Fock.spin
#print axioms R15.X15C.Fock.fill