import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
/-!
Exchange gradient, E14A file 1 of 4. The Slater-Condon rules for one-body and two-body operators in a determinant of
square-summable orbitals over an arbitrary set `X` of one-particle labels, with infinite sums over configurations.
-/
open Filter Topology Finset
open scoped ComplexConjugate
noncomputable section
namespace R14.E14A.Slater
variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Sums over configurations of products -/
theorem summable_pi {f : ι → X → ℝ} (nn : ∀ e y, 0 ≤ f e y) (h : ∀ e, Summable (f e)) :
    Summable fun x : ι → X => ∏ e, f e (x e) := by
  classical
  refine summable_of_sum_le (c := ∏ e, ∑' y, f e y) (fun x => prod_nonneg fun e _ => nn e _) fun s => ?_
  let B : Finset X := (s ×ˢ (univ : Finset ι)).image fun p => p.1 p.2
  have sub : s ⊆ Fintype.piFinset fun _ : ι => B := fun x hx => Fintype.mem_piFinset.2 fun e =>
    mem_image.2 ⟨(x, e), mem_product.2 ⟨hx, mem_univ _⟩, rfl⟩
  calc _ ≤ ∑ x ∈ Fintype.piFinset fun _ : ι => B, ∏ e, f e (x e) :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => prod_nonneg fun e _ => nn e _
    _ = ∏ e, ∑ y ∈ B, f e y := (prod_univ_sum _ _).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun e _ => sum_nonneg fun y _ => nn e y) fun e _ => (h e).sum_le_tsum _ fun y _ => nn e y

theorem hasSum_pi {K : Type*} [RCLike K] {f : ι → X → K} (h : ∀ e, Summable fun y => ‖f e y‖) :
    HasSum (fun x : ι → X => ∏ e, f e (x e)) (∏ e, ∑' y, f e y) := by
  classical
  have s : Summable fun x : ι → X => ∏ e, f e (x e) := by
    refine Summable.of_norm ((summable_pi (fun e y => norm_nonneg (f e y)) h).congr fun x => ?_)
    rw [norm_prod]
  have t : Tendsto (fun B : Finset X => Fintype.piFinset fun _ : ι => B) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun B C hBC => Fintype.piFinset_subset _ _ fun _ => hBC) fun x =>
      ⟨univ.image x, Fintype.mem_piFinset.2 fun e => mem_image_of_mem _ (mem_univ _)⟩
  have a := s.hasSum.comp t
  have b : Tendsto (fun B : Finset X => ∏ e, ∑ y ∈ B, f e y) atTop (𝓝 (∏ e, ∑' y, f e y)) :=
    tendsto_finsetProd _ fun e _ => (h e).of_norm.hasSum
  have c := tendsto_nhds_unique a (b.congr fun B => prod_univ_sum _ _)
  rw [← c]; exact s.hasSum

/-! ### Determinants -/
/-- Determinant of the matrix `χ e o (x e)`: electron `e` in position `x e`, orbital `o`, and for each
electron its own family of orbitals. -/
def amp (χ : ι → ι → X → ℂ) (x : ι → X) : ℂ := Matrix.det (Matrix.of fun o e => χ e o (x e))

lemma amp_apply (χ : ι → ι → X → ℂ) (x : ι → X) :
    amp χ x = ∑ σ : Equiv.Perm ι, ((σ.sign : ℤ) : ℂ) * ∏ e, χ e (σ e) (x e) := Matrix.det_apply' _

/-- Sum over positions of `conj ψ` times `χ`. -/
def ov (ψ χ : X → ℂ) : ℂ := ∑' y, conj (ψ y) * χ y

lemma mul_bd (z w : ℂ) : ‖conj z * w‖ ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  rw [norm_mul, RCLike.norm_conj]; nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

variable {ψ : ι → X → ℂ} {χ : ι → ι → X → ℂ}

lemma overlap (h : ∀ o, Summable fun y => ‖ψ o y‖ ^ 2) (h' : ∀ e o, Summable fun y => ‖χ e o y‖ ^ 2) :
    HasSum (fun x => conj (amp (fun _ => ψ) x) * amp χ x)
      (∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ) *
        ∏ e, ov (ψ (σ e)) (χ e (τ e))) := by
  have : ∀ x, conj (amp (fun _ => ψ) x) * amp χ x = ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
      ((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ) * ∏ e, (conj (ψ (σ e) (x e)) * χ e (τ e) (x e)) := fun x => by
    rw [amp_apply, amp_apply, map_sum, sum_mul_sum]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    rw [map_mul, map_prod, map_intCast, prod_mul_distrib]; ring
  simp_rw [this]
  refine hasSum_sum fun σ _ => hasSum_sum fun τ _ => HasSum.mul_left _ ?_
  exact hasSum_pi (f := fun e y => conj (ψ (σ e) y) * χ e (τ e) y) fun e =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => mul_bd _ _) (((h _).add (h' _ _)).div_const 2)

/-- Orthonormality. -/
def ON (ψ : ι → X → ℂ) : Prop := ∀ o o', ov (ψ o) (ψ o') = if o = o' then 1 else 0

lemma sgn_sq (σ : Equiv.Perm ι) : ((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

/-- Only the identity contributes when all but one electron are untouched. -/
lemma perm_one (m : ι → ι → ι → ℂ) (i : ι) (hm : ∀ e, e ≠ i → ∀ o o', m e o o' = if o = o' then 1 else 0)
    (σ : Equiv.Perm ι) : ∑ τ : Equiv.Perm ι, ((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ) * ∏ e, m e (σ e) (τ e) =
      m i (σ i) (σ i) := by
  rw [Fintype.sum_eq_single σ, sgn_sq, one_mul, Fintype.prod_eq_single i]
  · intro e he; rw [hm e he, ite_eq_left rfl]
  · intro τ hτ
    have : ∃ e, e ≠ i ∧ σ e ≠ τ e := by
      by_contra hc
      push Not at hc
      refine hτ (Equiv.ext fun e => ?_)
      by_cases he : e = i
      · subst he
        obtain ⟨e', h'⟩ := τ.surjective (σ e)
        by_cases q : e' = e
        · rw [← h', q]
        · exact absurd (σ.injective ((hc e' q).trans h')) q
      · exact (hc e he).symm
    obtain ⟨e, he, ne⟩ := this
    rw [prod_eq_zero (mem_univ e) (by rw [hm e he, ite_eq_right ne]), mul_zero]

/-- Only the identity and the exchange of `i` and `j` contribute when all other electrons are untouched. -/
lemma perm_two (m : ι → ι → ι → ℂ) {i j : ι} (ij : i ≠ j)
    (hm : ∀ e, e ≠ i → e ≠ j → ∀ o o', m e o o' = if o = o' then 1 else 0)
    (σ : Equiv.Perm ι) : ∑ τ : Equiv.Perm ι, ((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ) * ∏ e, m e (σ e) (τ e) =
      m i (σ i) (σ i) * m j (σ j) (σ j) - m i (σ i) (σ j) * m j (σ j) (σ i) := by
  have pr : ∀ f : ι → ℂ, (∀ e, e ≠ i → e ≠ j → f e = 1) → ∏ e, f e = f i * f j := fun f hf => by
    rw [← prod_subset (subset_univ {i, j}), prod_pair ij]
    intro e _ he
    simp only [mem_insert, mem_singleton, not_or] at he
    exact hf e he.1 he.2
  have ne : σ ≠ σ * Equiv.swap i j := fun h => ij (by
    have := congrArg (fun p : Equiv.Perm ι => p i) h
    simpa using this)
  rw [Fintype.sum_eq_add σ (σ * Equiv.swap i j) ne, sgn_sq, one_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap ij,
    pr _ fun e a b => by rw [hm e a b, ite_eq_left rfl], pr _ fun e a b => by
      rw [hm e a b, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne a b, ite_eq_left rfl]]
  · have s := sgn_sq σ
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_neg, mul_one, Units.val_neg,
      Int.cast_neg, neg_mul]
    rw [s]; ring
  · rintro τ ⟨h1, h2⟩
    have : ∃ e, e ≠ i ∧ e ≠ j ∧ σ e ≠ τ e := by
      by_contra hc
      push Not at hc
      set ρ := σ⁻¹ * τ with hρ
      have fix : ∀ e, e ≠ i → e ≠ j → ρ e = e := fun e a b => by
        rw [hρ, Equiv.Perm.mul_apply, ← hc e a b, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      have back : τ = σ * ρ := by rw [hρ, mul_inv_cancel_left]
      have mem : ∀ e, e = i ∨ e = j → ρ e = i ∨ ρ e = j := fun e he => by
        by_contra q
        push Not at q
        have := ρ.injective (fix (ρ e) q.1 q.2)
        rcases he with rfl | rfl
        · exact q.1 this
        · exact q.2 this
      rcases mem i (Or.inl rfl) with a | a
      · refine h1 (back.trans ?_)
        rcases mem j (Or.inr rfl) with b | b
        · exact absurd (ρ.injective (a.trans b.symm)) ij
        · have : ρ = 1 := Equiv.ext fun e => by
            by_cases x : e = i
            · rw [x]; exact a
            · by_cases y : e = j
              · rw [y]; exact b
              · exact fix e x y
          rw [this, mul_one]
      · refine h2 (back.trans ?_)
        rcases mem j (Or.inr rfl) with b | b
        · have : ρ = Equiv.swap i j := Equiv.ext fun e => by
            by_cases x : e = i
            · rw [x, Equiv.swap_apply_left]; exact a
            · by_cases y : e = j
              · rw [y, Equiv.swap_apply_right]; exact b
              · rw [Equiv.swap_apply_of_ne_of_ne x y]; exact fix e x y
          rw [this]
        · exact absurd (ρ.injective (a.trans b.symm)) ij
    obtain ⟨e, a, b, ne⟩ := this
    rw [prod_eq_zero (mem_univ e) (by rw [hm e a b, ite_eq_right ne]), mul_zero]

/-- A bound on the sum of `|det ψ · det χ|` that singles out electron `i`. -/
theorem amp_bound (h : ∀ o, HasSum (fun y => ‖ψ o y‖ ^ 2) 1) (h' : ∀ e o, HasSum (fun y => ‖χ e o y‖ ^ 2) 1) (i : ι) :
    Summable (fun x => ‖conj (amp (fun _ => ψ) x) * amp χ x‖) ∧
      ∑' x, ‖conj (amp (fun _ => ψ) x) * amp χ x‖ ≤
        (Fintype.card (Equiv.Perm ι) : ℝ) ^ 2 * ∑ o, ∑ o', ∑' y, ‖ψ o y‖ * ‖χ i o' y‖ := by
  have sg : ∀ σ : Equiv.Perm ι, ‖((σ.sign : ℤ) : ℂ)‖ = 1 := fun σ => by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  have le : ∀ (χ : ι → ι → X → ℂ) x, ‖amp χ x‖ ≤ ∑ σ : Equiv.Perm ι, ∏ e, ‖χ e (σ e) (x e)‖ := fun χ x => by
    rw [amp_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
    rw [norm_mul, sg, one_mul, norm_prod]
  have hp : ∀ e o o' y, ‖ψ o y‖ * ‖χ e o' y‖ ≤ (‖ψ o y‖ ^ 2 + ‖χ e o' y‖ ^ 2) / 2 := fun e o o' y => by
    nlinarith [sq_nonneg (‖ψ o y‖ - ‖χ e o' y‖)]
  have nn : ∀ e o o' y, 0 ≤ ‖ψ o y‖ * ‖χ e o' y‖ := fun e o o' y => by positivity
  have hs : ∀ e o o', Summable fun y => ‖ψ o y‖ * ‖χ e o' y‖ := fun e o o' =>
    Summable.of_nonneg_of_le (nn e o o') (hp e o o') (((h o).summable.add (h' e o').summable).div_const 2)
  have h1 : ∀ e o o', ∑' y, ‖ψ o y‖ * ‖χ e o' y‖ ≤ 1 := fun e o o' =>
    ((hs e o o').tsum_le_tsum (hp e o o') (((h o).summable.add (h' e o').summable).div_const 2)).trans
      (le_of_eq ((((h o).add (h' e o')).div_const 2).tsum_eq.trans (by norm_num)))
  have t0 : ∀ e o o', 0 ≤ ∑' y, ‖ψ o y‖ * ‖χ e o' y‖ := fun e o o' => tsum_nonneg (nn e o o')
  have S : HasSum (fun x : ι → X => ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ∏ e, ‖ψ (σ e) (x e)‖ * ‖χ e (τ e) (x e)‖)
      (∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ∏ e, ∑' y, ‖ψ (σ e) y‖ * ‖χ e (τ e) y‖) :=
    hasSum_sum fun σ _ => hasSum_sum fun τ _ =>
      hasSum_pi (f := fun e y => ‖ψ (σ e) y‖ * ‖χ e (τ e) y‖) fun e =>
        (hs e (σ e) (τ e)).congr fun y => (Real.norm_of_nonneg (nn _ _ _ _)).symm
  have b : ∀ x, ‖conj (amp (fun _ => ψ) x) * amp χ x‖ ≤
      ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ∏ e, ‖ψ (σ e) (x e)‖ * ‖χ e (τ e) (x e)‖ := fun x => by
    rw [norm_mul, RCLike.norm_conj]
    refine (mul_le_mul (le _ x) (le _ x) (norm_nonneg _) (sum_nonneg fun _ _ => prod_nonneg fun _ _ =>
      norm_nonneg _)).trans (le_of_eq ?_)
    simp_rw [sum_mul_sum, prod_mul_distrib]
  have s := Summable.of_nonneg_of_le (fun x => norm_nonneg _) b S.summable
  refine ⟨s, (s.tsum_le_tsum b S.summable).trans ?_⟩
  rw [S.tsum_eq]
  have c : ∀ σ τ : Equiv.Perm ι, ∏ e, ∑' y, ‖ψ (σ e) y‖ * ‖χ e (τ e) y‖ ≤ ∑ o, ∑ o', ∑' y, ‖ψ o y‖ * ‖χ i o' y‖ :=
    fun σ τ => by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      calc _ ≤ (∑' y, ‖ψ (σ i) y‖ * ‖χ i (τ i) y‖) * 1 := mul_le_mul_of_nonneg_left
            (prod_le_one₀ (fun e _ => t0 _ _ _) fun e _ => h1 _ _ _) (t0 _ _ _)
        _ ≤ ∑ o', ∑' y, ‖ψ (σ i) y‖ * ‖χ i o' y‖ := by
            rw [mul_one]
            exact single_le_sum (f := fun o' => ∑' y, ‖ψ (σ i) y‖ * ‖χ i o' y‖) (fun _ _ => t0 _ _ _) (mem_univ _)
        _ ≤ _ := single_le_sum (f := fun o => ∑ o', ∑' y, ‖ψ o y‖ * ‖χ i o' y‖)
            (fun _ _ => sum_nonneg fun _ _ => t0 _ _ _) (mem_univ _)
  refine (sum_le_sum fun σ _ => sum_le_sum fun τ _ => c σ τ).trans (le_of_eq ?_)
  rw [sum_const, sum_const, card_univ]
  simp only [nsmul_eq_mul]; ring

/-! ### The rules -/
/-- The orbitals after a one-body operator has acted on electron `i`: `α o` is the image of orbital `o`. -/
def act1 (ψ α : ι → X → ℂ) (i e : ι) : ι → X → ℂ := if e = i then α else ψ
/-- The orbitals after two one-body operators have acted on electrons `i` and `j`. -/
def act2 (ψ α β : ι → X → ℂ) (i j e : ι) : ι → X → ℂ := if e = i then α else if e = j then β else ψ

variable {α β : ι → X → ℂ}

/-- **Norm.** The sum over all configurations of `|det|²` is the number of permutations. -/
theorem norm_rule (h : ∀ o, Summable fun y => ‖ψ o y‖ ^ 2) (on : ON ψ) :
    HasSum (fun x => conj (amp (fun _ => ψ) x) * amp (fun _ => ψ) x) ((Fintype.card ι).factorial : ℂ) := by
  convert overlap (χ := fun _ => ψ) h (fun _ => h) using 1
  have : ∀ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ) *
      ∏ e, ov (ψ (σ e)) (ψ (τ e)) = 1 := fun σ => by
    rw [Fintype.sum_eq_single σ, sgn_sq, one_mul]
    · exact prod_eq_one fun e _ => by rw [on, ite_eq_left rfl]
    · intro τ hτ
      obtain ⟨e, he⟩ : ∃ e, σ e ≠ τ e := by
        by_contra hc; push Not at hc; exact hτ (Equiv.ext fun e => (hc e).symm)
      rw [prod_eq_zero (mem_univ e) (by rw [on, ite_eq_right he]), mul_zero]
  simp_rw [this]
  rw [sum_const, card_univ, Fintype.card_perm, nsmul_one]

/-- **One-body rule.** The expectation of the sum over electrons of a one-body operator is the sum over orbitals of
its expectations. -/
theorem one_body (h : ∀ o, Summable fun y => ‖ψ o y‖ ^ 2) (on : ON ψ) (ha : ∀ o, Summable fun y => ‖α o y‖ ^ 2) :
    HasSum (fun x => ∑ i, conj (amp (fun _ => ψ) x) * amp (act1 ψ α i) x)
      ((Fintype.card ι).factorial * ∑ o, ov (ψ o) (α o)) := by
  convert hasSum_sum fun i (_ : i ∈ univ) => overlap (χ := act1 ψ α i) h (fun e o => ?_) using 1
  · have : ∀ i, ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ) *
        ∏ e, ov (ψ (σ e)) (act1 ψ α i e (τ e)) = ∑ σ : Equiv.Perm ι, ov (ψ (σ i)) (α (σ i)) := fun i =>
      sum_congr rfl fun σ _ => by
        rw [perm_one (fun e o o' => ov (ψ o) (act1 ψ α i e o')) i (fun e he o o' => by
          unfold act1; rw [ite_eq_right he]; exact on o o') σ]
        unfold act1; rw [ite_eq_left rfl]
    simp_rw [this]
    rw [sum_comm]
    have : ∀ σ : Equiv.Perm ι, ∑ i, ov (ψ (σ i)) (α (σ i)) = ∑ o, ov (ψ o) (α o) := fun σ =>
      Equiv.sum_comp σ fun o => ov (ψ o) (α o)
    simp_rw [this]
    rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
  · unfold act1; split_ifs
    exacts [ha o, h o]

/-- **Two-body rule.** Two one-body operators on different electrons, summed over ordered pairs of electrons: the
product of the traces minus the exchange term. -/
theorem two_body (h : ∀ o, Summable fun y => ‖ψ o y‖ ^ 2) (on : ON ψ) (ha : ∀ o, Summable fun y => ‖α o y‖ ^ 2)
    (hb : ∀ o, Summable fun y => ‖β o y‖ ^ 2) :
    HasSum (fun x => ∑ i, ∑ j ∈ univ.erase i, conj (amp (fun _ => ψ) x) * amp (act2 ψ α β i j) x)
      ((Fintype.card ι).factorial * ((∑ o, ov (ψ o) (α o)) * (∑ o, ov (ψ o) (β o)) -
        ∑ o, ∑ o', ov (ψ o) (α o') * ov (ψ o') (β o))) := by
  let g : ι → ι → ℂ := fun o o' => ov (ψ o) (α o) * ov (ψ o') (β o') - ov (ψ o) (α o') * ov (ψ o') (β o)
  convert hasSum_sum fun i (_ : i ∈ univ) => hasSum_sum fun j (_ : j ∈ univ.erase i) =>
    overlap (χ := act2 ψ α β i j) h (fun e o => ?_) using 1
  · have : ∀ i, ∀ j ∈ univ.erase i, ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ) *
        ∏ e, ov (ψ (σ e)) (act2 ψ α β i j e (τ e)) = ∑ σ : Equiv.Perm ι, g (σ i) (σ j) := fun i j hj =>
      sum_congr rfl fun σ _ => by
        have ij : j ≠ i := ne_of_mem_erase hj
        rw [perm_two (fun e o o' => ov (ψ o) (act2 ψ α β i j e o')) ij.symm (fun e a b o o' => by
          unfold act2; rw [ite_eq_right a, ite_eq_right b]; exact on o o') σ]
        unfold act2; rw [ite_eq_left rfl, ite_eq_right ij, ite_eq_left rfl]
    have e1 : ∀ i, ∑ j ∈ univ.erase i, ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ((σ.sign : ℤ) : ℂ) *
        ((τ.sign : ℤ) : ℂ) * ∏ e, ov (ψ (σ e)) (act2 ψ α β i j e (τ e)) = ∑ j, ∑ σ : Equiv.Perm ι, g (σ i) (σ j) :=
      fun i => by
        rw [sum_congr rfl (this i), ← add_sum_erase univ _ (mem_univ i)]
        have : ∑ σ : Equiv.Perm ι, g (σ i) (σ i) = 0 := sum_eq_zero fun σ _ => sub_self _
        rw [this, zero_add]
    simp_rw [e1]
    have e2 : ∑ i, ∑ j, ∑ σ : Equiv.Perm ι, g (σ i) (σ j) = ∑ σ : Equiv.Perm ι, ∑ i, ∑ j, g (σ i) (σ j) := by
      rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
      simp_rw [sum_comm (s := (univ : Finset (Equiv.Perm ι)))]
      exact sum_comm
    rw [e2]
    have e3 : ∀ σ : Equiv.Perm ι, ∑ i, ∑ j, g (σ i) (σ j) = ∑ o, ∑ o', g o o' := fun σ => by
      rw [← Equiv.sum_comp σ fun o => ∑ o', g o o']
      exact sum_congr rfl fun i _ => Equiv.sum_comp σ fun o' => g (σ i) o'
    simp_rw [e3]
    rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
    simp only [g, sum_sub_distrib]
    rw [sum_mul_sum]
  · unfold act2; split_ifs
    exacts [ha o, hb o, h o]

/-! ### Witnesses: electrons on two sites -/
/-- Orbital `o` sits at site `o`. -/
def site (o y : Fin 2) : ℂ := if y = o then 1 else 0
lemma site_sum (o : Fin 2) : Summable fun y => ‖site o y‖ ^ 2 := Summable.of_finite
lemma site_on : ON site := fun o o' => by
  unfold ov site; rw [tsum_fintype, Fin.sum_univ_two]
  fin_cases o <;> fin_cases o' <;> simp
theorem norm_rule_nonvacuous : ∃ (ι X : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ψ : ι → X → ℂ),
    (∀ o, Summable fun y => ‖ψ o y‖ ^ 2) ∧ ON ψ := ⟨Fin 2, Fin 2, inferInstance, inferInstance, site, site_sum, site_on⟩
theorem one_body_nonvacuous : ∃ (ι X : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ψ α : ι → X → ℂ),
    (∀ o, Summable fun y => ‖ψ o y‖ ^ 2) ∧ ON ψ ∧ ∀ o, Summable fun y => ‖α o y‖ ^ 2 :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, site, site, site_sum, site_on, site_sum⟩
theorem two_body_nonvacuous : ∃ (ι X : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ψ α β : ι → X → ℂ),
    (∀ o, Summable fun y => ‖ψ o y‖ ^ 2) ∧ ON ψ ∧ (∀ o, Summable fun y => ‖α o y‖ ^ 2) ∧
      ∀ o, Summable fun y => ‖β o y‖ ^ 2 :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, site, site, site, site_sum, site_on, site_sum, site_sum⟩
/-- `|det|²` over all positions of two electrons on two sites sums to `2! = 2`. -/
theorem norm_rule_instance : ∑' x : Fin 2 → Fin 2, conj (amp (fun _ => site) x) * amp (fun _ => site) x = 2 := by
  rw [(norm_rule site_sum site_on).tsum_eq]; simp
/-- With the identity operator the one-body rule counts electrons: `2! · 2 = 4`. -/
theorem one_body_instance : ∑' x : Fin 2 → Fin 2, ∑ i, conj (amp (fun _ => site) x) * amp (act1 site site i) x = 4 := by
  rw [(one_body site_sum site_on site_sum).tsum_eq]
  simp_rw [site_on _ _]; norm_num
/-- With two identity operators the two-body rule counts ordered pairs: `2! · 2 · (2 - 1) = 4`. -/
theorem two_body_instance : ∑' x : Fin 2 → Fin 2, ∑ i, ∑ j ∈ univ.erase i,
    conj (amp (fun _ => site) x) * amp (act2 site site site i j) x = 4 := by
  rw [(two_body site_sum site_on site_sum site_sum).tsum_eq]
  simp_rw [site_on _ _]
  simp only [Fin.sum_univ_two]; norm_num
end R14.E14A.Slater
#print axioms R14.E14A.Slater.norm_rule
#print axioms R14.E14A.Slater.one_body
#print axioms R14.E14A.Slater.two_body