import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Order
/-!
First-order perturbation theory for the least eigenvalue, finite dimension, degenerate case included
(E14B). This is the abstract statement about Hermitian matrices. It does NOT say that the lowest
determinants of the periodic box are ground states of the many-electron problem without interaction.

Definitions, all in this file: `quad A ψ` is the real part of `ψ* A ψ`; `unit ψ` is `Σ |ψ i|² = 1`;
`E H0 W t` is the infimum of `quad (H0 + t W)` over unit vectors (Theorem `least_eigenvalue`: for
Hermitian `H0, W` it is the least eigenvalue of `H0 + t W`); `Ground H0 W` is the set of unit
eigenvectors of `H0` with eigenvalue `E H0 W 0`. Matrices have size `(d+1) × (d+1)`.
-/

open Set Filter Topology Matrix
open scoped ComplexOrder

namespace R14.E14B.GroundDeriv

/-! ### A compactness core: infimum of `f + t g` over a compact set -/
section core
variable {X : Type*} [TopologicalSpace X] {S : Set X} {f g : X → ℝ}

noncomputable def val (S : Set X) (f g : X → ℝ) (t : ℝ) : ℝ := sInf ((fun x => f x + t * g x) '' S)

lemma val_min (hS : IsCompact S) (ne : S.Nonempty) (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    ∃ x ∈ S, val S f g t = f x + t * g x ∧ ∀ y ∈ S, val S f g t ≤ f y + t * g y := by
  have c : Continuous fun x => f x + t * g x := by fun_prop
  obtain ⟨x, xS, hx⟩ := hS.exists_isMinOn ne c.continuousOn
  have l : IsLeast ((fun x => f x + t * g x) '' S) (f x + t * g x) :=
    ⟨mem_image_of_mem _ xS, by rintro _ ⟨y, yS, rfl⟩; exact hx yS⟩
  have e : val S f g t = f x + t * g x := l.csInf_eq
  exact ⟨x, xS, e, fun y yS => e ▸ hx yS⟩

lemma val_concave (hS : IsCompact S) (ne : S.Nonempty) (hf : Continuous f) (hg : Continuous g) :
    ConcaveOn ℝ univ (val S f g) := by
  refine ⟨convex_univ, fun s _ t _ a b a0 b0 ab => ?_⟩
  obtain ⟨x, xS, e, _⟩ := val_min hS ne hf hg (a • s + b • t)
  obtain ⟨_, _, _, hs⟩ := val_min hS ne hf hg s
  obtain ⟨_, _, _, ht⟩ := val_min hS ne hf hg t
  have h1 := mul_le_mul_of_nonneg_left (hs x xS) a0
  have h2 := mul_le_mul_of_nonneg_left (ht x xS) b0
  rw [e]
  simp only [smul_eq_mul]
  have : f x + (a * s + b * t) * g x = a * (f x + s * g x) + b * (f x + t * g x) := by
    linear_combination (-(f x)) * ab
  linarith

/-- The right derivative at `0` is the least value of `g` on the minimisers of `f`. -/
lemma val_right (hS : IsCompact S) (ne : S.Nonempty) (hf : Continuous f) (hg : Continuous g) :
    ∃ m, IsLeast (g '' {x | x ∈ S ∧ f x = val S f g 0}) m ∧
      Tendsto (fun t => (val S f g t - val S f g 0) / t) (𝓝[>] 0) (𝓝 m) := by
  set M := {x | x ∈ S ∧ f x = val S f g 0} with hM
  have low : ∀ y ∈ S, val S f g 0 ≤ f y := fun y yS => by
    obtain ⟨_, _, _, h⟩ := val_min hS ne hf hg 0
    simpa using h y yS
  have Mc : IsCompact M := hS.inter_right (isClosed_eq hf continuous_const)
  have Mne : M.Nonempty := by
    obtain ⟨x, xS, e, _⟩ := val_min hS ne hf hg 0
    exact ⟨x, xS, by rw [e]; ring⟩
  obtain ⟨z, zM, hz⟩ := Mc.exists_isMinOn Mne hg.continuousOn
  refine ⟨g z, ⟨mem_image_of_mem _ zM, by rintro _ ⟨y, yM, rfl⟩; exact hz yM⟩, ?_⟩
  have up : ∀ t, val S f g t ≤ val S f g 0 + t * g z := fun t => by
    obtain ⟨_, _, _, h⟩ := val_min hS ne hf hg t
    have := h z zM.1
    rwa [zM.2] at this
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  have key : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S, val S f g t = f x + t * g x → g z - ε < g x := by
    intro ε ε0
    set K := {x | x ∈ S ∧ g x ≤ g z - ε} with hK
    have Kc : IsCompact K := hS.inter_right (isClosed_le hg continuous_const)
    rcases K.eq_empty_or_nonempty with h | h
    · refine Eventually.of_forall fun t x xS _ => ?_
      by_contra c
      exact (eq_empty_iff_forall_notMem.1 h x) ⟨xS, not_lt.1 c⟩
    obtain ⟨w, wK, hw⟩ := Kc.exists_isMinOn h hf.continuousOn
    have gap : 0 < f w - val S f g 0 := by
      refine sub_pos.2 (lt_of_le_of_ne (low w wK.1) fun c => ?_)
      have : g z ≤ g w := hz (show w ∈ M from ⟨wK.1, c.symm⟩)
      linarith [wK.2]
    have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t * (2 * B) < f w - val S f g 0 := by
      have : Tendsto (fun t : ℝ => t * (2 * B)) (𝓝[>] 0) (𝓝 (0 * (2 * B))) :=
        (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at this
      exact this.eventually_lt_const gap
    filter_upwards [small, self_mem_nhdsWithin] with t ts (t0 : 0 < t) x xS e
    by_contra c
    have a : f w ≤ f x := hw (show x ∈ K from ⟨xS, not_lt.1 c⟩)
    have b1 := abs_le.1 (Real.norm_eq_abs (g x) ▸ hB x xS)
    have b2 := abs_le.1 (Real.norm_eq_abs (g z) ▸ hB z zM.1)
    have := up t
    have : t * (g z - g x) ≤ t * (2 * B) :=
      mul_le_mul_of_nonneg_left (by linarith [b1.1, b2.2]) t0.le
    nlinarith
  rw [Metric.tendsto_nhds]
  intro ε ε0
  filter_upwards [key ε ε0, self_mem_nhdsWithin] with t h (t0 : 0 < t)
  obtain ⟨x, xS, e, _⟩ := val_min hS ne hf hg t
  have a := h x xS e
  have hi : (val S f g t - val S f g 0) / t ≤ g z := by
    rw [div_le_iff₀ t0]; linarith [up t]
  have lo : g x ≤ (val S f g t - val S f g 0) / t := by
    rw [le_div_iff₀ t0]; nlinarith [low x xS]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

omit [TopologicalSpace X] in
lemma val_neg (t : ℝ) : val S f (fun x => -g x) t = val S f g (-t) := by
  unfold val; congr 1; exact image_congr fun x _ => by ring

lemma val_left (hS : IsCompact S) (ne : S.Nonempty) (hf : Continuous f) (hg : Continuous g) :
    ∃ m, IsGreatest (g '' {x | x ∈ S ∧ f x = val S f g 0}) m ∧
      Tendsto (fun t => (val S f g t - val S f g 0) / t) (𝓝[<] 0) (𝓝 m) := by
  obtain ⟨m, hm, lim⟩ := val_right (g := fun x => -g x) hS ne hf hg.neg
  simp only [val_neg, neg_zero] at hm lim
  refine ⟨-m, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x, xM, e⟩ := hm.1
    exact ⟨x, xM, by linarith⟩
  · rintro _ ⟨x, xM, rfl⟩
    have := hm.2 (mem_image_of_mem (fun x => -g x) xM)
    linarith
  · have n : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
      have := tendsto_neg_nhdsLT (a := (0:ℝ))
      rwa [neg_zero] at this
    refine (lim.comp n).neg.congr fun t => ?_
    simp only [Function.comp, neg_neg, div_neg, neg_neg]
end core

/-! ### Matrices -/
variable {d : ℕ}

noncomputable def quad (A : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) (ψ : Fin (d+1) → ℂ) : ℝ :=
  (star ψ ⬝ᵥ A *ᵥ ψ).re
def unit (ψ : Fin (d+1) → ℂ) : Prop := ∑ i, Complex.normSq (ψ i) = 1
noncomputable def E (H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) (t : ℝ) : ℝ :=
  sInf (quad (H0 + (t:ℂ) • W) '' {ψ | unit ψ})
def Ground (H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) : Set (Fin (d+1) → ℂ) :=
  {ψ | unit ψ ∧ H0 *ᵥ ψ = (E H0 W 0 : ℂ) • ψ}

lemma quad_cont (A : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) : Continuous (quad A) := by
  unfold quad dotProduct mulVec dotProduct
  simp only [Pi.star_apply]
  fun_prop

lemma quad_add (H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) (t : ℝ) (ψ) :
    quad (H0 + (t:ℂ) • W) ψ = quad H0 ψ + t * quad W ψ := by
  simp [quad, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]

lemma E_val (H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) :
    E H0 W = val {ψ | unit ψ} (quad H0) (quad W) := by
  funext t; unfold E val; congr 1; exact image_congr fun x _ => quad_add H0 W t x

lemma self_dot (ψ : Fin (d+1) → ℂ) : star ψ ⬝ᵥ ψ = ((∑ i, Complex.normSq (ψ i) : ℝ) : ℂ) := by
  unfold dotProduct
  push_cast
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.star_apply, Complex.normSq_eq_conj_mul_self]; rfl

lemma sphere_compact : IsCompact {ψ : Fin (d+1) → ℂ | unit ψ} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq ?_ continuous_const) ?_
  · exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)
  refine (Metric.isBounded_closedBall (x := (0 : Fin (d+1) → ℂ)) (r := 1)).subset fun ψ h => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have : Complex.normSq (ψ i) ≤ 1 :=
    h ▸ Finset.single_le_sum (f := fun j => Complex.normSq (ψ j))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at this
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 this

lemma sphere_ne : {ψ : Fin (d+1) → ℂ | unit ψ}.Nonempty := by
  refine ⟨Pi.single 0 1, ?_⟩
  change ∑ i, Complex.normSq ((Pi.single 0 1 : Fin (d+1) → ℂ) i) = 1
  rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp

lemma herm_add {H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ} (h0 : H0.IsHermitian) (hW : W.IsHermitian)
    (t : ℝ) : (H0 + (t:ℂ) • W).IsHermitian :=
  h0.add (IsSelfAdjoint.smul (Complex.conj_ofReal t) hW)

/-- A unit vector attains the minimum `μ` of the form iff it is an eigenvector with eigenvalue `μ`. -/
lemma attain {A : Matrix (Fin (d+1)) (Fin (d+1)) ℂ} (hA : A.IsHermitian) (μ : ℝ)
    (low : ∀ ψ, unit ψ → μ ≤ quad A ψ) {ψ} (u : unit ψ) : quad A ψ = μ ↔ A *ᵥ ψ = (μ:ℂ) • ψ := by
  set B := A - (μ:ℂ) • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) with hB
  have Bh : B.IsHermitian := hA.sub (IsSelfAdjoint.smul (Complex.conj_ofReal μ) isHermitian_one)
  have Bv : ∀ x : Fin (d+1) → ℂ, B *ᵥ x = A *ᵥ x - (μ:ℂ) • x := fun x => by
    rw [hB, sub_mulVec, smul_mulVec, one_mulVec]
  have Bq : ∀ x : Fin (d+1) → ℂ, (star x ⬝ᵥ B *ᵥ x).re = quad A x - μ * ∑ i, Complex.normSq (x i) := by
    intro x
    rw [Bv, dotProduct_sub, dotProduct_smul, self_dot]
    simp only [quad, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  have P : B.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg Bh fun x => ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, (Bh.im_star_dotProduct_mulVec_self x).symm⟩
    rw [Bq]
    set N := ∑ i, Complex.normSq (x i) with hN
    have N0 : 0 ≤ N := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    rcases N0.eq_or_lt with h | h
    · have x0 : x = 0 := funext fun i => Complex.normSq_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).1 h.symm i
          (Finset.mem_univ i))
      simp [← h, x0, quad]
    set c : ℝ := (Real.sqrt N)⁻¹ with hc
    have cc : c * c = N⁻¹ := by rw [hc, ← mul_inv, Real.mul_self_sqrt N0]
    have uc : unit ((c:ℂ) • x) := by
      unfold unit
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal]
      rw [← Finset.mul_sum, ← hN, cc, inv_mul_cancel₀ h.ne']
    have qc : quad A ((c:ℂ) • x) = c * c * quad A x := by
      unfold quad
      rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul]
      have : star (c:ℂ) = c := Complex.conj_ofReal c
      rw [this, smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    have := low _ uc
    rw [qc, cc, inv_mul_eq_div, le_div_iff₀ h] at this
    linarith
  have key := P.dotProduct_mulVec_zero_iff (x := ψ)
  rw [Bv, sub_eq_zero] at key
  rw [← key, ← Bv]
  constructor
  · intro h
    refine Complex.ext ?_ (Bh.im_star_dotProduct_mulVec_self ψ)
    rw [Bq, h, u, mul_one, sub_self, Complex.zero_re]
  · intro h
    have := Bq ψ
    rw [h, u, mul_one, Complex.zero_re] at this
    linarith

lemma E_low {H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ} (t : ℝ) :
    ∀ ψ, unit ψ → E H0 W t ≤ quad (H0 + (t:ℂ) • W) ψ := fun ψ u => by
  obtain ⟨_, _, _, h⟩ := val_min sphere_compact sphere_ne (quad_cont H0) (quad_cont W) t
  rw [quad_add, E_val]; exact h ψ u

lemma Ground_eq {H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ} (h0 : H0.IsHermitian) :
    Ground H0 W = {ψ | ψ ∈ {ψ : Fin (d+1) → ℂ | unit ψ} ∧
      quad H0 ψ = val {ψ | unit ψ} (quad H0) (quad W) 0} := by
  ext ψ
  have low : ∀ φ : Fin (d+1) → ℂ, unit φ → E H0 W 0 ≤ quad H0 φ := fun φ u => by
    simpa using E_low (H0 := H0) (W := W) 0 φ u
  rw [← E_val]
  exact and_congr_right fun u => (attain h0 _ low u).symm

/-- `E H0 W t` is the least eigenvalue of `H0 + t W`. -/
theorem least_eigenvalue (d : ℕ) (H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) (h0 : H0.IsHermitian)
    (hW : W.IsHermitian) (t : ℝ) :
    IsLeast {μ : ℝ | ∃ ψ, unit ψ ∧ (H0 + (t:ℂ) • W) *ᵥ ψ = (μ:ℂ) • ψ} (E H0 W t) := by
  have low := E_low (H0 := H0) (W := W) t
  have A := herm_add h0 hW t
  constructor
  · obtain ⟨x, xS, e, _⟩ := val_min sphere_compact sphere_ne (quad_cont H0) (quad_cont W) t
    refine ⟨x, xS, (attain A _ low xS).1 ?_⟩
    rw [quad_add, E_val]; exact e.symm
  · rintro μ ⟨ψ, u, h⟩
    refine (low ψ u).trans_eq ?_
    unfold quad
    rw [h, dotProduct_smul, self_dot, u]
    simp

/-- Main theorem: concavity and both one-sided derivatives, degenerate case included. -/
theorem perturbation (d : ℕ) (H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) (h0 : H0.IsHermitian)
    (hW : W.IsHermitian) :
    ConcaveOn ℝ univ (E H0 W) ∧
    (∀ t : ℝ, ∀ ψ ∈ Ground H0 W, E H0 W t ≤ E H0 W 0 + t * quad W ψ) ∧
    ∃ lo hi : ℝ, IsLeast (quad W '' Ground H0 W) lo ∧ IsGreatest (quad W '' Ground H0 W) hi ∧
      Tendsto (fun t => (E H0 W t - E H0 W 0) / t) (𝓝[>] 0) (𝓝 lo) ∧
      Tendsto (fun t => (E H0 W t - E H0 W 0) / t) (𝓝[<] 0) (𝓝 hi) := by
  have _ := hW
  have hS := sphere_compact (d := d)
  have ne := sphere_ne (d := d)
  refine ⟨?_, fun t ψ hψ => ?_, ?_⟩
  · rw [E_val]; exact val_concave hS ne (quad_cont H0) (quad_cont W)
  · have m := hψ
    rw [Ground_eq h0] at m
    have := E_low (H0 := H0) (W := W) t ψ hψ.1
    rw [quad_add, m.2, ← E_val] at this
    exact this
  · obtain ⟨lo, l1, l2⟩ := val_right hS ne (quad_cont H0) (quad_cont W)
    obtain ⟨hi, h1, h2⟩ := val_left hS ne (quad_cont H0) (quad_cont W)
    rw [Ground_eq h0, E_val]
    exact ⟨lo, hi, l1, h1, l2, h2⟩

/-- If `⟨ψ, W ψ⟩ = w` on all unit ground vectors, then `E` has derivative `w` at `0`. -/
theorem hasDerivAt_E (d : ℕ) (H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) (w : ℝ)
    (h0 : H0.IsHermitian) (hW : W.IsHermitian) (hw : ∀ ψ ∈ Ground H0 W, quad W ψ = w) :
    HasDerivAt (E H0 W) w 0 := by
  obtain ⟨-, -, lo, hi, l1, h1, l2, h2⟩ := perturbation d H0 W h0 hW
  obtain ⟨x, xG, ex⟩ := l1.1
  obtain ⟨y, yG, ey⟩ := h1.1
  have a : lo = w := ex ▸ hw x xG
  have b : hi = w := ey ▸ hw y yG
  rw [a] at l2
  rw [b] at h2
  rw [hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT]
  have s : slope (E H0 W) 0 = fun t => (E H0 W t - E H0 W 0) / t := by
    funext t; rw [slope_def_field, sub_zero]
  rw [s]
  exact h2.sup l2

/-- Non-degenerate case: the ground state is unique up to a phase. -/
theorem hasDerivAt_E_unique (d : ℕ) (H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) (ψ0 : Fin (d+1) → ℂ)
    (h0 : H0.IsHermitian) (hW : W.IsHermitian)
    (hu : ∀ ψ ∈ Ground H0 W, ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • ψ0) :
    HasDerivAt (E H0 W) (quad W ψ0) 0 := by
  refine hasDerivAt_E d H0 W _ h0 hW fun ψ h => ?_
  obtain ⟨c, c1, rfl⟩ := hu ψ h
  have cc : star c * c = 1 := by
    have : (starRingEnd ℂ) c * c = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, c1]; norm_num
    exact this
  unfold quad
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, cc, one_smul]

/-! ### Two known cases -/
/-- `H0 = diag(0,1)`, `W = [[1,1],[1,0]]`: one ground state `e₀`, derivative `1`. -/
def A0 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
def A1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 0]
/-- `H0 = 0`, `W = diag(1,-1)`: every unit vector is a ground state. -/
def Z1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma A0h : A0.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A0, conjTranspose_apply]
lemma A1h : A1.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A1, conjTranspose_apply]
lemma Z1h : Z1.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Z1, conjTranspose_apply]

lemma qA0 (ψ : Fin 2 → ℂ) : quad (d := 1) A0 ψ = Complex.normSq (ψ 1) := by
  simp [quad, A0, mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re]
lemma qZ1 (ψ : Fin 2 → ℂ) : quad (d := 1) Z1 ψ = Complex.normSq (ψ 0) - Complex.normSq (ψ 1) := by
  simp [quad, Z1, mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re]
  ring
lemma two (ψ : Fin 2 → ℂ) : unit (d := 1) ψ ↔ Complex.normSq (ψ 0) + Complex.normSq (ψ 1) = 1 := by
  unfold unit; rw [Fin.sum_univ_two]

lemma E_A : E (d := 1) A0 A1 0 = 0 := by
  have l := least_eigenvalue 1 A0 A1 A0h A1h 0
  have m : (0:ℝ) ∈ {μ : ℝ | ∃ ψ, unit (d := 1) ψ ∧ (A0 + ((0:ℝ):ℂ) • A1) *ᵥ ψ = (μ:ℂ) • ψ} := by
    refine ⟨![1,0], by rw [two]; simp, ?_⟩
    ext i; fin_cases i <;> simp [A0, A1, mulVec, dotProduct]
  refine le_antisymm (l.2 m) ?_
  obtain ⟨ψ, u, h⟩ := l.1
  have q : quad (d := 1) A0 ψ = E (d := 1) A0 A1 0 := by
    have e : A0 *ᵥ ψ = ((E (d := 1) A0 A1 0 : ℝ) : ℂ) • ψ := by simpa using h
    unfold quad
    rw [e, dotProduct_smul, self_dot, u]; simp
  rw [← q, qA0]; exact Complex.normSq_nonneg _

lemma ground_A (ψ : Fin 2 → ℂ) (h : ψ ∈ Ground (d := 1) A0 A1) :
    ψ 1 = 0 ∧ Complex.normSq (ψ 0) = 1 := by
  have e := congrFun h.2 1
  rw [E_A] at e
  have z : ψ 1 = 0 := by simpa [A0, mulVec, dotProduct, Fin.sum_univ_two] using e
  have u := (two ψ).1 h.1
  rw [z, map_zero, add_zero] at u
  exact ⟨z, u⟩

theorem hasDerivAt_E_instance : HasDerivAt (E (d := 1) A0 A1) 1 0 := by
  refine hasDerivAt_E 1 A0 A1 1 A0h A1h fun ψ h => ?_
  obtain ⟨z, n⟩ := ground_A ψ h
  have : quad (d := 1) A1 ψ = Complex.normSq (ψ 0) := by
    simp [quad, A1, mulVec, dotProduct, Fin.sum_univ_two, z, Complex.normSq_apply, Complex.mul_re]
  rw [this, n]

theorem hasDerivAt_E_unique_instance :
    HasDerivAt (E (d := 1) A0 A1) (quad (d := 1) A1 ![1,0]) 0 := by
  refine hasDerivAt_E_unique 1 A0 A1 ![1,0] A0h A1h fun ψ h => ?_
  obtain ⟨z, n⟩ := ground_A ψ h
  refine ⟨ψ 0, ?_, ?_⟩
  · rw [Complex.normSq_eq_norm_sq] at n
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 n
  · ext i; fin_cases i <;> simp [z]

lemma E_Z : E (d := 1) 0 Z1 0 = 0 := by
  have l := least_eigenvalue 1 0 Z1 isHermitian_zero Z1h 0
  obtain ⟨ψ, u, h⟩ := l.1
  have h' : (0 : Fin 2 → ℂ) = ((E (d := 1) 0 Z1 0 : ℝ) : ℂ) • ψ := by simpa using h
  have := congrArg (fun v => star ψ ⬝ᵥ v) h'
  rw [dotProduct_zero, dotProduct_smul, self_dot, u, smul_eq_mul, Complex.ofReal_one, mul_one] at this
  exact_mod_cast this.symm

/-- Degenerate case: right derivative `-1`, left derivative `+1`. -/
theorem perturbation_instance :
    Tendsto (fun t => (E (d := 1) 0 Z1 t - E (d := 1) 0 Z1 0) / t) (𝓝[>] 0) (𝓝 (-1)) ∧
    Tendsto (fun t => (E (d := 1) 0 Z1 t - E (d := 1) 0 Z1 0) / t) (𝓝[<] 0) (𝓝 1) := by
  obtain ⟨-, -, lo, hi, l1, h1, l2, h2⟩ := perturbation 1 0 Z1 isHermitian_zero Z1h
  have mem : ∀ ψ : Fin 2 → ℂ, unit (d := 1) ψ → ψ ∈ Ground (d := 1) 0 Z1 := fun ψ u =>
    ⟨u, by rw [E_Z]; simp⟩
  have bd : ∀ ψ ∈ Ground (d := 1) 0 Z1, -1 ≤ quad (d := 1) Z1 ψ ∧ quad (d := 1) Z1 ψ ≤ 1 := by
    intro ψ h
    have u := (two ψ).1 h.1
    rw [qZ1]
    constructor <;> linarith [Complex.normSq_nonneg (ψ 0), Complex.normSq_nonneg (ψ 1)]
  have m1 : (-1:ℝ) ∈ quad (d := 1) Z1 '' Ground (d := 1) 0 Z1 :=
    ⟨![0,1], mem _ (by rw [two]; simp), by rw [qZ1]; simp⟩
  have p1 : (1:ℝ) ∈ quad (d := 1) Z1 '' Ground (d := 1) 0 Z1 :=
    ⟨![1,0], mem _ (by rw [two]; simp), by rw [qZ1]; simp⟩
  have a : lo = -1 := by
    refine le_antisymm (l1.2 m1) ?_
    obtain ⟨x, xG, e⟩ := l1.1
    exact e ▸ (bd x xG).1
  have b : hi = 1 := by
    refine le_antisymm ?_ (h1.2 p1)
    obtain ⟨x, xG, e⟩ := h1.1
    exact e ▸ (bd x xG).2
  exact ⟨a ▸ l2, b ▸ h2⟩

theorem least_eigenvalue_instance :
    IsLeast {μ : ℝ | ∃ ψ, unit (d := 1) ψ ∧ (A0 + ((0:ℝ):ℂ) • A1) *ᵥ ψ = (μ:ℂ) • ψ} 0 := by
  have := least_eigenvalue 1 A0 A1 A0h A1h 0
  rwa [E_A] at this

/-! ### The hypotheses can hold -/
theorem perturbation_nonvacuous : ∃ (d : ℕ) (H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ),
    H0.IsHermitian ∧ W.IsHermitian := ⟨1, A0, A1, A0h, A1h⟩
theorem least_eigenvalue_nonvacuous : ∃ (d : ℕ) (H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ)
    (_ : ℝ), H0.IsHermitian ∧ W.IsHermitian :=
  ⟨1, A0, A1, 0, A0h, A1h⟩
theorem hasDerivAt_E_nonvacuous : ∃ (d : ℕ) (H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) (w : ℝ),
    H0.IsHermitian ∧ W.IsHermitian ∧ (∀ ψ ∈ Ground H0 W, quad W ψ = w) := by
  refine ⟨1, A0, A1, 1, A0h, A1h, fun ψ h => ?_⟩
  obtain ⟨z, n⟩ := ground_A ψ h
  have : quad (d := 1) A1 ψ = Complex.normSq (ψ 0) := by
    simp [quad, A1, mulVec, dotProduct, Fin.sum_univ_two, z, Complex.normSq_apply, Complex.mul_re]
  rw [this, n]
theorem hasDerivAt_E_unique_nonvacuous : ∃ (d : ℕ) (H0 W : Matrix (Fin (d+1)) (Fin (d+1)) ℂ)
    (ψ0 : Fin (d+1) → ℂ), H0.IsHermitian ∧ W.IsHermitian ∧
    (∀ ψ ∈ Ground H0 W, ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • ψ0) := by
  refine ⟨1, A0, A1, ![1,0], A0h, A1h, fun ψ h => ?_⟩
  obtain ⟨z, n⟩ := ground_A ψ h
  refine ⟨ψ 0, ?_, ?_⟩
  · rw [Complex.normSq_eq_norm_sq] at n
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 n
  · ext i; fin_cases i <;> simp [z]

end R14.E14B.GroundDeriv

#print axioms R14.E14B.GroundDeriv.least_eigenvalue
#print axioms R14.E14B.GroundDeriv.perturbation
#print axioms R14.E14B.GroundDeriv.hasDerivAt_E
#print axioms R14.E14B.GroundDeriv.hasDerivAt_E_unique