import Mathlib
/-!
Exchange gradient, E13B file 1 of 5 (supporting). Determinants of `N` orthonormal orbitals over an index
group `ι` without a cutoff (for the box, `ι = ℤ³`, all plane waves). `Gr.comm`: the density matrix of a determinant of
lowest energy commutes with the one-body Hamiltonian. Then facts about the density matrix. Reader's form: file 5.
-/
open Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
namespace R13.E13B.Orb
variable {ι : Type*} [AddCommGroup ι]
/-- Square-summable with finite energy. -/
def Adm (e : ι → ℝ) (ψ : ι → ℂ) : Prop :=
  Summable (fun a => ‖ψ a‖ ^ 2) ∧ Summable fun a => e a * ‖ψ a‖ ^ 2
/-- `N` orthonormal orbitals of finite energy. -/
def Orth (e : ι → ℝ) {N : ℕ} (φ : Fin N → ι → ℂ) : Prop :=
  (∀ i, Adm e (φ i)) ∧ ∀ i j, ∑' a, conj (φ i a) * φ j a = if i = j then 1 else 0
/-- One-body energy density. -/
def ed (e : ι → ℝ) (s : ι) (ε : ℝ) (ψ : ι → ℂ) (a : ι) : ℝ :=
  e a * ‖ψ a‖ ^ 2 + ε * (2 * (conj (ψ a) * ψ (a + s)).re)
/-- One-body energy of the determinant. -/
def En (e : ι → ℝ) (s : ι) (ε : ℝ) {N : ℕ} (φ : Fin N → ι → ℂ) : ℝ := ∑ i, ∑' a, ed e s ε (φ i) a
def Gr (e : ι → ℝ) (s : ι) (ε : ℝ) {N : ℕ} (φ : Fin N → ι → ℂ) : Prop :=
  Orth e φ ∧ ∀ φ' : Fin N → ι → ℂ, Orth e φ' → En e s ε φ ≤ En e s ε φ'
/-- Density matrix. -/
def dm {N : ℕ} (φ : Fin N → ι → ℂ) (a b : ι) : ℂ := ∑ i, φ i a * conj (φ i b)

variable {e : ι → ℝ} {s : ι} {ε : ℝ} {N : ℕ} {φ : Fin N → ι → ℂ}
lemma mul_bd (z w : ℂ) : ‖conj z * w‖ ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  rw [norm_mul, RCLike.norm_conj]; nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
lemma sq_shift {ψ : ι → ℂ} (h : Summable fun a => ‖ψ a‖ ^ 2) (s : ι) :
    HasSum (fun a => ‖ψ (a + s)‖ ^ 2) (∑' a, ‖ψ a‖ ^ 2) :=
  (Equiv.hasSum_iff (Equiv.addRight s) (f := fun a => ‖ψ a‖ ^ 2)).2 h.hasSum
lemma sum_pair {ψ χ : ι → ℂ} (h : Summable fun a => ‖ψ a‖ ^ 2) (h' : Summable fun a => ‖χ a‖ ^ 2) :
    Summable fun a => conj (ψ a) * χ a :=
  Summable.of_norm_bounded ((h.add h').div_const 2) fun _ => mul_bd _ _
lemma Adm.ed (h : Adm e (φ i)) : Summable (ed e s ε (φ i)) :=
  h.2.add (((Complex.hasSum_re (sum_pair h.1 (sq_shift h.1 s).summable).hasSum).summable.mul_left 2).mul_left ε)

/-! ### Stationarity -/
/-- Rotation of the coordinates `a`, `b`. -/
def rot (a b : ι) (z : ℂ) (t : ℝ) (ψ : ι → ℂ) (c : ι) : ℂ := by
  classical exact if c = a then Real.cos t * ψ a - conj z * Real.sin t * ψ b
    else if c = b then z * Real.sin t * ψ a + Real.cos t * ψ b else ψ c

lemma rot_ne {a b c : ι} (z : ℂ) (t : ℝ) (ψ : ι → ℂ) (h : c ≠ a) (h' : c ≠ b) : rot a b z t ψ c = ψ c := by
  unfold rot; rw [ite_eq_right h, ite_eq_right h']

lemma rot_orth (h : Orth e φ) {a b : ι} (ab : a ≠ b) {z : ℂ} (hz : conj z * z = 1) (t : ℝ) :
    Orth e fun i => rot a b z t (φ i) := by
  classical
  have ch : ∀ (f g : ι → ℝ), (∀ c, c ≠ a → c ≠ b → f c = g c) → Summable g → Summable f := fun f g h hg => by
    have : Summable fun c => f c - g c := summable_of_ne_finset_zero (s := {a, b}) fun c hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rw [h c hc.1 hc.2, sub_self]
    exact (this.add hg).congr fun c => by ring
  refine ⟨fun i => ⟨ch _ _ (fun c h h' => by simp only [rot_ne _ _ _ h h']) (h.1 i).1,
    ch _ _ (fun c h h' => by simp only [rot_ne _ _ _ h h']) (h.1 i).2⟩, fun i j => ?_⟩
  rw [← h.2 i j]
  have d : HasSum (fun c => conj (rot a b z t (φ i) c) * rot a b z t (φ j) c - conj (φ i c) * φ j c) 0 := by
    have : HasSum (fun c => conj (rot a b z t (φ i) c) * rot a b z t (φ j) c - conj (φ i c) * φ j c)
        (∑ c ∈ {a, b}, (conj (rot a b z t (φ i) c) * rot a b z t (φ j) c - conj (φ i c) * φ j c)) :=
      hasSum_sum_of_ne_finset_zero fun c hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rw [rot_ne _ _ _ hc.1 hc.2, rot_ne _ _ _ hc.1 hc.2, sub_self]
    rw [Finset.sum_pair ab] at this
    convert this using 1
    have q : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq]; simp
    unfold rot
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right ab.symm, ite_eq_left rfl, ite_eq_right ab.symm, ite_eq_left rfl]
    simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    linear_combination (-(conj (φ i a) * φ j a) - conj (φ i b) * φ j b) * q
      - (Real.sin t : ℂ) ^ 2 * (conj (φ i a) * φ j a + conj (φ i b) * φ j b) * hz
  have := (d.add (sum_pair (h.1 i).1 (h.1 j).1).hasSum).tsum_eq
  simpa using this

lemma rot_deriv (a b : ι) (ab : a ≠ b) (z : ℂ) (ψ : ι → ℂ) (c : ι) [DecidableEq ι] :
    HasDerivAt (fun t : ℝ => rot a b z t ψ c)
      ((if c = a then -(conj z * ψ b) else 0) + if c = b then z * ψ a else 0) 0 := by
  have C : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have S : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  by_cases h : c = a
  · subst h
    have := (C.mul_const (ψ c)).sub ((S.const_mul (conj z)).mul_const (ψ b))
    unfold rot
    simp only [ite_true, ite_eq_right ab]
    convert this using 1; ring
  by_cases h' : c = b
  · subst h'
    have := ((S.const_mul z).mul_const (ψ a)).add (C.mul_const (ψ c))
    unfold rot
    simp only [ite_true, ite_eq_right h]
    convert this using 1; ring
  · simp only [rot_ne z _ ψ h h', ite_eq_right h, ite_eq_right h', add_zero]
    exact hasDerivAt_const _ _

lemma rot_zero (a b : ι) (z : ℂ) (ψ : ι → ℂ) : rot a b z 0 ψ = ψ := by
  funext c; unfold rot; split_ifs with h h' <;> simp [*]

/-- The density matrix of a determinant of lowest energy commutes with the Hamiltonian. -/
lemma Gr.comm (h : Gr e s ε φ) {a b : ι} (ab : a ≠ b) :
    ((e a - e b : ℝ) : ℂ) * dm φ a b = -ε * (dm φ (a + s) b + dm φ (a - s) b - dm φ a (b + s) - dm φ a (b - s)) := by
  classical
  set X : ℂ := ((e b - e a : ℝ) : ℂ) * dm φ a b
    - ε * (dm φ (a + s) b + dm φ (a - s) b - dm φ a (b + s) - dm φ a (b - s)) with hX
  suffices key : ∀ z : ℂ, conj z * z = 1 → (z * X).re = 0 by
    have r := key 1 (by simp)
    have i := key Complex.I (by simp)
    have : X = 0 := Complex.ext (by simpa using r) (by simpa using i)
    rw [hX] at this
    push_cast at this ⊢
    linear_combination -this
  intro z hz
  let F : Finset ι := {a, b, a - s, b - s}
  let A : Fin N → ℂ := fun i => -(conj z * φ i b)
  let B : Fin N → ℂ := fun i => z * φ i a
  let η : Fin N → ι → ℂ := fun i c => (if c = a then A i else 0) + if c = b then B i else 0
  have rd : ∀ i c, HasDerivAt (fun t : ℝ => rot a b z t (φ i) c) (η i c) 0 := fun i c => rot_deriv a b ab z _ c
  have en : ∀ t, En e s ε (fun i => rot a b z t (φ i))
      = En e s ε φ + ∑ i, ∑ c ∈ F, (ed e s ε (rot a b z t (φ i)) c - ed e s ε (φ i) c) := by
    intro t
    have o := rot_orth h.1 ab hz t
    unfold En
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have k : HasSum (fun c => ed e s ε (rot a b z t (φ i)) c - ed e s ε (φ i) c)
        (∑ c ∈ F, (ed e s ε (rot a b z t (φ i)) c - ed e s ε (φ i) c)) :=
      hasSum_sum_of_ne_finset_zero fun c hc => by
      simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      unfold ed
      rw [rot_ne _ _ _ hc.1 hc.2.1, rot_ne _ _ _ (fun h => hc.2.2.1 (eq_sub_of_add_eq h))
        (fun h => hc.2.2.2 (eq_sub_of_add_eq h)), sub_self]
    simpa only [add_sub_cancel] using ((h.1.1 i).ed (s := s) (ε := ε)).hasSum.add k |>.tsum_eq
  have dd : ∀ i c, HasDerivAt (fun t : ℝ => ed e s ε (rot a b z t (φ i)) c - ed e s ε (φ i) c)
      (2 * (e c * (conj (φ i c) * η i c) + ε * (conj (η i c) * φ i (c + s) + conj (φ i c) * η i (c + s))).re) 0 := by
    intro i c
    have cj : ∀ c, HasDerivAt (fun t : ℝ => conj (rot a b z t (φ i) c)) (conj (η i c)) 0 := fun c =>
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) (rd i c)
    have re : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' 0 → HasDerivAt (fun t => (f t).re) f'.re 0 := fun h =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
    have p := re ((cj c).mul (rd i c))
    have q := re ((cj c).mul (rd i (c + s)))
    have := ((p.const_mul (e c)).add ((q.const_mul 2).const_mul ε)).sub_const (ed e s ε (φ i) c)
    rw [rot_zero] at this
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · show ed e s ε (rot a b z t (φ i)) c - _ = _
      unfold ed
      simp only [Pi.mul_apply, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rfl
    · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      ring
  have D : HasDerivAt (fun t => En e s ε (fun i => rot a b z t (φ i))) (∑ i, ∑ c ∈ F,
      2 * (e c * (conj (φ i c) * η i c) + ε * (conj (η i c) * φ i (c + s) + conj (φ i c) * η i (c + s))).re) 0 := by
    simp_rw [en]
    exact (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun c _ => dd i c).const_add _
  have z0 := IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun t => by
    show En e s ε (fun i => rot a b z 0 (φ i)) ≤ En e s ε (fun i => rot a b z t (φ i))
    simp_rw [rot_zero]
    exact h.2 _ (rot_orth h.1 ab hz t)) D
  have v : ∀ i, ∑ c ∈ F, (e c * (conj (φ i c) * η i c) + ε * (conj (η i c) * φ i (c + s) + conj (φ i c) * η i (c + s)))
      = e a * (conj (φ i a) * A i) + e b * (conj (φ i b) * B i) + ε * (conj (A i) * φ i (a + s) + conj (B i) * φ i (b + s)
        + conj (φ i (a - s)) * A i + conj (φ i (b - s)) * B i) := by
    intro i
    have m1 : a ∈ F := by simp [F]
    have m2 : b ∈ F := by simp [F]
    have m3 : a - s ∈ F := by simp [F]
    have m4 : b - s ∈ F := by simp [F]
    have t1 : ∀ (g : ι → ℂ), ∑ c ∈ F, g c * η i c = g a * A i + g b * B i := fun g => by
      simp only [η, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left m1, ite_eq_left m2]
    have t2 : ∀ (g : ι → ℂ), ∑ c ∈ F, g c * η i (c + s) = g (a - s) * A i + g (b - s) * B i := fun g => by
      simp only [η, ← eq_sub_iff_add_eq, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left m3, ite_eq_left m4]
    have t3 : ∀ (g : ι → ℂ), ∑ c ∈ F, g c * conj (η i c) = g a * conj (A i) + g b * conj (B i) := fun g => by
      have := congrArg conj (t1 fun c => conj (g c))
      simpa [map_sum] using this
    have := t1 fun c => e c * conj (φ i c)
    have a2 := t3 fun c => ε * φ i (c + s)
    have a3 := t2 fun c => ε * conj (φ i c)
    calc _ = ∑ c ∈ F, (e c * conj (φ i c)) * η i c + ∑ c ∈ F, (ε * φ i (c + s)) * conj (η i c)
          + ∑ c ∈ F, (ε * conj (φ i c)) * η i (c + s) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ = _ := by rw [this, a2, a3]; ring
  simp_rw [← Finset.mul_sum, ← Complex.re_sum, v] at z0
  have cj : ∀ p q, dm φ p q = conj (dm φ q p) := fun p q => by
    unfold dm; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_conj, mul_comm]
  have w : ∑ i, (e a * (conj (φ i a) * A i) + e b * (conj (φ i b) * B i) + ε * (conj (A i) * φ i (a + s)
      + conj (B i) * φ i (b + s) + conj (φ i (a - s)) * A i + conj (φ i (b - s)) * B i))
      = -(e a * conj (z * dm φ a b)) + e b * (z * dm φ a b) + ε * (-(z * dm φ (a + s) b) + conj (z * dm φ a (b + s))
        - conj (z * dm φ (a - s) b) + z * dm φ a (b - s)) := by
    simp only [map_mul, ← cj]
    unfold dm
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [A, B, map_neg, map_mul, Complex.conj_conj]
    ring
  rw [w] at z0
  rw [hX]
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im] at z0 ⊢
  linarith
/-! ### Facts about the density matrix -/
lemma hs_congr {f g : ι → ℝ} {x : ℝ} (h : HasSum f x) (e : ∀ a, f a = g a) : HasSum g x := (funext e : f = g) ▸ h
/-- Occupation of the plane wave `a`. -/
def xs (φ : Fin N → ι → ℂ) (a : ι) : ℝ := ∑ i, ‖φ i a‖ ^ 2
lemma xs_nn (a : ι) : 0 ≤ xs φ a := by unfold xs; positivity
lemma dm_conj (a b : ι) : conj (dm φ a b) = dm φ b a := by
  unfold dm; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_conj, mul_comm]
lemma dm_symm (a b : ι) : ‖dm φ a b‖ = ‖dm φ b a‖ := by rw [← dm_conj b a, RCLike.norm_conj]
lemma dm_diag (a : ι) : dm φ a a = xs φ a := by
  unfold dm xs; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
lemma dm_le (a b : ι) : ‖dm φ a b‖ ^ 2 ≤ xs φ a * xs φ b := by
  have h : ‖dm φ a b‖ ≤ ∑ i, ‖φ i a‖ * ‖φ i b‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, RCLike.norm_conj]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
lemma dm_le' (a b : ι) : ‖dm φ a b‖ ≤ √(xs φ a) * √(xs φ b) := by
  rw [← Real.sqrt_mul (xs_nn a)]; exact Real.le_sqrt_of_sq_le (dm_le a b)
lemma xs_sum (h : Orth e φ) : HasSum (xs φ) N := by
  have : HasSum (xs φ) (∑ _i : Fin N, (1:ℝ)) := hasSum_sum fun i _ => by
    have := (Complex.hasSum_re (sum_pair (h.1 i).1 (h.1 i).1).hasSum)
    rw [h.2 i i, ite_eq_left rfl, Complex.one_re] at this
    refine hs_congr this fun a => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa using this
lemma dm_proj (h : Orth e φ) (a b : ι) : HasSum (fun c => dm φ a c * dm φ c b) (dm φ a b) := by
  have : HasSum (fun c => ∑ i, ∑ j, (φ i a * conj (φ j b)) * (conj (φ i c) * φ j c))
      (∑ i, ∑ j, (φ i a * conj (φ j b)) * if i = j then 1 else 0) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => by
      rw [← h.2 i j]; exact (sum_pair (h.1 i).1 (h.1 j).1).hasSum.mul_left _
  convert this using 1
  · funext c; unfold dm; rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · unfold dm; simp
lemma dm_row (h : Orth e φ) (a : ι) : HasSum (fun c => ‖dm φ a c‖ ^ 2) (xs φ a) := by
  have := Complex.hasSum_re (dm_proj h a a)
  rw [dm_diag, Complex.ofReal_re] at this
  refine hs_congr this fun c => ?_
  rw [← dm_conj a c, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
lemma xs_le (h : Orth e φ) (a : ι) : xs φ a ≤ 1 := by
  have := le_hasSum (dm_row h a) a fun _ _ => sq_nonneg _
  rw [dm_diag, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  nlinarith [xs_nn (φ := φ) a]
lemma en_sum (h : Orth e φ) : HasSum (fun a => e a * xs φ a + ε * (2 * (dm φ (a + s) a).re)) (En e s ε φ) := by
  have : HasSum (fun a => ∑ i, ed e s ε (φ i) a) (En e s ε φ) := hasSum_sum fun i _ => (h.1 i).ed.hasSum
  refine hs_congr this fun a => ?_
  unfold ed xs dm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Complex.re_sum]
  congr 4; funext i; rw [mul_comm]

/-! ### Comparison with the filled sphere -/
open Classical in
def oc (S : Finset ι) (a : ι) : ℝ := if a ∈ S then 1 else 0
open Classical in
def P0 (S : Finset ι) (a b : ι) : ℂ := if a = b then (oc S a : ℂ) else 0
variable {S : Finset ι}
lemma oc_in {a : ι} (h : a ∈ S) : oc S a = 1 := by unfold oc; rw [ite_eq_left h]
lemma oc_out {a : ι} (h : a ∉ S) : oc S a = 0 := by unfold oc; rw [ite_eq_right h]
lemma oc_or (a : ι) : oc S a = 0 ∨ oc S a = 1 := by unfold oc; split <;> simp
lemma oc_nn (a : ι) : 0 ≤ oc S a := by rcases oc_or (S := S) a with h | h <;> rw [h]; norm_num
lemma oc_sum (S : Finset ι) (f : ι → ℝ) : HasSum (fun a => f a * oc S a) (∑ a ∈ S, f a) := by
  have : HasSum (fun a => f a * oc S a) (∑ a ∈ S, f a * oc S a) :=
    hasSum_sum_of_ne_finset_zero fun a h => by rw [oc_out h, mul_zero]
  rwa [Finset.sum_congr rfl fun a h => by rw [oc_in h, mul_one]] at this
lemma oc_card (S : Finset ι) : HasSum (oc S) S.card := by simpa using oc_sum S fun _ => 1
lemma P0_ne {a b : ι} (h : a ≠ b) : P0 S a b = 0 := by unfold P0; rw [ite_eq_right h]
lemma P0_diag (a : ι) : P0 S a a = oc S a := by unfold P0; rw [ite_eq_left rfl]
/-- The filled sphere is a determinant. -/
lemma sphere (e : ι → ℝ) (S : Finset ι) : ∃ φ : Fin S.card → ι → ℂ, Orth e φ ∧ dm φ = P0 S := by
  classical
  let u := S.equivFin
  let φ : Fin S.card → ι → ℂ := fun i a => if a = u.symm i then 1 else 0
  have fs : ∀ i, ∀ f : ι → ℝ, Summable fun a => f a * ‖φ i a‖ ^ 2 := fun i f =>
    summable_of_ne_finset_zero (s := {(u.symm i : ι)}) fun a h => by
      have : a ≠ u.symm i := by simpa using h
      simp [φ, this]
  refine ⟨φ, ⟨fun i => ⟨by simpa using fs i fun _ => 1, fs i e⟩, fun i j => ?_⟩, ?_⟩
  · rw [tsum_eq_single (u.symm i : ι) fun a h => by simp [φ, h]]
    simp only [φ, ite_true, map_one, one_mul]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right fun h' => h (u.symm.injective (Subtype.ext h'))]
  · funext a b
    unfold dm P0 oc
    by_cases hb : a = b
    · subst hb
      by_cases ha : a ∈ S
      · rw [Finset.sum_eq_single (u ⟨a, ha⟩)]
        · simp [φ, ha]
        · intro i _ hi
          have : a ≠ u.symm i := fun h => hi (by rw [← u.apply_symm_apply i]; congr 1; exact Subtype.ext h.symm)
          simp [φ, this]
        · simp
      · simp only [ite_true, ite_eq_right ha]
        refine (Finset.sum_eq_zero fun i _ => ?_).trans (by simp)
        have : a ≠ u.symm i := fun h => ha (h ▸ (u.symm i).2)
        simp [φ, this]
    · rw [ite_eq_right hb]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : a = u.symm i
      · have : b ≠ u.symm i := fun h' => hb (h.trans h'.symm)
        simp [φ, this]
      · simp [φ, h]
/-- Difference of occupations. -/
def tt (φ : Fin N → ι → ℂ) (S : Finset ι) (a : ι) : ℝ := |xs φ a - oc S a|
def TT (φ : Fin N → ι → ℂ) (S : Finset ι) : ℝ := ∑' a, tt φ S a
/-- Difference of density matrices. -/
def dl (φ : Fin N → ι → ℂ) (S : Finset ι) (a b : ι) : ℂ := dm φ a b - P0 S a b
lemma tt_nn (a : ι) : 0 ≤ tt φ S a := abs_nonneg _
lemma tt_out {a : ι} (h : a ∉ S) : tt φ S a = xs φ a := by
  unfold tt; rw [oc_out h, sub_zero, abs_of_nonneg (xs_nn a)]
lemma tt_sm (h : Orth e φ) : Summable (tt φ S) :=
  Summable.of_nonneg_of_le (fun _ => tt_nn _) (fun a => by
    unfold tt; refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (xs_nn a), abs_of_nonneg (oc_nn a)]) ((xs_sum h).summable.add (oc_card S).summable)
lemma TT_nn : 0 ≤ TT φ S := tsum_nonneg fun _ => tt_nn _
lemma tt_le (h : Orth e φ) (a : ι) : tt φ S a ≤ TT φ S := (tt_sm h).le_tsum a fun _ _ => tt_nn _
lemma dl_row (h : Orth e φ) (a : ι) : HasSum (fun c => ‖dl φ S a c‖ ^ 2) (tt φ S a) := by
  classical
  have := (dm_row h a).add (hasSum_ite_eq a ((xs φ a - oc S a) ^ 2 - xs φ a ^ 2))
  convert this using 1
  · funext c
    by_cases k : c = a
    · subst k
      rw [ite_eq_left rfl]; unfold dl
      rw [P0_diag, dm_diag, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]; ring
    · rw [ite_eq_right k]; unfold dl; rw [P0_ne (Ne.symm k), sub_zero, add_zero]
  · have a0 := xs_nn (φ := φ) a
    have a1 := xs_le h a
    unfold tt
    rcases oc_or (S := S) a with k | k <;> rw [k]
    · rw [sub_zero, abs_of_nonneg a0]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
lemma dl_le (h : Orth e φ) (a b : ι) : ‖dl φ S a b‖ ≤ √(TT φ S) :=
  Real.le_sqrt_of_sq_le ((le_hasSum (dl_row h a) b fun _ _ => sq_nonneg _).trans (tt_le h a))

end R13.E13B.Orb
#print axioms R13.E13B.Orb.Gr.comm