import LongTable.P_mybla4yy_n0oudn
/-!
Exchange gradient, E14A file 3 of 4 (supporting). The expectation of the pair interaction in a determinant, momentum
transfer by momentum transfer (`fiber`, by the two-body rule of file 1), and its sum (`core`): direct term plus `Ex`.
Headline theorems and all definitions they use: file 4 (Reader).
-/
open Filter Topology Real
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
namespace R14.E14A.Waves
open R14.E14A.Slater
variable {L m : ℝ} {N : ℕ} {φ : Fin N → Z → ℂ}

/-! ### Interchange of the sums -/
/-- A term of the expectation: configuration `x`, momentum transfer `q`, electrons `i` and `j`. -/
def F (L m : ℝ) (φ : Fin N → Z → ℂ) (i j : El N) (p : Z × (El N → S)) : ℂ :=
  (v m (pt L p.1) : ℂ) * (conj (Psi φ p.2) * Psi φ (move p.2 i j p.1))

lemma F_sum (h : Orbitals L φ) (L0 : 0 < L) (m0 : 0 < m) {i j : El N} (ij : i ≠ j) : Summable (F L m φ i j) := by
  set c := 1 / √((N * 2).factorial : ℝ) with hc
  have b := fun q => amp_bound (ψ := so φ) (χ := act2 (so φ) (sh φ (-q)) (sh φ q) i j) (so_one h) (fun e o => by
    unfold act2; split_ifs
    exacts [sh_one h _ o, sh_one h _ o, so_one h o]) j
  have e : ∀ q x, ‖F L m φ i j (q, x)‖ = v m (pt L q) * (c * c) *
      ‖conj (amp (fun _ => so φ) x) * amp (act2 (so φ) (sh φ (-q)) (sh φ q) i j) x‖ := fun q x => by
    unfold F
    rw [psi_eq, psi_move x ij, ← hc]
    have c0 : 0 ≤ c := by positivity
    simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg c0, Real.norm_of_nonneg (v_nn q)]
    ring
  refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).2 ⟨fun q => ?_, ?_⟩)
  · simp_rw [e]; exact (b q).1.mul_left _
  · simp_rw [e, tsum_mul_left]
    have s : Summable fun q => ∑ o : El N, ∑ o' : El N, v m (pt L q) *
        R φ q (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o').1 :=
      summable_sum fun o _ => summable_sum fun o' _ => vR h L0 m0 _ _
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (mul_nonneg (v_nn q) (mul_self_nonneg c))
      (tsum_nonneg fun _ => norm_nonneg _)) (fun q => ?_)
      (s.mul_left (c * c * (Fintype.card (Equiv.Perm (El N)) : ℝ) ^ 2))
    have r : ∑ o, ∑ o', ∑' y, ‖so φ o y‖ * ‖act2 (so φ) (sh φ (-q)) (sh φ q) i j j o' y‖ ≤
        ∑ o : El N, ∑ o' : El N, R φ q (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o').1 :=
      Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun o' _ => by
        unfold act2; rw [ite_eq_right ij.symm, ite_eq_left rfl]; exact R_sh h q o o'
    have k : 0 ≤ v m (pt L q) * (c * c) := mul_nonneg (v_nn q) (mul_self_nonneg c)
    refine (mul_le_mul_of_nonneg_left ((b q).2.trans (mul_le_mul_of_nonneg_left r (sq_nonneg _))) k).trans (le_of_eq ?_)
    simp_rw [← Finset.mul_sum]; ring

lemma move_neg (x : El N → S) {i j : El N} (ij : i ≠ j) (q : Z) : move x i j (-q) = move x j i q := by
  funext e
  unfold move
  by_cases a : e = i
  · subst a; rw [ite_eq_left rfl, ite_eq_right ij, ite_eq_left rfl, sub_neg_eq_add]
  · by_cases b : e = j
    · subst b; rw [ite_eq_right a, ite_eq_left rfl, ite_eq_left rfl, sub_eq_add_neg]
    · rw [ite_eq_right a, ite_eq_right b, ite_eq_right b, ite_eq_right a]

lemma pairs {n : ℕ} (g : Fin n → Fin n → ℂ) (s : ∀ i j, i ≠ j → g i j = g j i) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, g i j = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
  have e : ∀ i, ∑ j ∈ Finset.univ.erase i, g i j =
      ∑ j ∈ Finset.univ.filter (i < ·), g i j + ∑ j ∈ Finset.univ.filter (· < i), g i j := fun i => by
    rw [← Finset.sum_union (Finset.disjoint_filter.2 fun j _ a b => lt_asymm a b)]
    refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]
    exact ⟨fun a => (lt_or_gt_of_ne a).symm, fun a => a.elim (fun b => b.ne') fun b => b.ne⟩
  have w : ∑ i, ∑ j ∈ Finset.univ.filter (· < i), g i j = ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with a
    exacts [s j i a.ne', rfl]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, w, two_mul]

/-- The trace of the orbitals moved down by `q`: `∑_a γ(a + q, a)`. -/
def D (φ : Fin N → Z → ℂ) (q : Z) : ℂ := ∑ i, A φ q i i
/-- The pair expectation at momentum transfer `q`. -/
def Q (φ : Fin N → Z → ℂ) (q : Z) : ℝ := 4 * ‖D φ q‖ ^ 2 - 2 * ∑ i, ∑ j, ‖A φ q i j‖ ^ 2

lemma D_eq (h : Orbitals L φ) (q : Z) : ∑' a, dm φ (a + q) a = D φ q := by
  unfold dm D A
  rw [Summable.tsum_finsetSum fun i _ => (A_sum h q i i).congr fun a => mul_comm _ _]
  exact Finset.sum_congr rfl fun i _ => tsum_congr fun a => mul_comm _ _

/-- Each momentum transfer, by the two-body rule. -/
lemma fiber (h : Orbitals L φ) (q : Z) : HasSum (fun x : El N → S => ∑ i, ∑ j ∈ Finset.univ.erase i, F L m φ i j (q, x))
    ((v m (pt L q) : ℂ) * Q φ q) := by
  set c : ℂ := ((1 / √((N * 2).factorial : ℝ) : ℝ) : ℂ) with hc
  have t := (two_body (ψ := so φ) (α := sh φ (-q)) (β := sh φ q) (fun o => (so_one h o).summable) (so_on h)
    (fun o => (sh_one h _ o).summable) (fun o => (sh_one h _ o).summable)).mul_left ((v m (pt L q) : ℂ) * (c * c))
  convert t using 1
  · funext x
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    unfold F
    dsimp only
    rw [psi_eq, psi_move x (Finset.ne_of_mem_erase hj).symm, ← hc, map_mul, hc, Complex.conj_ofReal]; ring
  · have d : ∀ q, ∑ o : El N, ov (so φ o) (sh φ q o) = 2 * D φ q := fun q => by
      simp_rw [ov_sh h, ite_eq_left]
      rw [sum_el fun o => A φ q o.1 o.1, D, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (two_mul _).symm
    have dn : D φ (-q) = conj (D φ q) := by
      unfold D; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => A_neg q i i
    have x : ∑ o : El N, ∑ o' : El N, ov (so φ o) (sh φ (-q) o') * ov (so φ o') (sh φ q o) =
        ((2 * ∑ i, ∑ j, ‖A φ q i j‖ ^ 2 : ℝ) : ℂ) := by
      have y : ∀ o o' : El N, ov (so φ o) (sh φ (-q) o') * ov (so φ o') (sh φ q o) =
          (fun a b : Fin N × Fin 2 => if a.2 = b.2 then ((‖A φ q b.1 a.1‖ ^ 2 : ℝ) : ℂ) else 0)
            (finProdFinEquiv.symm o) (finProdFinEquiv.symm o') := fun o o' => by
        rw [ov_sh h, ov_sh h]
        dsimp only
        by_cases e : (finProdFinEquiv.symm o).2 = (finProdFinEquiv.symm o').2
        · rw [ite_eq_left e, ite_eq_left e.symm, ite_eq_left e, A_neg, Complex.conj_mul']; push_cast; rfl
        · rw [ite_eq_right e, zero_mul, ite_eq_right e]
      simp_rw [y]
      rw [sum_el fun a => ∑ o' : El N, if a.2 = (finProdFinEquiv.symm o').2 then
        ((‖A φ q (finProdFinEquiv.symm o').1 a.1‖ ^ 2 : ℝ) : ℂ) else 0]
      have z : ∀ (i : Fin N) (s : Fin 2), ∑ o' : El N, (if s = (finProdFinEquiv.symm o').2 then
          ((‖A φ q (finProdFinEquiv.symm o').1 i‖ ^ 2 : ℝ) : ℂ) else 0) = ∑ j, ((‖A φ q j i‖ ^ 2 : ℝ) : ℂ) := fun i s => by
        rw [sum_el fun b => if s = b.2 then ((‖A φ q b.1 i‖ ^ 2 : ℝ) : ℂ) else 0]
        refine Finset.sum_congr rfl fun j _ => ?_
        fin_cases s <;> simp
      simp_rw [z]
      rw [Finset.sum_congr rfl fun i _ => (two_mul (∑ j, ((‖A φ q j i‖ ^ 2 : ℝ) : ℂ))).symm, ← Finset.mul_sum,
        Finset.sum_comm]
      push_cast; rfl
    rw [d, d, x, dn]
    have n : conj (D φ q) * D φ q = ((‖D φ q‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; push_cast; rfl
    have k := cc (N := N)
    rw [← hc] at k
    have r : ((Q φ q : ℝ) : ℂ) = 4 * (conj (D φ q) * D φ q) - ((2 * ∑ i, ∑ j, ‖A φ q i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [n]; unfold Q; push_cast; ring
    rw [r]
    calc _ = (v m (pt L q) : ℂ) * (c * c * ((Fintype.card (El N)).factorial : ℂ)) *
          (4 * (conj (D φ q) * D φ q) - ((2 * ∑ i, ∑ j, ‖A φ q i j‖ ^ 2 : ℝ) : ℂ)) := by rw [k, mul_one]
      _ = _ := by ring

/-- The expectation as a sum over momentum transfers. -/
lemma mean_eq (h : Orbitals L φ) (L0 : 0 < L) (m0 : 0 < m) :
    Summable (fun q => v m (pt L q) * Q φ q) ∧
    HasSum (fun x => conj (Psi φ x) * W L m (Psi φ) x)
      (((1 / L ^ 3 * (1 / 2 * ∑' q, v m (pt L q) * Q φ q) : ℝ)) : ℂ) := by
  have s : Summable fun p : Z × (El N → S) => ∑ i, ∑ j ∈ Finset.univ.erase i, F L m φ i j p :=
    summable_sum fun i _ => summable_sum fun j hj => F_sum h L0 m0 (Finset.ne_of_mem_erase hj).symm
  have a := s.hasSum.prod_fiberwise fun q => fiber (m := m) h q
  have a' : Summable fun q => v m (pt L q) * Q φ q := by
    have := (Complex.hasSum_re a).summable
    refine this.congr fun q => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have t : ∑' p : Z × (El N → S), ∑ i, ∑ j ∈ Finset.univ.erase i, F L m φ i j p =
      ((∑' q, v m (pt L q) * Q φ q : ℝ) : ℂ) := by
    rw [← a.tsum_eq, Complex.ofReal_tsum]; exact tsum_congr fun q => by push_cast; rfl
  have b := ((Equiv.prodComm (El N → S) Z).hasSum_iff.2 s.hasSum).prod_fiberwise (g := fun x =>
    ∑ i, ∑ j ∈ Finset.univ.erase i, ∑' q, F L m φ i j (q, x)) fun x => hasSum_sum fun i _ => hasSum_sum fun j hj =>
      ((F_sum h L0 m0 (Finset.ne_of_mem_erase hj).symm).prod_symm.prod_factor x).hasSum
  rw [t] at b
  refine ⟨a', ?_⟩
  convert b.mul_left (1 / (L : ℂ) ^ 3 * (1 / 2)) using 1
  · funext x
    rw [pairs]
    · unfold W F
      dsimp only
      simp_rw [Finset.mul_sum, ← tsum_mul_left]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => tsum_congr fun q => ?_
      ring
    · intro i j ij
      rw [← (Equiv.neg Z).tsum_eq]
      refine tsum_congr fun q => ?_
      unfold F
      simp only [Equiv.neg_apply]
      rw [move_neg x ij, v_neg]
  · push_cast; ring

/-! ### The exchange term -/
lemma pt_add (c q : Z) : pt L (c + q) - pt L c = pt L q := by
  unfold pt; ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Int.cast_add] <;> ring

lemma prod_sum {f g : Z → ℂ} (hf : Summable fun a => ‖f a‖) (hg : Summable fun a => ‖g a‖) :
    HasSum (fun p : Z × Z => f p.1 * g p.2) ((∑' a, f a) * ∑' a, g a) :=
  hf.of_norm.hasSum.mul hg.of_norm.hasSum (summable_mul_of_summable_norm hf hg)

lemma ex_sum (h : Orbitals L φ) (L0 : 0 < L) (m0 : 0 < m) :
    HasSum (ExTerm L m (dm φ)) ((∑' q, v m (pt L q) * ∑ i, ∑ j, ‖A φ q i j‖ ^ 2 : ℝ) : ℂ) := by
  let e : Z × (Z × Z) ≃ Z × Z × Z := ⟨fun p => (p.2.1 + p.1, p.2.2, p.2.1), fun r => (r.1 - r.2.2, r.2.2, r.2.1),
    fun p => by simp, fun p => by simp⟩
  let G : Fin N → Fin N → Z × (Z × Z) → ℂ := fun i j p =>
    (v m (pt L p.1) : ℂ) * ((conj (φ j p.2.1) * φ i (p.2.1 + p.1)) * (conj (φ i p.2.2) * φ j (p.2.2 + -p.1)))
  have ge : ∀ p, ExTerm L m (dm φ) (e p) = ∑ i, ∑ j, G i j p := fun ⟨q, c, b⟩ => by
    simp only [ExTerm, e, Equiv.coe_fn_mk, G, dm]
    rw [pt_add, show b - (c + q) + c = b + -q by abel, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_conj]; ring
  have ns : ∀ q i j, Summable fun a => ‖conj (φ i a) * φ j (a + q)‖ := fun q i j =>
    (R_sum h q i j).congr fun a => by rw [norm_mul, RCLike.norm_conj]
  have ne : ∀ q i j, ∑' a, ‖conj (φ i a) * φ j (a + q)‖ = R φ q i j := fun q i j =>
    tsum_congr fun a => by rw [norm_mul, RCLike.norm_conj]
  have nm : ∀ i j q (p : Z × Z), ‖G i j (q, p)‖ = v m (pt L q) *
      (‖conj (φ j p.1) * φ i (p.1 + q)‖ * ‖conj (φ i p.2) * φ j (p.2 + -q)‖) := fun i j q p => by
    simp only [G]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (v_nn q)]
  have gs : ∀ i j, Summable (G i j) := fun i j => by
    refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).2 ⟨fun q => ?_, ?_⟩)
    · simp_rw [nm]
      exact ((ns q j i).mul_of_nonneg (ns (-q) i j) (fun _ => norm_nonneg _) fun _ => norm_nonneg _).mul_left _
    · refine Summable.of_nonneg_of_le (fun q => tsum_nonneg fun _ => norm_nonneg _) (fun q => ?_) (vR h L0 m0 j i)
      simp_rw [nm]
      rw [tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (v_nn q)
      have := (ns q j i).tsum_mul_tsum (ns (-q) i j)
        ((ns q j i).mul_of_nonneg (ns (-q) i j) (fun _ => norm_nonneg _) fun _ => norm_nonneg _)
      rw [← this, ne, ne]
      exact mul_le_of_le_one_right (tsum_nonneg fun _ => by positivity) (R_le h _ _ _)
  have s : Summable fun p => ∑ i, ∑ j, G i j p := summable_sum fun i _ => summable_sum fun j _ => gs i j
  have f : HasSum (fun q => ((v m (pt L q) * ∑ i, ∑ j, ‖A φ q i j‖ ^ 2 : ℝ) : ℂ)) (∑' p, ∑ i, ∑ j, G i j p) := by
    refine s.hasSum.prod_fiberwise fun q => ?_
    have o : ∀ i j, HasSum (fun p : Z × Z => G i j (q, p)) ((v m (pt L q) : ℂ) * ((‖A φ q j i‖ ^ 2 : ℝ) : ℂ)) :=
      fun i j => by
        have := (prod_sum (f := fun a => conj (φ j a) * φ i (a + q)) (g := fun a => conj (φ i a) * φ j (a + -q))
          (ns q j i) (ns (-q) i j)).mul_left (v m (pt L q) : ℂ)
        have z : (∑' a, conj (φ j a) * φ i (a + q)) * (∑' a, conj (φ i a) * φ j (a + -q)) =
            ((‖A φ q j i‖ ^ 2 : ℝ) : ℂ) := by
          change A φ q j i * A φ (-q) i j = _
          rw [A_neg, Complex.mul_conj']; push_cast; rfl
        rw [z] at this
        exact this
    have t := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun j (_ : j ∈ Finset.univ) => o i j
    have z : ((v m (pt L q) * ∑ i, ∑ j, ‖A φ q i j‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, (v m (pt L q) : ℂ) * ((‖A φ q j i‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]; push_cast; rfl
    rw [z]; exact t
  have k : HasSum (fun p => ExTerm L m (dm φ) (e p)) (∑' p, ∑ i, ∑ j, G i j p) := by
    simp_rw [ge]; exact s.hasSum
  rw [Complex.ofReal_tsum, f.tsum_eq]
  exact e.hasSum_iff.1 k

/-- The core statement, with convergence of every sum in it. -/
theorem core (h : Orbitals L φ) (L0 : 0 < L) (m0 : 0 < m) :
    HasSum (fun x => conj (Psi φ x) * W L m (Psi φ) x) ((L ^ 3 * (Direct L m (dm φ) + Ex L m (dm φ)) : ℝ) : ℂ) ∧
    Summable (ExTerm L m (dm φ)) ∧ Summable fun q => v m (pt L q) * ‖dens L (dm φ) q‖ ^ 2 := by
  obtain ⟨s, t⟩ := mean_eq h L0 m0
  have x := ex_sum h L0 m0
  have sx : Summable fun q => v m (pt L q) * ∑ i, ∑ j, ‖A φ q i j‖ ^ 2 := by
    simp_rw [Finset.mul_sum]; exact summable_sum fun i _ => summable_sum fun j _ => vA h L0 m0 i j
  have dd : ∀ q, v m (pt L q) * ‖dens L (dm φ) q‖ ^ 2 =
      1 / L ^ 6 * (v m (pt L q) * Q φ q + 2 * (v m (pt L q) * ∑ i, ∑ j, ‖A φ q i j‖ ^ 2)) := fun q => by
    have : ‖(2:ℂ) / (L:ℂ) ^ 3‖ = 2 / L ^ 3 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg L0.le, Complex.norm_ofNat]
    unfold dens Q
    rw [D_eq h, norm_mul, this]; field_simp; ring
  have sd := (s.add (sx.mul_left 2)).mul_left (1 / L ^ 6)
  refine ⟨?_, x.summable, sd.congr fun q => (dd q).symm⟩
  convert t using 2
  unfold Direct Ex
  rw [x.tsum_eq, Complex.ofReal_re, tsum_congr dd, tsum_mul_left, s.tsum_add (sx.mul_left 2), tsum_mul_left]
  field_simp; ring
end R14.E14A.Waves
#print axioms R14.E14A.Waves.core