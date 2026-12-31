import LongTable.P_mybo9r6v_cigaqy
import LongTable.P_mybk8g5q_71j1gs
/-!
Exchange gradient, X15C file 3 of 4 (supporting). Without interaction the ground states of the `2N` electrons in the plane waves `B` are the
phases times the determinant of lowest orbitals (`ground`), and the ground energy with `λ` times the pair interaction has
derivative `<Psi, W Psi>` at `λ = 0` (`deriv_of`). Orbitals of lowest one-body energy in `B` have a density
matrix that is a `Ground` of R12.E12C.Reader (myb5v7uu-m61s2n), so the response computed there applies (`expands_lowest`).
Headlines and reader's form: file 4.
-/
open Finset Real Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
namespace R15.X15C.Free
open R14.E14A.Reader R15.X15C.Fock
local notation "NF" => R14.E14A.Reader.Ne

/-- Least energy with interaction strength `lam`. -/
def Emin (B : Finset Z) (L : ℝ) (M : ℕ) (m ε : ℝ) (N : ℕ) (lam : ℝ) : ℝ :=
  sInf {e | ∃ Ψ : (El N → S) → ℂ, State B Ψ ∧ e = (∑' x, conj (Ψ x) * (T L M ε Ψ x + lam * W L m Ψ x)).re}

variable {B : Finset Z} {L m ε : ℝ} {M N : ℕ} {φ : Fin N → Z → ℂ} {Ψ : (El N → S) → ℂ}

/-- Two functions of norm 1 that are multiples of the same function differ by a phase. -/
lemma phase {Y : Type*} {D : Y → ℂ} {Ψ Φ : Y → ℂ} {c d : ℂ} (hΨ : ∀ x, Ψ x = c * D x) (hΦ : ∀ x, Φ x = d * D x)
    (s : Finset Y) (nΨ : ∑ x ∈ s, ‖Ψ x‖ ^ 2 = 1) (nΦ : ∑ x ∈ s, ‖Φ x‖ ^ 2 = 1) : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, Ψ x = z * Φ x := by
  simp_rw [hΨ, norm_mul, mul_pow] at nΨ
  simp_rw [hΦ, norm_mul, mul_pow] at nΦ
  rw [← mul_sum] at nΨ nΦ
  set S := ∑ x ∈ s, ‖D x‖ ^ 2
  have d0 : d ≠ 0 := by rintro rfl; simp at nΦ
  have S0 : S ≠ 0 := by rintro h; rw [h] at nΦ; simp at nΦ
  have cd : ‖c‖ ^ 2 = ‖d‖ ^ 2 := mul_right_cancel₀ S0 (nΨ.trans nΦ.symm)
  have cd : ‖c‖ = ‖d‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 cd
  refine ⟨c / d, by rw [norm_div, cd, div_self (norm_ne_zero_iff.2 d0)], fun x => ?_⟩
  rw [hΨ, hΦ]; field_simp

/-- For small `ε`: a determinant of orbitals in `B` below which no state lies and which is alone, up to a phase. -/
lemma core (hB : Big B L M) : ∃ ε0 > 0, ∀ ε, |ε| < ε0 → ∃ φ : Fin (NF L) → Z → ℂ, In B L φ ∧
    ∀ Ψ, State B Ψ → free L M ε (Psi φ) ≤ free L M ε Ψ ∧
      (free L M ε Ψ ≤ free L M ε (Psi φ) → ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Ψ x = c * Psi φ x) := by
  obtain ⟨μ, g, g0, h1, h2⟩ := R12.E12C.Box.gap B L
  have h1 : ∀ a : B, nsq (pt L a) < 1 → nsq (pt L a) / 2 ≤ μ - g := h1
  have h2 : ∀ a : B, ¬ nsq (pt L a) < 1 → μ + g ≤ nsq (pt L a) / 2 := h2
  refine ⟨g / 4, by positivity, fun ε hε => ?_⟩
  obtain ⟨w, l, H⟩ := eig_exists (A B L M ε) A_herm
  obtain ⟨f, t, d, fi, d0, f1, f2⟩ := fill H (O := univ.filter fun a : B => nsq (pt L a) < 1) (μ := μ) (d := g / 2)
    (by positivity) (occ_card hB) (fun ψ hψ => by
      have b := (abs_le.1 (form (L := L) (M := M) (ε := ε) ψ)).2
      have n : 0 ≤ ∑ a, ‖ψ a‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have k : ∑ a : B, nsq (pt L a) / 2 * ‖ψ a‖ ^ 2 ≤ (μ - g) * ∑ a, ‖ψ a‖ ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun a _ => ?_
        by_cases q : nsq (pt L a) < 1
        · exact mul_le_mul_of_nonneg_right (h1 a q) (sq_nonneg _)
        · rw [hψ a (by simpa using q)]; simp
      nlinarith) (fun ψ hψ => by
      have b := (abs_le.1 (form (L := L) (M := M) (ε := ε) ψ)).1
      have n : 0 ≤ ∑ a, ‖ψ a‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have k : (μ + g) * ∑ a, ‖ψ a‖ ^ 2 ≤ ∑ a : B, nsq (pt L a) / 2 * ‖ψ a‖ ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun a _ => ?_
        by_cases q : nsq (pt L a) < 1
        · rw [hψ a (by simpa using q)]; simp
        · exact mul_le_mul_of_nonneg_right (h2 a q) (sq_nonneg _)
      nlinarith)
  let φ : Fin (NF L) → Z → ℂ := fun i a => if h : a ∈ B then w (f i) ⟨a, h⟩ else 0
  have φB : ∀ i (a : B), φ i a = w (f i) a := fun i a => by simp [φ]
  have φ0 : ∀ i, ∀ a ∉ B, φ i a = 0 := fun i a ha => dite_eq_right ha
  have I : In B L φ := ⟨orbitals_of_finite L B φ0 fun i j => by
    rw [← sum_coe_sort B fun a => conj (φ i a) * φ j a]
    simp_rw [φB]
    rw [H.on]; simp only [fi.eq_iff], φ0⟩
  let j0 : El (NF L) → B × Fin 2 := fun o => (f (finProdFinEquiv.symm o).1, (finProdFinEquiv.symm o).2)
  have i0 : Function.Injective j0 := fun o o' h => finProdFinEquiv.symm.injective
    (Prod.ext (fi (congrArg (fun q : B × Fin 2 => q.1) h)) (congrArg (fun q : B × Fin 2 => q.2) h))
  set c : ℂ := ((1 / √((NF L * 2).factorial : ℝ) : ℝ) : ℂ) with hc
  have D : ∀ y : El (NF L) → B × Fin 2, Psi φ (em y) = c * Matrix.det (Matrix.of fun o i => us w (j0 o) (y i)) := fun y => by
    unfold Psi
    congr 2
    ext o e
    simp only [Matrix.of_apply, so, us, em, φB, j0]
  have Hs := spin H
  have st := psi_state I
  have E0 : free L M ε (Psi φ) = ∑ o, l (j0 o).1 := by
    rw [free_op st.1]
    have : ∀ x : El (NF L) → B × Fin 2, conj (Psi φ (em x)) * op (hs (A B L M ε)) (fun y => Psi φ (em y)) x =
        ((∑ o, l (j0 o).1 : ℝ) : ℂ) * ((‖Psi φ (em x)‖ ^ 2 : ℝ) : ℂ) := fun x => by
      have o1 : op (hs (A B L M ε)) (fun y => Psi φ (em y)) x =
          c * op (hs (A B L M ε)) (fun y => Matrix.det (Matrix.of fun o i => us w (j0 o) (y i))) x := by
        simp_rw [D]
        unfold op
        simp_rw [mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring
      have s : ((‖Psi φ (em x)‖ ^ 2 : ℝ) : ℂ) = conj (Psi φ (em x)) * Psi φ (em x) := by
        rw [Complex.conj_mul']; push_cast; rfl
      rw [o1, op_det Hs, s, D x]; ring
    simp_rw [this]
    rw [← mul_sum, ← Complex.ofReal_sum, st.sum, ← Complex.ofReal_mul, Complex.ofReal_re, mul_one]
  refine ⟨φ, I, fun Ψ hΨ => ?_⟩
  have k := minimum Hs j0 i0 d0 (t := t) (fun o => f1 _) (fun j hj => f2 _ fun i q => hj (finProdFinEquiv (i, j.2))
    (by simp only [j0, Equiv.symm_apply_apply]; exact Prod.ext q rfl)) hΨ.anti hΨ.sum
  rw [← free_op hΨ.1] at k
  rw [E0]
  refine ⟨k.1, fun q => ?_⟩
  obtain ⟨z, z1, hz⟩ := phase (k.2 q) D univ hΨ.sum st.sum
  refine ⟨z, z1, fun x => ?_⟩
  by_cases r : x ∈ Set.range (em (B := B) (N := NF L))
  · obtain ⟨y, rfl⟩ := r; exact hz y
  · rw [hΨ.1 x (em_range r), st.1 x (em_range r), mul_zero]

lemma T_smul (c : ℂ) (Ψ : (El N → S) → ℂ) (x) : T L M ε (fun y => c * Ψ y) x = c * T L M ε Ψ x := by
  unfold T; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
lemma W_smul (c : ℂ) (Ψ : (El N → S) → ℂ) (x) : W L m (fun y => c * Ψ y) x = c * W L m Ψ x := by
  unfold W
  simp_rw [mul_left_comm _ c, tsum_mul_left, ← mul_sum]; ring
lemma unit_mul {c : ℂ} (c1 : ‖c‖ = 1) (z w : ℂ) : conj (c * z) * (c * w) = conj z * w := by
  have : conj c * c = 1 := by rw [Complex.conj_mul', c1]; simp
  rw [map_mul]; linear_combination conj z * w * this
lemma free_smul {c : ℂ} (c1 : ‖c‖ = 1) (Ψ : (El N → S) → ℂ) : free L M ε (fun y => c * Ψ y) = free L M ε Ψ := by
  unfold free; simp_rw [T_smul, unit_mul c1]
lemma Mean_smul {c : ℂ} (c1 : ‖c‖ = 1) (Ψ : (El N → S) → ℂ) : Mean L m (fun y => c * Ψ y) = Mean L m Ψ := by
  unfold Mean; simp_rw [W_smul, unit_mul c1]

/-- **The non-interacting ground state.** -/
theorem ground (hB : Big B L M) : ∃ ε0 > 0, ∀ ε, |ε| < ε0 → (∃ φ : Fin (NF L) → Z → ℂ, Lowest B L M ε φ) ∧
    ∀ φ : Fin (NF L) → Z → ℂ, Lowest B L M ε φ → State B (Psi φ) ∧ ∀ Ψ, State B Ψ →
      free L M ε (Psi φ) ≤ free L M ε Ψ ∧
      (free L M ε Ψ = free L M ε (Psi φ) ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Ψ x = c * Psi φ x) := by
  obtain ⟨ε0, e0, h⟩ := core hB
  refine ⟨ε0, e0, fun ε hε => ?_⟩
  obtain ⟨φ0, I0, h0⟩ := h ε hε
  refine ⟨⟨φ0, I0, fun φ' h' => ?_⟩, fun φ hφ => ⟨psi_state hφ.1, fun Ψ hΨ => ?_⟩⟩
  · have := (h0 _ (psi_state h')).1
    rw [free_psi I0, free_psi h'] at this; linarith
  · have le : free L M ε (Psi φ) ≤ free L M ε (Psi φ0) := by
      rw [free_psi I0, free_psi hφ.1]; linarith [hφ.2 _ I0]
    obtain ⟨c, c1, hc⟩ := (h0 _ (psi_state hφ.1)).2 le
    refine ⟨le.trans (h0 _ hΨ).1, fun q => ?_, fun ⟨z, z1, hz⟩ => ?_⟩
    · obtain ⟨d, d1, hd⟩ := (h0 _ hΨ).2 (q.le.trans le)
      have cn : c ≠ 0 := norm_ne_zero_iff.1 (by rw [c1]; exact one_ne_zero)
      exact ⟨d / c, by rw [norm_div, d1, c1, div_one], fun x => by rw [hd, hc]; field_simp⟩
    · rw [show Ψ = fun x => z * Psi φ x from funext hz, free_smul z1]

/-! ### The derivative in the interaction -/
/-- Extension by zero. -/
def ext (Φ : (El N → B × Fin 2) → ℂ) (x : El N → S) : ℂ := by
  classical exact if h : ∀ e, (x e).1 ∈ B then Φ fun e => (⟨(x e).1, h e⟩, (x e).2) else 0
lemma ext_em (Φ : (El N → B × Fin 2) → ℂ) (y) : ext Φ (em y) = Φ y := by
  exact dite_eq_left (fun e => (y e).1.2)
lemma ext_supp (Φ : (El N → B × Fin 2) → ℂ) : Supp B (ext Φ) := fun x ⟨e, he⟩ => by
  unfold ext; exact dite_eq_right fun h => he (h e)
lemma ext_res (h : Supp B Ψ) : ext (fun y : El N → B × Fin 2 => Ψ (em y)) = Ψ := by
  funext x
  by_cases r : x ∈ Set.range (em (B := B) (N := N))
  · obtain ⟨y, rfl⟩ := r; exact ext_em _ y
  · rw [ext_supp _ x (em_range r), h x (em_range r)]
lemma ext_cont (x : El N → S) : Continuous fun Φ : (El N → B × Fin 2) → ℂ => ext Φ x := by
  unfold ext
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- The same states on the finite set of configurations. -/
def Sph (B : Finset Z) (N : ℕ) : Set ((El N → B × Fin 2) → ℂ) := {Φ | Anti Φ ∧ ∑ y, ‖Φ y‖ ^ 2 = 1}
lemma ext_state {Φ : (El N → B × Fin 2) → ℂ} (h : Φ ∈ Sph B N) : State B (ext Φ) := by
  refine ⟨ext_supp Φ, fun σ x => ?_, ?_⟩
  · by_cases r : x ∈ Set.range (em (B := B) (N := N))
    · obtain ⟨y, rfl⟩ := r
      rw [ext_em, ← h.1 σ y]; exact ext_em Φ _
    · obtain ⟨e, he⟩ := em_range r
      rw [ext_supp _ x ⟨e, he⟩, mul_zero]
      exact ext_supp _ _ ⟨σ⁻¹ e, by simpa using he⟩
  · rw [(box_sum (B := B) (f := fun x => ‖ext Φ x‖ ^ 2) fun x hx => by rw [ext_supp Φ x hx]; simp).tsum_eq]
    simp_rw [ext_em]; exact h.2

lemma sph_compact : IsCompact (Sph B N) := by
  refine Metric.isCompact_of_isClosed_isBounded (IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)) ?_
  · have : {Φ : (El N → B × Fin 2) → ℂ | Anti Φ} = ⋂ (σ : Equiv.Perm (El N)) (x : El N → B × Fin 2),
        {Φ | Φ (fun e => x (σ e)) = ((σ.sign : ℤ) : ℂ) * Φ x} := by ext Φ; simp [Anti]
    show IsClosed {Φ : (El N → B × Fin 2) → ℂ | Anti Φ}
    rw [this]
    exact isClosed_iInter fun σ => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
  · refine (Metric.isBounded_closedBall (x := (0 : (El N → B × Fin 2) → ℂ)) (r := 1)).subset fun Φ h => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro y
    have : ‖Φ y‖ ^ 2 ≤ 1 := h.2 ▸ single_le_sum (f := fun y => ‖Φ y‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ y)
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 this

lemma mean_box (h : Supp B Ψ) : HasSum (fun x => conj (Ψ x) * W L m Ψ x)
    (∑ y : El N → B × Fin 2, conj (Ψ (em y)) * W L m Ψ (em y)) := box_sum fun x hx => by rw [h x hx]; simp

lemma free_cont : Continuous fun Φ : (El N → B × Fin 2) → ℂ => free L M ε (ext Φ) := by
  simp_rw [free_op (ext_supp _), ext_em]
  unfold op
  fun_prop

lemma mean_cont : Continuous fun Φ : (El N → B × Fin 2) → ℂ => (Mean L m (ext Φ)).re := by
  have w : ∀ x : El N → S, Continuous fun Φ : (El N → B × Fin 2) → ℂ => W L m (ext Φ) x := fun x => by
    unfold W
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
    have : ∀ Φ : (El N → B × Fin 2) → ℂ, ∑' q, (v m (pt L q) : ℂ) * ext Φ (move x i j q) =
        ∑ q ∈ B.image ((x i).1 - ·), (v m (pt L q) : ℂ) * ext Φ (move x i j q) := fun Φ =>
      tsum_eq_sum fun q hq => by
        rw [ext_supp Φ _ ⟨i, fun k => hq (mem_image.2 ⟨(x i).1 - q, by simpa [move] using k, by abel⟩)⟩, mul_zero]
    simp_rw [this]
    exact continuous_finsetSum _ fun q _ => continuous_const.mul (ext_cont _)
  unfold Mean
  simp_rw [(mean_box (ext_supp _)).tsum_eq, ext_em]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun y _ =>
    (Complex.continuous_conj.comp (continuous_apply y)).mul (w _))

lemma split (h : Supp B Ψ) (lam : ℝ) : (∑' x, conj (Ψ x) * (T L M ε Ψ x + lam * W L m Ψ x)).re =
    free L M ε Ψ + lam * (Mean L m Ψ).re := by
  have a := box_sum (B := B) (f := fun x => conj (Ψ x) * T L M ε Ψ x) fun x hx => by rw [h x hx]; simp
  have b := (mean_box (L := L) (m := m) h).mul_left (lam : ℂ)
  have c := a.add b
  unfold free Mean
  rw [a.tsum_eq, (mean_box h).tsum_eq, ← Complex.re_ofReal_mul, ← Complex.add_re, ← c.tsum_eq]
  congr 2; funext x; ring

lemma set_eq (lam : ℝ) : {e | ∃ Ψ : (El N → S) → ℂ, State B Ψ ∧ e = (∑' x, conj (Ψ x) * (T L M ε Ψ x + lam * W L m Ψ x)).re} =
    (fun Φ : (El N → B × Fin 2) → ℂ => free L M ε (ext Φ) + lam * (Mean L m (ext Φ)).re) '' Sph B N := by
  ext e
  constructor
  · rintro ⟨Ψ, h, rfl⟩
    exact ⟨fun y => Ψ (em y), ⟨h.anti, h.sum⟩, by simp only [ext_res h.1, split h.1]⟩
  · rintro ⟨Φ, h, rfl⟩
    exact ⟨ext Φ, ext_state h, (split (ext_supp Φ) lam).symm⟩

lemma Emin_val : Emin B L M m ε N = R14.E14B.GroundDeriv.val (Sph B N) (fun Φ => free L M ε (ext Φ)) fun Φ => (Mean L m (ext Φ)).re := by
  funext lam; unfold Emin R14.E14B.GroundDeriv.val; rw [set_eq]

/-- The least energy is attained. -/
theorem attained (h : ∃ φ : Fin N → Z → ℂ, In B L φ) (lam : ℝ) : ∃ Ψ : (El N → S) → ℂ, State B Ψ ∧
    Emin B L M m ε N lam = (∑' x, conj (Ψ x) * (T L M ε Ψ x + lam * W L m Ψ x)).re ∧
    ∀ Ψ' : (El N → S) → ℂ, State B Ψ' →
      Emin B L M m ε N lam ≤ (∑' x, conj (Ψ' x) * (T L M ε Ψ' x + lam * W L m Ψ' x)).re := by
  obtain ⟨φ, hφ⟩ := h
  have ne : (Sph B N).Nonempty := ⟨fun y => Psi φ (em y), (psi_state hφ).anti, (psi_state hφ).sum⟩
  obtain ⟨Φ, hΦ, e, le⟩ := R14.E14B.GroundDeriv.val_min sph_compact ne (free_cont (L := L) (M := M) (ε := ε))
    (mean_cont (L := L) (m := m)) lam
  rw [← Emin_val] at e
  refine ⟨ext Φ, ext_state hΦ, by rw [e, split (ext_supp Φ)], fun Ψ' h' => ?_⟩
  have := le (fun y => Ψ' (em y)) ⟨h'.anti, h'.sum⟩
  rw [← Emin_val, ext_res h'.1] at this
  rwa [split h'.1]

/-- If all states of least energy without interaction are phases of one `Ψ0`, the least energy has derivative
`<Ψ0, W Ψ0>` at zero interaction. -/
theorem deriv_of {Ψ0 : (El N → S) → ℂ} (h0 : State B Ψ0) (hm : ∀ Ψ, State B Ψ → free L M ε Ψ0 ≤ free L M ε Ψ ∧
    (free L M ε Ψ = free L M ε Ψ0 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Ψ x = c * Ψ0 x)) :
    HasDerivAt (Emin B L M m ε N) (Mean L m Ψ0).re 0 := by
  have ne : (Sph B N).Nonempty := ⟨fun y => Ψ0 (em y), h0.anti, h0.sum⟩
  have fc := free_cont (B := B) (N := N) (L := L) (M := M) (ε := ε)
  have mc := mean_cont (B := B) (N := N) (L := L) (m := m)
  have v0 : R14.E14B.GroundDeriv.val (Sph B N) (fun Φ => free L M ε (ext Φ)) (fun Φ => (Mean L m (ext Φ)).re) 0 =
      free L M ε Ψ0 := by
    obtain ⟨Φ, hΦ, e, le⟩ := R14.E14B.GroundDeriv.val_min sph_compact ne fc mc 0
    rw [zero_mul, add_zero] at e
    refine le_antisymm ?_ (e ▸ (hm _ (ext_state hΦ)).1)
    have := le (fun y => Ψ0 (em y)) ⟨h0.anti, h0.sum⟩
    rwa [zero_mul, add_zero, ext_res h0.1] at this
  have key : ∀ Φ, Φ ∈ Sph B N ∧ free L M ε (ext Φ) = R14.E14B.GroundDeriv.val (Sph B N)
      (fun Φ => free L M ε (ext Φ)) (fun Φ => (Mean L m (ext Φ)).re) 0 → (Mean L m (ext Φ)).re = (Mean L m Ψ0).re :=
    fun Φ ⟨h, q⟩ => by
      rw [v0] at q
      obtain ⟨c, c1, hc⟩ := (hm _ (ext_state h)).2.1 q
      rw [show ext Φ = fun x => c * Ψ0 x from funext hc, Mean_smul c1]
  obtain ⟨lo, l1, l2⟩ := R14.E14B.GroundDeriv.val_right sph_compact ne fc mc
  obtain ⟨hi, h1, h2⟩ := R14.E14B.GroundDeriv.val_left sph_compact ne fc mc
  obtain ⟨x, xG, ex⟩ := l1.1
  obtain ⟨y, yG, ey⟩ := h1.1
  have a : lo = (Mean L m Ψ0).re := ex ▸ key x xG
  have b : hi = (Mean L m Ψ0).re := ey ▸ key y yG
  rw [a] at l2
  rw [b] at h2
  rw [Emin_val, hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT]
  simp only [slope_fun_def_field, sub_zero]
  exact h2.sup l2

/-! ### The response of the exchange term -/
/-- Every projection of rank `N` on the plane waves `B` is the density matrix of `N` orbitals in `B`. -/
lemma proj_orbitals (L : ℝ) {γ : Matrix B B ℂ} (h1 : γ.IsHermitian) (h2 : γ * γ = γ) (h3 : γ.trace = N) :
    ∃ φ : Fin N → Z → ℂ, In B L φ ∧ gam B φ = γ := by
  obtain ⟨w, l, H⟩ := eig_exists γ h1
  have rep : ∀ a b, γ a b = ∑ j, (l j : ℂ) * (w j a * conj (w j b)) := fun a b => by
    have : γ a b = ∑ c, γ a c * if c = b then 1 else 0 := by simp
    rw [this]
    simp_rw [← H.cp, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← H.ev j a, sum_mul]
    exact sum_congr rfl fun c _ => by ring
  have l01 : ∀ j, l j = 0 ∨ l j = 1 := fun j => by
    have a : ∀ x, (l j : ℂ) * ((l j : ℂ) * w j x) = (l j : ℂ) * w j x := fun x => by
      have e := H.ev j x
      nth_rewrite 1 [← h2] at e
      simp only [Matrix.mul_apply, sum_mul] at e
      rw [sum_comm] at e
      simp_rw [mul_assoc, ← mul_sum] at e
      have : ∀ c, ∑ y, γ c y * w j y = (l j : ℂ) * w j c := fun c => H.ev j c
      simp_rw [this] at e
      simp_rw [mul_left_comm (γ x _), ← mul_sum] at e
      rw [this] at e
      exact e
    have n : ∃ x, w j x ≠ 0 := by
      by_contra k
      push Not at k
      have := H.on j j
      simp [k] at this
    obtain ⟨x, hx⟩ := n
    have : (l j : ℂ) * (l j : ℂ) = l j := mul_right_cancel₀ hx (by rw [mul_assoc]; exact a x)
    have : l j * l j = l j := by exact_mod_cast this
    rcases eq_or_ne (l j) 0 with z | z
    · exact Or.inl z
    · exact Or.inr (mul_right_cancel₀ z (by rw [this, one_mul]))
  set F := univ.filter fun j => l j = 1 with hF
  have li : ∀ j, (l j : ℂ) = if l j = 1 then 1 else 0 := fun j => by
    rcases l01 j with h | h <;> simp [h]
  have c : F.card = N := by
    have : γ.trace = (F.card : ℂ) := by
      unfold Matrix.trace
      simp only [Matrix.diag_apply, rep]
      rw [sum_comm]
      have : ∀ j, ∑ a, (l j : ℂ) * (w j a * conj (w j a)) = if l j = 1 then 1 else 0 := fun j => by
        have := H.on j j
        rw [ite_eq_left rfl] at this
        rw [← mul_sum, ← li j]
        simp_rw [mul_comm (w j _)]
        rw [this, mul_one]
      simp_rw [this]
      rw [hF, ← sum_filter]; simp
    exact_mod_cast this.symm.trans h3
  let q := (F.equivFinOfCardEq c).symm
  let φ : Fin N → Z → ℂ := fun i a => if h : a ∈ B then w (q i) ⟨a, h⟩ else 0
  have φB : ∀ i (a : B), φ i a = w (q i) a := fun i a => by simp [φ]
  refine ⟨φ, ⟨orbitals_of_finite L B (fun i a ha => dite_eq_right ha) fun i j => ?_, fun i a ha => dite_eq_right ha⟩, ?_⟩
  · rw [← sum_coe_sort B fun a => conj (φ i a) * φ j a]
    simp_rw [φB]
    rw [H.on]
    have : ((q i : B) = q j) ↔ i = j := ⟨fun h => q.injective (Subtype.ext h), fun h => by rw [h]⟩
    simp only [this]
  · ext a b
    rw [gam_apply]
    simp_rw [φB]
    rw [rep, Equiv.sum_comp q fun j : F => w j a * conj (w j b), sum_coe_sort F fun j => w j a * conj (w j b), hF, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [li j]; split_ifs <;> simp

/-- Lowest orbitals give a lowest determinant in the sense of R12.E12C.Reader. -/
lemma lowest_ground (M0 : 0 < M) (hB : Big B L M) {φ : Fin (NF L) → Z → ℂ} (h : Lowest B L M ε φ) :
    R12.E12C.Reader.Ground B L M ε (gam B φ) := by
  obtain ⟨p1, p2, p3⟩ := gam_proj h.1
  have c : (univ.filter fun a : B => R12.E12C.Reader.nsq (R12.E12C.Reader.pt L a) < 1).card = NF L := occ_card hB
  unfold R12.E12C.Reader.Ground
  dsimp only
  rw [c, H_eq M0]
  refine ⟨p1, p2, p3, fun γ' h1 h2 h3 => ?_⟩
  obtain ⟨φ', I, rfl⟩ := proj_orbitals L h1 h2 h3
  rw [trace_energy h.1.2, trace_energy I.2]
  exact h.2 φ' I

lemma Ex_box (h : ∀ i, ∀ a ∉ B, φ i a = 0) : R12.E12C.Reader.Ex B L m (gam B φ) = Ex L m (dm φ) := by
  have z1 : ∀ a b, a ∉ B → dm φ a b = 0 := fun a b ha => by
    unfold dm; exact sum_eq_zero fun i _ => by rw [h i a ha, zero_mul]
  have z2 : ∀ a b, b ∉ B → dm φ a b = 0 := fun a b hb => by
    unfold dm; exact sum_eq_zero fun i _ => by rw [h i b hb, map_zero, mul_zero]
  unfold R12.E12C.Reader.Ex Ex
  congr 2
  rw [tsum_eq_sum (s := B ×ˢ (B ×ˢ B)) fun p hp => ?_, sum_product, ← sum_coe_sort B]
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_product, ← sum_coe_sort B]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_coe_sort B]
    refine sum_congr rfl fun c _ => ?_
    refine Eq.trans (sum_coe_sort B fun d => if (a : Z) - c = b - d then
      (R12.E12C.Reader.v m (R12.E12C.Reader.pt L a - R12.E12C.Reader.pt L c) : ℂ) * (dm φ a b * conj (dm φ c d)) else 0) ?_
    have e : ∀ d : Z, ((a : Z) - c = b - d) = (d = (b : Z) - a + c) := fun d => propext
      ⟨fun h => by rw [eq_sub_iff_add_eq] at h; rw [← h]; abel, fun h => by rw [h]; abel⟩
    simp only [e, sum_ite_eq']
    split_ifs with q
    · rfl
    · unfold ExTerm; simp only [z2 _ _ q]; simp
  · unfold ExTerm
    by_cases a : p.1 ∈ B
    · by_cases b : p.2.1 ∈ B
      · have c : p.2.2 ∉ B := fun c => hp (mem_product.2 ⟨a, mem_product.2 ⟨b, c⟩⟩)
        rw [z1 _ _ c]; simp
      · rw [z2 _ _ b]; simp
    · rw [z1 _ _ a]; simp

/-- Second-order change of the exchange term along lowest orbitals, from R12.E12C.Reader. -/
lemma expands_lowest (M0 : 0 < M) (hB : Big B L M) {E D : ℝ} (h : R12.E12C.Reader.Expands B L M m E D)
    {φ : ℝ → Fin (NF L) → Z → ℂ} (hφ : ∀ᶠ ε in 𝓝 (0:ℝ), Lowest B L M ε (φ ε)) :
    Tendsto (fun ε => (Ex L m (dm (φ ε)) - Ex L m (dm (φ 0))) / ε ^ 2) (𝓝[≠] 0) (𝓝 E) := by
  classical
  choose γ hγ using R12.E12C.Reader.ground_exists B L M
  have t := (h (fun ε => if Lowest B L M ε (φ ε) then gam B (φ ε) else γ ε) fun ε => by
    split_ifs with q
    · exact lowest_ground M0 hB q
    · exact hγ ε).1
  refine t.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hφ] with ε q
  rw [ite_eq_left q, ite_eq_left hφ.self_of_nhds, Ex_box q.1.2, Ex_box hφ.self_of_nhds.1.2]
end R15.X15C.Free
#print axioms R15.X15C.Free.ground
#print axioms R15.X15C.Free.attained
#print axioms R15.X15C.Free.deriv_of
#print axioms R15.X15C.Free.expands_lowest