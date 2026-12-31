import LongTable.P_mybi8jx2_y2cyci
/-!
Exchange gradient, E13B file 3 of 5 (supporting). The density matrix to second order in `ε` in the infinite
basis (`first`, `second`), the second-order exchange energy (`exch`) and the first-order density (`dens`), by dominated
convergence. Reader's form: file 5.
-/
open Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
namespace R13.E13B.Orb
variable {ι : Type*} [AddCommGroup ι]
variable {e : ι → ℝ} {s : ι} {ε : ℝ} {N : ℕ} {S : Finset ι} {w : ι → ℝ} {μ g c W K : ℝ}
/-! ### Limits as the potential goes to zero -/
open Classical in
/-- First-order density matrix. -/
def g1 (e : ι → ℝ) (s : ι) (S : Finset ι) (a b : ι) : ℂ :=
  (if b = a + s ∨ a = b + s then 1 else 0) * ((oc S a - oc S b) / (e a - e b) : ℝ)
/-- Second-order occupations. -/
def g2 (e : ι → ℝ) (s : ι) (S : Finset ι) (a : ι) : ℂ := (1 - 2 * oc S a : ℝ) * ∑' c, g1 e s S a c * g1 e s S c a
/-- The weight. -/
def hw (w : ι → ℝ) (a : ι) : ℝ := 1 / w a ^ 2
lemma hw_nn (a : ι) : 0 ≤ hw w a := by unfold hw; positivity
lemma Hyp.hw1 (H : Hyp e s S w μ g c W K) (a : ι) : hw w a ≤ 1 := by
  have := H.w1 a
  unfold hw; rw [div_le_one (by positivity)]; nlinarith
lemma Hyp.hw3 (H : Hyp e s S w μ g c W K) (a b d : ι) : hw w a * hw w d * (hw w d * hw w b) ≤ hw w d := by
  have n := hw_nn (w := w)
  have o := H.hw1
  calc _ = hw w d * (hw w a * (hw w d * hw w b)) := by ring
    _ ≤ hw w d * 1 := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (mul_nonneg (n d) (n b)) (o a)).trans
        ((mul_le_of_le_one_left (n b) (o d)).trans (o b))) (n d)
    _ = _ := mul_one _
lemma block {φ : Fin N → ι → ℂ} (h : Orth e φ) {a b : ι} (o : oc S a = oc S b) :
    HasSum (fun c => dl φ S a c * dl φ S c b) ((1 - 2 * oc S a : ℝ) * dl φ S a b) := by
  have h1 : HasSum (fun c => P0 S a c * dm φ c b) (P0 S a a * dm φ a b) :=
    hasSum_single a fun c hc => by rw [P0_ne (Ne.symm hc), zero_mul]
  have h2 : HasSum (fun c => dm φ a c * P0 S c b) (dm φ a b * P0 S b b) :=
    hasSum_single b fun c hc => by rw [P0_ne hc, mul_zero]
  have h3 : HasSum (fun c => P0 S a c * P0 S c b) (P0 S a a * P0 S a b) :=
    hasSum_single a fun c hc => by rw [P0_ne (Ne.symm hc), zero_mul]
  convert ((dm_proj h a b).sub h1).sub (h2.sub h3) using 1
  · funext c; unfold dl; ring
  · rw [P0_diag, P0_diag, ← o]
    have q : (oc S a : ℂ) * P0 S a b = P0 S a b := by
      unfold P0; split
      · rcases oc_or (S := S) a with k | k <;> rw [k] <;> simp
      · simp
    unfold dl; push_cast; linear_combination q

section lim
variable (H : Hyp e s S w μ g c W K) (hs : Summable (hw w)) {φ : ℝ → Fin S.card → ι → ℂ} (h : ∀ ε, Gr e s ε (φ ε))
include H h
lemma at_zero : dm (φ 0) = P0 S := by
  funext a b
  have k := (dl_le (S := S) (h 0).1 a b).trans (TT_le H (h 0) (by simp [H.g0.le]))
  rw [abs_zero, mul_zero] at k
  exact sub_eq_zero.1 (norm_le_zero_iff.1 k)
lemma bds : ∃ C ≥ (0:ℝ), ∀ᶠ ε in 𝓝[≠] (0:ℝ), ε ≠ 0 ∧ |ε| < 1 ∧ (∀ a b, ‖dl (φ ε) S a b‖ ≤ C * |ε| * (hw w a * hw w b)) ∧
      ∀ a, ‖dl (φ ε) S a a‖ ≤ C * ε ^ 2 * (hw w a * hw w a) := by
  obtain ⟨C, C0, ε₀, e0, k⟩ := decay H
  refine ⟨C, C0, ?_⟩
  have n : ∀ x > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[≠] 0, |ε| < x := fun x hx => nhdsWithin_le_nhds (by
    have := (continuous_abs.tendsto (0:ℝ)).eventually_lt_const (show |(0:ℝ)| < x by rwa [abs_zero])
    exact this)
  filter_upwards [n _ e0, n 1 one_pos, self_mem_nhdsWithin] with ε a b c
  exact ⟨c, b, k ε a _ (h ε)⟩
omit h in
include hs in
lemma block_le {φ : Fin N → ι → ℂ} (h : Orth e φ) {a b : ι} (o : oc S a = oc S b) {C : ℝ} (C0 : 0 ≤ C)
    (k : ∀ a b, ‖dl φ S a b‖ ≤ C * |ε| * (hw w a * hw w b)) : ‖dl φ S a b‖ ≤ ε ^ 2 * (C ^ 2 * ∑' c, hw w c) := by
  have bl := block h o
  have n : ‖((1 - 2 * oc S a : ℝ) : ℂ) * dl φ S a b‖ = ‖dl φ S a b‖ := by
    rw [norm_mul, Complex.norm_real]
    rcases oc_or (S := S) a with k | k <;> rw [k] <;> norm_num
  rw [← n, ← bl.tsum_eq, ← mul_assoc]
  refine tsum_of_norm_bounded (hs.hasSum.mul_left _) fun c => ?_
  rw [norm_mul]
  refine (mul_le_mul (k a c) (k c _) (norm_nonneg _) ((norm_nonneg _).trans (k a c))).trans ?_
  have p := H.hw3 a b c
  calc _ = ε ^ 2 * C ^ 2 * (hw w a * hw w c * (hw w c * hw w b)) := by rw [← sq_abs ε]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left p (by positivity)
include hs
lemma first (a b : ι) : Tendsto (fun ε : ℝ => dl (φ ε) S a b / ε) (𝓝[≠] 0) (𝓝 (g1 e s S a b)) := by
  obtain ⟨C, C0, k⟩ := bds H h
  by_cases o : oc S a = oc S b
  · have z : g1 e s S a b = 0 := by unfold g1; rw [o]; simp
    rw [z]
    have t : Tendsto (fun ε : ℝ => |ε| * (C ^ 2 * ∑' c, hw w c)) (𝓝[≠] 0) (𝓝 0) := by
      have := ((continuous_abs.tendsto (0:ℝ)).mul_const (C ^ 2 * ∑' c, hw w c)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    refine squeeze_zero_norm' ?_ t
    filter_upwards [k] with ε ⟨e0, _, k, _⟩
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.2 e0)]
    refine (block_le H hs (h ε).1 o C0 k).trans_eq ?_
    rw [← sq_abs]; ring
  · have ab : a ≠ b := fun h => o (by rw [h])
    have ne : e a - e b ≠ 0 := by
      intro z
      have g0 := H.g0
      by_cases x : a ∈ S <;> by_cases y : b ∈ S
      · exact o (by rw [oc_in x, oc_in y])
      · linarith [H.lo a x, H.hi b y]
      · linarith [H.lo b y, H.hi a x]
      · exact o (by rw [oc_out x, oc_out y])
    have ge : ∀ c d, Tendsto (fun ε => dm (φ ε) c d) (𝓝[≠] 0) (𝓝 (P0 S c d)) := by
      intro c d
      have t : Tendsto (fun ε : ℝ => C * |ε| * (hw w c * hw w d)) (𝓝[≠] 0) (𝓝 0) := by
        have := (((continuous_abs.tendsto (0:ℝ)).const_mul C).mul_const (hw w c * hw w d)).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa using this
      have := (squeeze_zero_norm' (k.mono fun ε k => k.2.2.1 c d) t).add_const (P0 S c d)
      rw [zero_add] at this
      exact this.congr fun ε => by unfold dl; ring
    have t := ((((ge (a + s) b).add (ge (a - s) b)).sub (ge a (b + s))).sub (ge a (b - s))).neg.div_const ((e a - e b : ℝ) : ℂ)
    have v : -(P0 S (a + s) b + P0 S (a - s) b - P0 S a (b + s) - P0 S a (b - s)) / ((e a - e b : ℝ) : ℂ) = g1 e s S a b := by
      unfold g1 P0
      by_cases x : b = a + s
      · subst x
        have y : a - s ≠ a + s := fun y => H.s2 (by
          have := sub_eq_iff_eq_add.1 y; rw [add_assoc] at this; simpa using this)
        have y' : a ≠ a + s + s := fun y => H.s2 (by rw [add_assoc] at y; simpa using y)
        rw [ite_eq_left rfl, ite_eq_right y, ite_eq_right y', ite_eq_left (by abel), ite_eq_left (Or.inl rfl)]
        push_cast; ring
      · by_cases y : a = b + s
        · subst y
          have y' : b + s + s ≠ b := fun y => x y.symm
          have y2 : b + s ≠ b - s := fun y => H.s2 (by
            have := eq_sub_iff_add_eq.1 y; rw [add_assoc] at this; simpa using this)
          rw [ite_eq_right y', ite_eq_left (by abel), ite_eq_left rfl, ite_eq_right y2, ite_eq_left (Or.inr rfl)]
          have : (oc S (b + s - s)) = oc S b := by rw [add_sub_cancel_right]
          rw [this]
          push_cast; ring
        · rw [ite_eq_right (Ne.symm x), ite_eq_right (fun h => y (sub_eq_iff_eq_add.1 h)), ite_eq_right y,
            ite_eq_right (fun h => x (eq_sub_iff_add_eq.1 h).symm), ite_eq_right (by tauto)]
          simp
    rw [v] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε e0
    have e0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 e0
    have ne' : ((e a - e b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ne
    have c := (h ε).comm ab
    unfold dl
    rw [P0_ne ab, sub_zero, div_eq_div_iff ne' e0]
    linear_combination -c
lemma second (a : ι) : Tendsto (fun ε : ℝ => dl (φ ε) S a a / (ε : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 (g2 e s S a)) := by
  obtain ⟨C, C0, k⟩ := bds H h
  have t : Tendsto (fun ε : ℝ => ∑' c, (dl (φ ε) S a c / ε) * (dl (φ ε) S c a / ε)) (𝓝[≠] 0)
      (𝓝 (∑' c, g1 e s S a c * g1 e s S c a)) := by
    refine tendsto_tsum_of_dominated_convergence (hs.mul_left (C ^ 2)) (fun c => (first H hs h a c).mul (first H hs h c a)) ?_
    filter_upwards [k] with ε ⟨e0, _, k, _⟩ c
    have e1 := abs_pos.2 e0
    have q : ∀ a b, ‖dl (φ ε) S a b / ε‖ ≤ C * (hw w a * hw w b) := fun a b => by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ e1]
      exact (k a b).trans_eq (by ring)
    rw [norm_mul]
    refine (mul_le_mul (q a c) (q c a) (norm_nonneg _) ((norm_nonneg _).trans (q a c))).trans ?_
    have n := hw_nn (w := w)
    have p := H.hw3 a a c
    nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg C)]
  refine (t.const_mul ((1 - 2 * oc S a : ℝ) : ℂ)).congr fun ε => ?_
  have b := (block (S := S) (h ε).1 (a := a) rfl).tsum_eq
  have : ∑' c, (dl (φ ε) S a c / ε) * (dl (φ ε) S c a / ε) = (∑' c, dl (φ ε) S a c * dl (φ ε) S c a) / (ε : ℂ) ^ 2 := by
    rw [← tsum_div_const]; exact tsum_congr fun c => by rw [div_mul_div_comm, sq]
  rw [this, b, ← mul_div_assoc, ← mul_assoc, ← Complex.ofReal_mul]
  have : (1 - 2 * oc S a) * (1 - 2 * oc S a) = 1 := by
    rcases oc_or (S := S) a with k | k <;> rw [k] <;> norm_num
  rw [this]; simp
omit H h hs in
/-- Terms of the exchange energy: `a, b, c` free, the fourth label is `b - a + c`. -/
def qt (v : ι → ℝ) (G : ι → ι → ℂ) (p : ι × ι × ι) : ℂ :=
  (v (p.1 - p.2.2) : ℂ) * (G p.1 p.2.1 * conj (G p.2.2 (p.2.1 - p.1 + p.2.2)))
omit H h hs in
open Classical in
/-- Terms of the second-order exchange energy. -/
def ql (e : ι → ℝ) (s : ι) (S : Finset ι) (v : ι → ℝ) (p : ι × ι × ι) : ℂ :=
  (v (p.1 - p.2.2) : ℂ) * ((if p.1 = p.2.1 then oc S p.1 * conj (g2 e s S p.2.2) + g2 e s S p.1 * oc S p.2.2 else 0)
    + g1 e s S p.1 p.2.1 * conj (g1 e s S p.2.2 (p.2.1 - p.1 + p.2.2)))
omit h in
lemma w3 : Summable fun p : ι × ι × ι => hw w p.1 * (hw w p.2.1 * hw w p.2.2) :=
  hs.mul_of_nonneg (hs.mul_of_nonneg hs (fun _ => hw_nn _) fun _ => hw_nn _) (fun _ => hw_nn _)
    fun _ => mul_nonneg (hw_nn _) (hw_nn _)
omit h hs in
lemma P0_bd (a b : ι) : ‖P0 S a b‖ ≤ W ^ 4 * (hw w a * hw w b) := by
  have n := hw_nn (w := w)
  have W4 : 0 ≤ W ^ 4 := by positivity
  unfold P0
  split
  · rename_i x; subst x
    by_cases ha : a ∈ S
    · rw [oc_in ha]
      have w0 : 0 < w a := one_pos.trans_le (H.w1 a)
      have := pow_le_pow_left₀ w0.le (H.wS a ha) 4
      unfold hw
      rw [show W ^ 4 * (1 / w a ^ 2 * (1 / w a ^ 2)) = W ^ 4 / w a ^ 4 by field_simp, le_div_iff₀ (by positivity)]
      simpa using this
    · rw [oc_out ha]; simpa using mul_nonneg W4 (mul_nonneg (n a) (n a))
  · simpa using mul_nonneg W4 (mul_nonneg (n a) (n b))
omit h hs in
lemma qt_bd {v : ι → ℝ} {V A : ℝ} (hv : ∀ a, |v a| ≤ V) {G G' : ι → ι → ℂ} {A' : ℝ} (hG : ∀ a b, ‖G a b‖ ≤ A * (hw w a * hw w b))
    (hG' : ∀ a b, ‖G' a b‖ ≤ A' * (hw w a * hw w b)) (A0 : 0 ≤ A) (A0' : 0 ≤ A') (p : ι × ι × ι) :
    ‖(v (p.1 - p.2.2) : ℂ) * (G p.1 p.2.1 * conj (G' p.2.2 (p.2.1 - p.1 + p.2.2)))‖
      ≤ V * (A * A') * (hw w p.1 * (hw w p.2.1 * hw w p.2.2)) := by
  have n := hw_nn (w := w)
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul (hv _) ?_ (by positivity) ((abs_nonneg _).trans (hv 0))
  refine (mul_le_mul (hG _ _) (hG' _ _) (norm_nonneg _) (by have := n p.1; have := n p.2.1; positivity)).trans ?_
  have : A' * (hw w p.2.2 * hw w (p.2.1 - p.1 + p.2.2)) ≤ A' * (hw w p.2.2 * 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.hw1 _) (n _)) A0'
  refine (mul_le_mul_of_nonneg_left this (by have := n p.1; have := n p.2.1; positivity)).trans_eq (by ring)
omit h in
lemma qt_sm {v : ι → ℝ} {V A : ℝ} (hv : ∀ a, |v a| ≤ V) {G : ι → ι → ℂ} (hG : ∀ a b, ‖G a b‖ ≤ A * (hw w a * hw w b))
    (A0 : 0 ≤ A) : Summable (qt v G) :=
  Summable.of_norm_bounded ((w3 H hs).mul_left _) (qt_bd H hv hG hG A0 A0)
/-- The exchange series converges absolutely for small `ε`. -/
lemma exch_sm {v : ι → ℝ} {V : ℝ} (hv : ∀ a, |v a| ≤ V) : ∀ᶠ ε in 𝓝[≠] (0:ℝ), Summable (qt v (dm (φ ε))) := by
  obtain ⟨C, C0, k⟩ := bds H h
  filter_upwards [k] with ε ⟨_, e1, k, _⟩
  refine qt_sm H hs hv (A := C + W ^ 4) (fun a b => ?_) (by positivity)
  have : dm (φ ε) a b = dl (φ ε) S a b + P0 S a b := by unfold dl; ring
  rw [this, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((k a b).trans ?_) (P0_bd H a b))
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right C0 e1.le) (mul_nonneg (hw_nn _) (hw_nn _))
open Classical in
/-- **Second-order exchange energy.** -/
theorem exch {v : ι → ℝ} {V : ℝ} (hv : ∀ a, |v a| ≤ V) :
    Tendsto (fun ε : ℝ => (∑' p, qt v (dm (φ ε)) p - ∑' p, qt v (dm (φ 0)) p) / (ε : ℂ) ^ 2) (𝓝[≠] 0)
      (𝓝 (∑' p, ql e s S v p)) := by
  obtain ⟨C, C0, k⟩ := bds H h
  have V0 : 0 ≤ V := (abs_nonneg _).trans (hv 0)
  have n := hw_nn (w := w)
  rw [at_zero H h]
  have t : Tendsto (fun ε : ℝ => ∑' p, (qt v (dm (φ ε)) p - qt v (P0 S) p) / (ε : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 (∑' p, ql e s S v p)) := by
    have ex : ∀ ε p, (qt v (dm (φ ε)) p - qt v (P0 S) p) / (ε : ℂ) ^ 2 = (v (p.1 - p.2.2) : ℂ) *
        ((if p.1 = p.2.1 then oc S p.1 * conj (dl (φ ε) S p.2.2 p.2.2 / (ε : ℂ) ^ 2) + dl (φ ε) S p.1 p.1 / (ε : ℂ) ^ 2 * oc S p.2.2 else 0)
          + dl (φ ε) S p.1 p.2.1 / ε * conj (dl (φ ε) S p.2.2 (p.2.1 - p.1 + p.2.2) / ε)) := by
      rintro ε ⟨a, b, c⟩
      have d : ∀ a b, dm (φ ε) a b = dl (φ ε) S a b + P0 S a b := fun a b => by unfold dl; ring
      have cq : conj ((ε : ℂ) ^ 2) = (ε : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Complex.conj_ofReal]
      unfold qt
      simp only [d, cq, map_add, map_div₀, Complex.conj_ofReal]
      by_cases x : a = b
      · subst x
        rw [ite_eq_left rfl, sub_self, zero_add, P0_diag, P0_diag, Complex.conj_ofReal]; ring
      · rw [ite_eq_right x, P0_ne x, P0_ne (a := c) fun h => x (by
          have : b - a = 0 := by simpa using h.symm
          exact (sub_eq_zero.1 this).symm)]
        simp only [map_zero]; ring
    simp_rw [ex]
    have cj : ∀ {u : ℝ → ℂ} {z : ℂ}, Tendsto u (𝓝[≠] 0) (𝓝 z) → Tendsto (fun ε => conj (u ε)) (𝓝[≠] 0) (𝓝 (conj z)) :=
      fun t => (Complex.continuous_conj.tendsto _).comp t
    refine tendsto_tsum_of_dominated_convergence ((w3 H hs).mul_left (V * (2 * W ^ 4 * C + C * C))) (fun p => ?_) ?_
    · unfold ql
      refine Tendsto.const_mul _ (Tendsto.add ?_ ((first H hs h _ _).mul (cj (first H hs h _ _))))
      split
      · exact ((cj (second H hs h _)).const_mul _).add ((second H hs h _).mul_const _)
      · exact tendsto_const_nhds
    · filter_upwards [k] with ε ⟨e0, _, k1, k2⟩ p
      have e1 := abs_pos.2 e0
      have q : ∀ a b, ‖dl (φ ε) S a b / ε‖ ≤ C * (hw w a * hw w b) := fun a b => by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ e1]
        exact (k1 a b).trans_eq (by ring)
      have q2 : ∀ a, ‖dl (φ ε) S a a / (ε : ℂ) ^ 2‖ ≤ C * (hw w a * hw w a) := fun a => by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_le_iff₀ (by positivity)]
        exact (k2 a).trans_eq (by ring)
      have o : ∀ a, ‖(oc S a : ℂ)‖ ≤ W ^ 4 * (hw w a * hw w a) := fun a => by
        have := P0_bd H a a; rwa [P0_diag] at this
      have one := H.hw1
      have W4 : 0 ≤ W ^ 4 := by positivity
      rw [mul_add]
      refine (norm_add_le _ _).trans ?_
      have r2 := qt_bd H hv q q C0 C0 p
      have r1 : ‖(v (p.1 - p.2.2) : ℂ) * (if p.1 = p.2.1 then oc S p.1 * conj (dl (φ ε) S p.2.2 p.2.2 / (ε : ℂ) ^ 2) + dl (φ ε) S p.1 p.1 / (ε : ℂ) ^ 2 * oc S p.2.2 else 0)‖
          ≤ V * (2 * W ^ 4 * C) * (hw w p.1 * (hw w p.2.1 * hw w p.2.2)) := by
        have h3 : 0 ≤ hw w p.1 * (hw w p.2.1 * hw w p.2.2) := mul_nonneg (n _) (mul_nonneg (n _) (n _))
        split
        · rename_i x
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
          refine mul_le_mul (hv _) ?_ (norm_nonneg _) V0
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj, ← x]
          have m1 := mul_le_mul (o p.1) (q2 p.2.2) (norm_nonneg _) ((norm_nonneg _).trans (o p.1))
          have m2 := mul_le_mul (q2 p.1) (o p.2.2) (norm_nonneg _) ((norm_nonneg _).trans (q2 p.1))
          have m3 : hw w p.1 * hw w p.1 * (hw w p.2.2 * hw w p.2.2) ≤ hw w p.1 * hw w p.1 * (hw w p.2.2 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one _) (n _)) (mul_nonneg (n _) (n _))
          have m4 := mul_le_mul_of_nonneg_left m3 (mul_nonneg W4 C0)
          linarith
        · rw [mul_zero, norm_zero]; positivity
      linarith
  refine t.congr' ?_
  filter_upwards [exch_sm H hs h hv] with ε a
  rw [tsum_div_const, (a.tsum_sub (qt_sm H hs hv (P0_bd H) (by positivity)))]
/-- **First-order density.** -/
theorem dens : Tendsto (fun ε : ℝ => (∑' a, dm (φ ε) a (a + s)) / (ε : ℂ)) (𝓝[≠] 0) (𝓝 (∑' a, g1 e s S a (a + s))) := by
  obtain ⟨C, C0, k⟩ := bds H h
  have t := tendsto_tsum_of_dominated_convergence (hs.mul_left C) (fun a => first H hs h a (a + s)) (by
    filter_upwards [k] with ε ⟨e0, _, k, _⟩ a
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.2 e0)]
    refine (k a _).trans ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.hw1 (a + s)) (hw_nn (w := w) a)) (mul_nonneg C0 (abs_nonneg ε))
    linarith)
  refine t.congr fun ε => ?_
  rw [← tsum_div_const]
  exact tsum_congr fun a => by unfold dl; rw [P0_ne fun h => H.s1 (by simpa using h.symm), sub_zero]
end lim
end R13.E13B.Orb
#print axioms R13.E13B.Orb.exch
#print axioms R13.E13B.Orb.dens