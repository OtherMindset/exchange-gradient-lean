import LongTable.P_mybi5qea_d4kbot
/-!
Exchange gradient, E13B file 2 of 5 (supporting). `decay`: for a weak potential the density matrix of a
lowest determinant differs from the filled sphere by `O(ε)`, its diagonal by `O(ε²)`, with weights that make every sum
over the infinite basis converge. `exists_gr`: determinants of lowest energy exist. Reader's form: file 5.
-/
open Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
namespace R13.E13B.Orb
variable {ι : Type*} [AddCommGroup ι]
variable {e : ι → ℝ} {s : ι} {ε : ℝ} {N : ℕ} {φ : Fin N → ι → ℂ} {S : Finset ι}
/-- The hypotheses on energies, wave vector and weights. -/
structure Hyp (e : ι → ℝ) (s : ι) (S : Finset ι) (w : ι → ℝ) (μ g c W K : ℝ) : Prop where
  g0 : 0 < g
  lo : ∀ a ∈ S, e a ≤ μ - g
  hi : ∀ a ∉ S, μ + g ≤ e a
  s1 : s ≠ 0
  s2 : s + s ≠ 0
  w1 : ∀ a, 1 ≤ w a
  wS : ∀ a ∈ S, w a ≤ W
  ws : ∀ a, w a ≤ K * w (a + s) ∧ w a ≤ K * w (a - s)
  c0 : 0 < c
  cw : ∀ a ∈ S, ∀ b ∉ S, c * w b ≤ e b - e a
variable {w : ι → ℝ} {μ g c W K : ℝ}
lemma TT_ineq (H : Hyp e s S w μ g c W K) {φ : Fin S.card → ι → ℂ} (h : Gr e s ε φ) :
    g * TT φ S ≤ 2 * |ε| * (TT φ S + 2 * S.card * √(TT φ S)) := by
  obtain ⟨φ0, o0, d0⟩ := sphere e S
  have x0 : xs φ0 = oc S := by
    funext a; have := dm_diag (φ := φ0) a; rw [d0, P0_diag] at this; exact (Complex.ofReal_injective this).symm
  have E := (en_sum (s := s) (ε := ε) h.1).sub (en_sum (s := s) (ε := ε) o0)
  have E := E.sub (((xs_sum h.1).sub (oc_card S)).mul_left μ)
  have T := (tt_sm (S := S) h.1).hasSum
  have T' := (Equiv.hasSum_iff (Equiv.addRight s) (f := tt φ S)).2 T
  have O := oc_card S
  have O' := (Equiv.hasSum_iff (Equiv.addRight s) (f := oc S)).2 O
  have R := (T.mul_left g).sub ((((T'.add T).div_const 2).add ((O'.add O).mul_right √(TT φ S))).mul_left (2 * |ε|))
  have k := hasSum_le (fun a => ?_) R E
  · have m := h.2 _ o0
    change g * TT φ S - 2 * |ε| * ((TT φ S + TT φ S) / 2 + _) ≤ _ at k
    linarith
  · have na : a + s ≠ a := fun h => H.s1 (by simpa using h)
    simp only [Function.comp, Equiv.coe_addRight, x0, d0, P0_ne na, Complex.zero_re, mul_zero, add_zero]
    have b1 : ‖dm φ (a + s) a‖ ≤ (tt φ S (a + s) + tt φ S a) / 2 + (oc S (a + s) + oc S a) * √(TT φ S) := by
      have r := Real.sqrt_nonneg (TT φ S)
      have t1 := tt_nn (φ := φ) (S := S) a
      have t2 := tt_nn (φ := φ) (S := S) (a + s)
      have big : ‖dm φ (a + s) a‖ ≤ √(TT φ S) := by
        have := dl_le (S := S) h.1 (a + s) a
        unfold dl at this; rwa [P0_ne na, sub_zero] at this
      by_cases k1 : a ∈ S
      · rw [oc_in k1]; nlinarith [oc_nn (S := S) (a + s)]
      by_cases k2 : a + s ∈ S
      · rw [oc_in k2]; nlinarith [oc_nn (S := S) a]
      · rw [oc_out k1, oc_out k2, tt_out k1, tt_out k2]
        have := dm_le (φ := φ) (a + s) a
        have := abs_le_of_sq_le_sq' (this.trans (show _ ≤ ((xs φ (a + s) + xs φ a) / 2) ^ 2 by
          nlinarith [sq_nonneg (xs φ (a + s) - xs φ a)])) (by have := xs_nn (φ := φ) a; have := xs_nn (φ := φ) (a + s); positivity)
        linarith [this.2]
    have b2 : -(|ε| * ‖dm φ (a + s) a‖) ≤ ε * (dm φ (a + s) a).re := by
      refine (neg_le_neg (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg ε))).trans ?_
      rw [← abs_mul]; exact neg_abs_le _
    have b3 : g * tt φ S a ≤ (e a - μ) * (xs φ a - oc S a) := by
      have x1 := xs_nn (φ := φ) a
      have x2 := xs_le h.1 a
      unfold tt
      by_cases k : a ∈ S
      · rw [oc_in k, abs_of_nonpos (by linarith)]; nlinarith [H.lo a k]
      · rw [oc_out k, sub_zero, abs_of_nonneg x1]; nlinarith [H.hi a k]
    have := mul_le_mul_of_nonneg_left b1 (abs_nonneg ε)
    linarith
lemma TT_le (H : Hyp e s S w μ g c W K) {φ : Fin S.card → ι → ℂ} (h : Gr e s ε φ) (he : 4 * |ε| ≤ g) :
    √(TT φ S) ≤ 8 * S.card / g * |ε| := by
  have k := TT_ineq H h
  have q := Real.mul_self_sqrt (TT_nn (φ := φ) (S := S))
  have t := TT_nn (φ := φ) (S := S)
  have g0 := H.g0
  rcases (Real.sqrt_nonneg (TT φ S)).eq_or_lt with z | z
  · rw [← z]; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ g0]
    refine le_of_mul_le_mul_right ?_ z
    have : g / 2 * TT φ S ≤ 4 * |ε| * S.card * √(TT φ S) := by nlinarith
    nlinarith

/-! ### Decay -/
lemma boot (h : Orth e φ) (T : TT φ S ≤ 1 / 2) {A : ℝ} {h' : ι → ℝ} (h0 : ∀ b, 0 ≤ A * h' b)
    (H : ∀ a ∈ S, ∀ b ∉ S, ‖dm φ a b‖ ≤ |ε| * (A * h' b)) {b : ι} (hb : b ∉ S) :
    √(xs φ b) ≤ |ε| * (√(2 * S.card) * A * h' b) := by
  have x0 := xs_nn (φ := φ) b
  have k := hasSum_le (fun c => ?_) (dm_row h b)
    (((oc_card S).mul_left ((|ε| * (A * h' b)) ^ 2)).add ((tt_sm (S := S) h).hasSum.mul_left (xs φ b)))
  · change _ ≤ _ + xs φ b * TT φ S at k
    have : xs φ b ≤ 2 * S.card * (|ε| * (A * h' b)) ^ 2 := by nlinarith
    refine (Real.sqrt_le_sqrt this).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (abs_nonneg _) (h0 b))]; ring
  · by_cases hc : c ∈ S
    · rw [oc_in hc, dm_symm, mul_one]
      have := pow_le_pow_left₀ (norm_nonneg _) (H c hc b hb) 2
      have := mul_nonneg x0 (tt_nn (φ := φ) (S := S) c)
      linarith
    · rw [oc_out hc, tt_out hc, mul_zero, zero_add]; exact dm_le b c
lemma comm_bd (H : Hyp e s S w μ g c W K) {φ : Fin S.card → ι → ℂ} (h : Gr e s ε φ) {a b : ι} (ha : a ∈ S)
    (hb : b ∉ S) {Q : ℝ} (hQ : ‖dm φ (a + s) b‖ + ‖dm φ (a - s) b‖ + ‖dm φ a (b + s)‖ + ‖dm φ a (b - s)‖ ≤ Q) :
    ‖dm φ a b‖ ≤ |ε| * (Q / c * (1 / w b)) := by
  have w0 : 0 < w b := one_pos.trans_le (H.w1 b)
  have k := congrArg norm (h.comm (a := a) (b := b) fun h => hb (h ▸ ha))
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at k
  have r := H.cw a ha b hb
  have t : ‖dm φ (a + s) b + dm φ (a - s) b - dm φ a (b + s) - dm φ a (b - s)‖ ≤ Q :=
    ((norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)).trans hQ
  have k2 : c * w b * ‖dm φ a b‖ ≤ |ε| * Q := by
    calc _ ≤ |e a - e b| * ‖dm φ a b‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [abs_sub_comm]; exact r.trans (le_abs_self _)
      _ = _ := k
      _ ≤ _ := mul_le_mul_of_nonneg_left t (abs_nonneg ε)
  have c0 := H.c0
  rw [show |ε| * (Q / c * (1 / w b)) = |ε| * Q / (c * w b) by field_simp, le_div_iff₀ (by positivity)]
  linarith

/-- **Decay.** The density matrix differs from the filled sphere by `O(ε)`, with weights. -/
theorem decay (H : Hyp e s S w μ g c W K) : ∃ C ≥ (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε, |ε| < ε₀ →
    ∀ φ : Fin S.card → ι → ℂ, Gr e s ε φ →
      (∀ a b, ‖dl φ S a b‖ ≤ C * |ε| * (1 / w a ^ 2 * (1 / w b ^ 2))) ∧
      ∀ a, ‖dl φ S a a‖ ≤ C * ε ^ 2 * (1 / w a ^ 2 * (1 / w a ^ 2)) := by
  have g0 := H.g0
  have c0 := H.c0
  have w0 : ∀ a, 0 < w a := fun a => one_pos.trans_le (H.w1 a)
  have K0 : 0 ≤ K := by
    have := (H.ws 0).1; have a := w0 0; have b := w0 (0 + s)
    by_contra k; nlinarith
  let C0 : ℝ := 8 * S.card / g
  let A1 : ℝ := √(2 * S.card) * (4 / c)
  let A2 : ℝ := A1 + |W|
  let A3 : ℝ := (2 * A2 + 2 * (A2 * K)) / c
  let A4 : ℝ := √(2 * S.card) * A3
  have hC0 : 0 ≤ C0 := by positivity
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hA3 : 0 ≤ A3 := by positivity
  have hA4 : 0 ≤ A4 := by positivity
  refine ⟨C0 * W ^ 4 + C0 ^ 2 * W ^ 4 + A3 * W ^ 2 + A4 ^ 2, by positivity, min 1 (min (g / 4) (1 / (2 * C0 + 1))),
    by positivity, fun ε he φ h => ?_⟩
  obtain ⟨e1, he⟩ := lt_min_iff.1 he
  obtain ⟨e2, e3⟩ := lt_min_iff.1 he
  rw [lt_div_iff₀ (by positivity)] at e3
  have e0 := abs_nonneg ε
  have T1 : √(TT φ S) ≤ C0 * |ε| := TT_le H h (by linarith)
  have T2 : TT φ S ≤ 1 / 2 := by
    have := Real.mul_self_sqrt (TT_nn (φ := φ) (S := S))
    have := Real.sqrt_nonneg (TT φ S)
    nlinarith
  have o := h.1
  have s1 : ∀ a, √(xs φ a) ≤ 1 := fun a => Real.sqrt_le_one.2 (xs_le o a)
  have le2 : ∀ a b, ‖dm φ a b‖ ≤ √(xs φ b) := fun a b => (dm_le' a b).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) (s1 a))
  have b1 : ∀ b ∉ S, √(xs φ b) ≤ |ε| * (√(2 * S.card) * (4 / c) * (1 / w b)) := fun b hb =>
    boot o T2 (h' := fun b => 1 / w b) (fun b => by have := w0 b; positivity) (fun a ha b hb =>
      comm_bd H h ha hb (Q := 4) (by
        have l := fun p q => (le2 p q).trans (s1 q)
        linarith [l (a+s) b, l (a-s) b, l a (b+s), l a (b-s)])) hb
  have b2 : ∀ b, √(xs φ b) ≤ A2 / w b := fun b => by
    have := w0 b
    by_cases hb : b ∈ S
    · refine (s1 b).trans ?_
      rw [le_div_iff₀ this, one_mul]; exact (H.wS b hb).trans ((le_abs_self W).trans (by simp only [A2]; linarith))
    · refine (b1 b hb).trans ?_
      calc _ ≤ 1 * (A1 * (1 / w b)) := mul_le_mul_of_nonneg_right e1.le (by positivity)
        _ = A1 / w b := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by simp only [A2]; linarith [abs_nonneg W]) this.le
  have sh : ∀ b b', w b ≤ K * w b' → A2 / w b' ≤ A2 * K / w b := fun b b' k => by
    rw [div_le_div_iff₀ (w0 b') (w0 b)]; nlinarith
  have b3 : ∀ a ∈ S, ∀ b ∉ S, ‖dm φ a b‖ ≤ |ε| * (A3 * (1 / w b ^ 2)) := fun a ha b hb => by
    refine (comm_bd H h ha hb (Q := (2 * A2 + 2 * (A2 * K)) / w b) ?_).trans_eq ?_
    · have p1 := (le2 (a+s) b).trans (b2 b)
      have p2 := (le2 (a-s) b).trans (b2 b)
      have p3 := ((le2 a (b+s)).trans (b2 _)).trans (sh b _ (H.ws b).1)
      have p4 := ((le2 a (b-s)).trans (b2 _)).trans (sh b _ (H.ws b).2)
      rw [show (2 * A2 + 2 * (A2 * K)) / w b = 2 * (A2 / w b) + 2 * (A2 * K / w b) by ring]; linarith
    · have := w0 b; simp only [A3]; field_simp
  have b4 : ∀ b ∉ S, √(xs φ b) ≤ |ε| * (A4 * (1 / w b ^ 2)) := fun b hb =>
    boot o T2 (h' := fun b => 1 / w b ^ 2) (fun b => by have := w0 b; positivity) b3 hb
  have hS : ∀ a ∈ S, 1 ≤ W ^ 2 * (1 / w a ^ 2) := fun a ha => by
    have := w0 a
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]; exact pow_le_pow_left₀ this.le (H.wS a ha) 2
  have ho : ∀ a, 0 ≤ 1 / w a ^ 2 := fun a => by positivity
  have oo : ∀ a ∉ S, ∀ b ∉ S, ‖dl φ S a b‖ ≤ A4 ^ 2 * ε ^ 2 * (1 / w a ^ 2 * (1 / w b ^ 2)) := fun a ha b hb => by
    have p : P0 S a b = 0 := by unfold P0; split <;> simp [oc_out ha]
    unfold dl; rw [p, sub_zero]
    refine (dm_le' a b).trans ((mul_le_mul (b4 a ha) (b4 b hb) (Real.sqrt_nonneg _) (by have := ho a; positivity)).trans_eq ?_)
    rw [← sq_abs ε]; ring
  have ss : ∀ a ∈ S, ∀ b ∈ S, ∀ x ≥ (0:ℝ), x ≤ x * W ^ 4 * (1 / w a ^ 2 * (1 / w b ^ 2)) := fun a ha b hb x hx => by
    have := one_le_mul_of_one_le_of_one_le (hS a ha) (hS b hb)
    calc x = x * 1 := (mul_one x).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left this hx
      _ = _ := by ring
  have io : ∀ a ∈ S, ∀ b ∉ S, ‖dm φ a b‖ ≤ A3 * W ^ 2 * |ε| * (1 / w a ^ 2 * (1 / w b ^ 2)) := fun a ha b hb => by
    refine (b3 a ha b hb).trans ?_
    have := mul_le_mul_of_nonneg_left (hS a ha) (show 0 ≤ |ε| * (A3 * (1 / w b ^ 2)) by have := ho b; positivity)
    linarith
  have e4 : ε ^ 2 ≤ |ε| := by rw [← sq_abs]; nlinarith
  constructor
  · intro a b
    have q : 0 ≤ 1 / w a ^ 2 * (1 / w b ^ 2) := mul_nonneg (ho a) (ho b)
    have up : ∀ X, X ≤ C0 * W ^ 4 + C0 ^ 2 * W ^ 4 + A3 * W ^ 2 + A4 ^ 2 → X * |ε| * (1 / w a ^ 2 * (1 / w b ^ 2)) ≤
        (C0 * W ^ 4 + C0 ^ 2 * W ^ 4 + A3 * W ^ 2 + A4 ^ 2) * |ε| * (1 / w a ^ 2 * (1 / w b ^ 2)) := fun X hX =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX e0) q
    have n1 : 0 ≤ C0 * W ^ 4 := by positivity
    have n2 : 0 ≤ C0 ^ 2 * W ^ 4 := by positivity
    have n3 : 0 ≤ A3 * W ^ 2 := by positivity
    have n4 : 0 ≤ A4 ^ 2 := by positivity
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · refine ((dl_le o a b).trans (T1.trans (ss a ha b hb _ (by positivity)))).trans ?_
      refine le_trans (le_of_eq ?_) (up (C0 * W ^ 4) (by linarith)); ring
    · unfold dl; rw [P0_ne fun h => hb (by rw [← h]; exact ha), sub_zero]
      exact (io a ha b hb).trans (up _ (by linarith))
    · unfold dl; rw [P0_ne fun h => ha (by rw [h]; exact hb), sub_zero, dm_symm]
      refine (io b hb a ha).trans (le_trans (le_of_eq ?_) (up (A3 * W ^ 2) (by linarith))); ring
    · refine (oo a ha b hb).trans (le_trans ?_ (up (A4 ^ 2) (by linarith)))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e4 n4) q
  · intro a
    have q : 0 ≤ 1 / w a ^ 2 * (1 / w a ^ 2) := mul_nonneg (ho a) (ho a)
    have up : ∀ X, X ≤ C0 * W ^ 4 + C0 ^ 2 * W ^ 4 + A3 * W ^ 2 + A4 ^ 2 → X * ε ^ 2 * (1 / w a ^ 2 * (1 / w a ^ 2)) ≤
        (C0 * W ^ 4 + C0 ^ 2 * W ^ 4 + A3 * W ^ 2 + A4 ^ 2) * ε ^ 2 * (1 / w a ^ 2 * (1 / w a ^ 2)) := fun X hX =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX (sq_nonneg _)) q
    have n1 : 0 ≤ C0 * W ^ 4 := by positivity
    have n2 : 0 ≤ C0 ^ 2 * W ^ 4 := by positivity
    have n3 : 0 ≤ A3 * W ^ 2 := by positivity
    have n4 : 0 ≤ A4 ^ 2 := by positivity
    by_cases ha : a ∈ S
    · have : ‖dl φ S a a‖ ≤ C0 ^ 2 * ε ^ 2 := by
        have e : ‖dl φ S a a‖ = tt φ S a := by
          unfold dl; rw [P0_diag, dm_diag, ← Complex.ofReal_sub, Complex.norm_real]; rfl
        rw [e]
        refine (tt_le o a).trans ?_
        rw [← Real.sq_sqrt (TT_nn (φ := φ) (S := S)), ← sq_abs ε, ← mul_pow]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) T1 2
      refine (this.trans (ss a ha a ha _ (by positivity))).trans ?_
      refine le_trans (le_of_eq ?_) (up (C0 ^ 2 * W ^ 4) (by linarith)); ring
    · exact (oo a ha a ha).trans (up _ (by linarith))
/-! ### Existence of determinants of lowest energy -/
/-- Convergence of sums from convergence of terms, under a uniform weighted bound. -/
lemma tail {u : ι → ℝ} {t : Finset ι} {ρ R : ℝ} (r0 : 0 < ρ) (ht : ∀ a ∉ t, ρ ≤ u a) (u0 : ∀ a, 1 ≤ u a) {G : ι → ℂ}
    (h : Summable fun a => u a * ‖G a‖) (hR : ∑' a, u a * ‖G a‖ ≤ R) : ‖∑' a, G a - ∑ a ∈ t, G a‖ ≤ R / ρ := by
  classical
  have sm : Summable G := Summable.of_norm_bounded h fun a => le_mul_of_one_le_left (norm_nonneg _) (u0 a)
  have k : HasSum (fun a => if a ∈ t then G a else 0) (∑ a ∈ t, G a) := by
    have : HasSum (fun a => if a ∈ t then G a else 0) (∑ a ∈ t, if a ∈ t then G a else 0) :=
      hasSum_sum_of_ne_finset_zero fun a h => by rw [ite_eq_right h]
    rwa [Finset.sum_congr rfl fun a h => by rw [ite_eq_left h]] at this
  rw [← (sm.hasSum.sub k).tsum_eq]
  refine (tsum_of_norm_bounded (h.hasSum.div_const ρ) fun a => ?_).trans (div_le_div_of_nonneg_right hR r0.le)
  by_cases x : a ∈ t
  · rw [ite_eq_left x, sub_self, norm_zero]
    exact div_nonneg (mul_nonneg (zero_le_one.trans (u0 a)) (norm_nonneg _)) r0.le
  · rw [ite_eq_right x, sub_zero, le_div_iff₀ r0, mul_comm]
    exact mul_le_mul_of_nonneg_right (ht a x) (norm_nonneg _)
lemma tsum_lim {U : Filter ℕ} [U.NeBot] {u : ι → ℝ} (u0 : ∀ a, 1 ≤ u a) (uf : ∀ R, {a | u a ≤ R}.Finite)
    {F : ℕ → ι → ℂ} {f : ι → ℂ} (hp : ∀ a, Tendsto (fun n => F n a) U (𝓝 (f a))) {R : ℝ}
    (hs : ∀ n, Summable fun a => u a * ‖F n a‖) (hR : ∀ n, ∑' a, u a * ‖F n a‖ ≤ R) :
    Tendsto (fun n => ∑' a, F n a) U (𝓝 (∑' a, f a)) := by
  have nn : ∀ (G : ι → ℂ) a, 0 ≤ u a * ‖G a‖ := fun G a => mul_nonneg (zero_le_one.trans (u0 a)) (norm_nonneg _)
  have fb : ∀ t : Finset ι, ∑ a ∈ t, u a * ‖f a‖ ≤ R := fun t =>
    le_of_tendsto (tendsto_finsetSum t fun a _ => ((hp a).norm.const_mul (u a)))
      (Eventually.of_forall fun n => ((hs n).sum_le_tsum t fun a _ => nn _ a).trans (hR n))
  have fs : Summable fun a => u a * ‖f a‖ := summable_of_sum_le (nn f) fb
  have fR : ∑' a, u a * ‖f a‖ ≤ R := fs.tsum_le_of_sum_le fb
  have R0 : 0 ≤ R := (tsum_nonneg (nn f)).trans fR
  rw [Metric.tendsto_nhds]
  intro η h0
  let ρ := 3 * (R + 1) / η
  have r0 : 0 < ρ := by positivity
  let t := (uf ρ).toFinset
  have ht : ∀ a ∉ t, ρ ≤ u a := fun a h => by
    have : ¬ u a ≤ ρ := by simpa [t] using h
    exact (not_le.1 this).le
  have q : R / ρ < η / 3 := by
    rw [div_lt_iff₀ r0]; simp only [ρ]; field_simp; linarith
  have c := (tendsto_finsetSum t fun a _ => hp a)
  filter_upwards [(Metric.tendsto_nhds.1 c) (η / 3) (by positivity)] with n hn
  rw [dist_eq_norm] at hn ⊢
  have a1 := tail r0 ht u0 (hs n) (hR n)
  have a2 := tail r0 ht u0 fs fR
  have : ∑' a, F n a - ∑' a, f a = (∑' a, F n a - ∑ a ∈ t, F n a) + (∑ a ∈ t, F n a - ∑ a ∈ t, f a)
      - (∑' a, f a - ∑ a ∈ t, f a) := by ring
  rw [this]
  linarith [norm_sub_le ((∑' a, F n a - ∑ a ∈ t, F n a) + (∑ a ∈ t, F n a - ∑ a ∈ t, f a)) (∑' a, f a - ∑ a ∈ t, f a),
    norm_add_le (∑' a, F n a - ∑ a ∈ t, F n a) (∑ a ∈ t, F n a - ∑ a ∈ t, f a)]

def Kin (e : ι → ℝ) (φ : Fin N → ι → ℂ) : ℝ := ∑ i, ∑' a, e a * ‖φ i a‖ ^ 2
def Pot (s : ι) (φ : Fin N → ι → ℂ) : ℝ := ∑ i, 2 * (∑' a, conj (φ i a) * φ i (a + s)).re
lemma norm_one (h : Orth e φ) (i : Fin N) : ∑' a, ‖φ i a‖ ^ 2 = 1 := by
  have := (Complex.hasSum_re (sum_pair (h.1 i).1 (h.1 i).1).hasSum)
  rw [h.2 i i, ite_eq_left rfl, Complex.one_re] at this
  exact (hs_congr this fun a => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]).tsum_eq
lemma en_split (h : Orth e φ) : En e s ε φ = Kin e φ + ε * Pot s φ := by
  unfold En Kin Pot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ((h.1 i).2.hasSum.add (((Complex.hasSum_re (sum_pair (h.1 i).1 (sq_shift (h.1 i).1 s).summable).hasSum).mul_left 2).mul_left ε)).tsum_eq
lemma pot_bd (h : Orth e φ) : |Pot s φ| ≤ 2 * N := by
  unfold Pot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (?_ : _ ≤ (2:ℝ))).trans_eq (by simp [mul_comm]))
  have q := (h.1 i).1.hasSum
  have q' := sq_shift (h.1 i).1 s
  rw [norm_one h] at q'
  rw [(h.1 i).1.hasSum_iff.2 (norm_one h i) |>.tsum_eq] at q
  have := tsum_of_norm_bounded ((q.add q').div_const 2) fun a => mul_bd (φ i a) (φ i (a + s))
  rw [abs_mul, abs_two]
  linarith [(Complex.abs_re_le_norm (∑' a, conj (φ i a) * φ i (a + s)))]
/-- **Determinants of lowest energy exist**, at every strength of the potential. -/
theorem exists_gr (e0 : ∀ a, 0 ≤ e a) (ef : ∀ R, {a | e a ≤ R}.Finite) (s : ι) (S : Finset ι) (ε : ℝ) :
    ∃ φ : Fin S.card → ι → ℂ, Gr e s ε φ := by
  let N := S.card
  let A : Set ℝ := {x | ∃ φ : Fin N → ι → ℂ, Orth e φ ∧ En e s ε φ = x}
  have kin0 : ∀ φ : Fin N → ι → ℂ, 0 ≤ Kin e φ := fun φ =>
    Finset.sum_nonneg fun i _ => tsum_nonneg fun a => mul_nonneg (e0 a) (sq_nonneg _)
  have pb : ∀ φ : Fin N → ι → ℂ, Orth e φ → -(2 * N * |ε|) ≤ ε * Pot s φ := fun φ h => by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (pot_bd (s := s) h) (abs_nonneg ε)
    linarith
  have bb : BddBelow A := ⟨-(2 * N * |ε|), by
    rintro x ⟨φ, h, rfl⟩
    rw [en_split h]; linarith [kin0 φ, pb φ h]⟩
  have ne : A.Nonempty := by obtain ⟨φ, h, -⟩ := sphere e S; exact ⟨_, φ, h, rfl⟩
  set I := sInf A
  have sq : ∀ n : ℕ, ∃ φ : Fin N → ι → ℂ, Orth e φ ∧ En e s ε φ < I + 1 / (n + 1) := fun n => by
    obtain ⟨x, ⟨φ, h, rfl⟩, k⟩ := exists_lt_of_csInf_lt ne (show sInf A < I + 1 / ((n:ℝ) + 1) by
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith)
    exact ⟨φ, h, k⟩
  choose Φ o lt using sq
  have elim : Tendsto (fun n => En e s ε (Φ n)) atTop (𝓝 I) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add I
    rw [add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
      (fun n => csInf_le bb ⟨_, o n, rfl⟩) fun n => (lt n).le
  let R := I + 1 + 2 * N * |ε|
  have kR : ∀ n i, ∑' a, e a * ‖Φ n i a‖ ^ 2 ≤ R := fun n i => by
    have a := lt n
    rw [en_split (o n)] at a
    have b := pb _ (o n)
    have c : (1:ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have d : ∑' a, e a * ‖Φ n i a‖ ^ 2 ≤ Kin e (Φ n) :=
      Finset.single_le_sum (f := fun i => ∑' a, e a * ‖Φ n i a‖ ^ 2)
        (fun i _ => tsum_nonneg fun a => mul_nonneg (e0 a) (sq_nonneg _)) (Finset.mem_univ i)
    simp only [R]; linarith
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have UT : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have lm : ∀ i a, ∃ z, Tendsto (fun n => Φ n i a) U (𝓝 z) := fun i a => by
    have m : ∀ n, Φ n i a ∈ Metric.closedBall (0:ℂ) 1 := fun n => by
      rw [mem_closedBall_zero_iff]
      have := ((o n).1 i).1.le_tsum a fun _ _ => sq_nonneg _
      rw [norm_one (o n)] at this
      nlinarith [norm_nonneg (Φ n i a)]
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds (U.map fun n => Φ n i a)
      (le_principal_iff.2 (Filter.mem_map.2 (Eventually.of_forall m)))
    exact ⟨z, hz⟩
  choose φ hφ using lm
  have nl : ∀ i a, Tendsto (fun n => ‖Φ n i a‖ ^ 2) U (𝓝 (‖φ i a‖ ^ 2)) := fun i a => (hφ i a).norm.pow 2
  have ad : ∀ i, Adm e (φ i) := fun i =>
    ⟨summable_of_sum_le (c := 1) (fun _ => sq_nonneg _) fun t => le_of_tendsto (tendsto_finsetSum t fun a _ => nl i a)
      (Eventually.of_forall fun n => (((o n).1 i).1.sum_le_tsum t fun _ _ => sq_nonneg _).trans (norm_one (o n) i).le),
    summable_of_sum_le (c := R) (fun a => mul_nonneg (e0 a) (sq_nonneg _)) fun t =>
      le_of_tendsto (tendsto_finsetSum t fun a _ => (nl i a).const_mul (e a))
      (Eventually.of_forall fun n => (((o n).1 i).2.sum_le_tsum t fun a _ => mul_nonneg (e0 a) (sq_nonneg _)).trans (kR n i))⟩
  let u : ι → ℝ := fun a => √(1 + e a)
  have u0 : ∀ a, 1 ≤ u a := fun a => Real.one_le_sqrt.2 (by linarith [e0 a])
  have uf : ∀ R, {a | u a ≤ R}.Finite := fun R => (ef (R ^ 2)).subset fun a (h : √(1 + e a) ≤ R) => by
    have := Real.sq_sqrt (show 0 ≤ 1 + e a by linarith [e0 a])
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    show e a ≤ R ^ 2; linarith
  have pr : ∀ i j r, Tendsto (fun n => ∑' a, conj (Φ n i a) * Φ n j (a + r)) U (𝓝 (∑' a, conj (φ i a) * φ j (a + r))) := by
    intro i j r
    have dom : ∀ n a, u a * ‖conj (Φ n i a) * Φ n j (a + r)‖ ≤ (‖Φ n i a‖ ^ 2 + e a * ‖Φ n i a‖ ^ 2 + ‖Φ n j (a + r)‖ ^ 2) / 2 := by
      intro n a
      rw [norm_mul, RCLike.norm_conj]
      have := Real.sq_sqrt (show 0 ≤ 1 + e a by linarith [e0 a])
      show √(1 + e a) * _ ≤ _
      have k := sq_nonneg (√(1 + e a) * ‖Φ n i a‖ - ‖Φ n j (a + r)‖)
      have : (√(1 + e a) * ‖Φ n i a‖) ^ 2 = (1 + e a) * ‖Φ n i a‖ ^ 2 := by rw [mul_pow, this]
      nlinarith
    have q : ∀ n, HasSum _ _ := fun n => ((((o n).1 i).1.hasSum.add ((o n).1 i).2.hasSum).add (sq_shift ((o n).1 j).1 r)).div_const 2
    have sm : ∀ n, Summable fun a => u a * ‖conj (Φ n i a) * Φ n j (a + r)‖ := fun n =>
      Summable.of_nonneg_of_le (fun a => mul_nonneg (zero_le_one.trans (u0 a)) (norm_nonneg _)) (dom n) (q n).summable
    refine tsum_lim (R := (1 + R + 1) / 2) u0 uf
      (fun a => ((Complex.continuous_conj.tendsto _).comp (hφ i a)).mul (hφ j (a + r))) sm fun n => ?_
    refine (hasSum_le (dom n) (sm n).hasSum (q n)).trans ?_
    rw [norm_one (o n), norm_one (o n)]; linarith [kR n i]
  have oφ : Orth e φ := ⟨ad, fun i j => by
    have a := pr i j 0
    simp only [add_zero, (o _).2 i j] at a
    exact tendsto_nhds_unique tendsto_const_nhds a |>.symm⟩
  refine ⟨φ, oφ, fun φ' h' => le_trans ?_ (csInf_le bb ⟨φ', h', rfl⟩)⟩
  have pl : Tendsto (fun n => Pot s (Φ n)) U (𝓝 (Pot s φ)) :=
    tendsto_finsetSum _ fun i _ => ((Complex.continuous_re.tendsto _).comp (pr i i s)).const_mul 2
  have kl : Tendsto (fun n => Kin e (Φ n)) U (𝓝 (I - ε * Pot s φ)) :=
    ((elim.mono_left UT).sub (pl.const_mul ε)).congr fun n => by rw [en_split (o n)]; ring
  have kin : ∀ φ : Fin N → ι → ℂ, Orth e φ → HasSum (fun a => ∑ i, e a * ‖φ i a‖ ^ 2) (Kin e φ) := fun φ h =>
    hasSum_sum fun i _ => (h.1 i).2.hasSum
  have : Kin e φ ≤ I - ε * Pot s φ := by
    refine hasSum_le_of_sum_le (kin φ oφ) fun t => ?_
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum t fun a _ => tendsto_finsetSum _ fun i _ => (nl i a).const_mul (e a)) kl
      (Eventually.of_forall fun n => ?_)
    exact sum_le_hasSum t (fun a _ => Finset.sum_nonneg fun i _ => mul_nonneg (e0 a) (sq_nonneg _)) (kin _ (o n))
  rw [en_split oφ]; linarith
end R13.E13B.Orb
#print axioms R13.E13B.Orb.decay
#print axioms R13.E13B.Orb.exists_gr