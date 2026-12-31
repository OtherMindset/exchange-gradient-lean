import LongTable.P_myb48uzb_vn3u81

/-!
Exchange-gradient table, item bare-integral. Estimate (D): the sum of `G` over the four sign
choices `(±z, ±x)` is nonnegative and at most `32/(3√3) (b-a)² z² x/√(ab)`, for `0 ≤ z ≤ x ≤ a/2`.
`G` is this table's transcription of the numerator in Eq. (7) of arXiv:1506.08342v2 with `L` from
Eqs. (9)-(10); definitions in post myb48uzb-vn3u81 (`lam`, `Lf`, `G`), written out here in `G_def'`.
Method: `u L(u)` has mixed derivative `d/du (u/R)` in the two `λ` variables and `u`.
Not here: any integral, and the derivation of Eq. (7).
-/

open Set Real

noncomputable section

namespace R12.E12A.Corner

/-- The definition of `G` written out, `s(u) = sqrt(u² + (p-q)² + 2(p+q)u)`. -/
theorem G_def' (a b z w : ℝ) :
    let p := (a + z) * (b - z)
    let q := (a + w) * (b - w)
    let s : ℝ → ℝ := fun u => sqrt (u ^ 2 + (p - q) ^ 2 + 2 * (p + q) * u)
    let L : ℝ → ℝ := fun u => (s u - (p + q) * (1 + 2 * log (2 * u)) - u) / 2
      + p * log (s u + q - p + u) + q * log (s u + p - q + u)
    G a b z w = (z + w) ^ 2 * L ((z + w) ^ 2) - (z - w) ^ 2 * L ((z - w) ^ 2) := rfl

/-- A function with derivative in `[0, M]` on `[p, q]` grows by at most `M (q - p)`. -/
lemma grow {f f' : ℝ → ℝ} {p q M : ℝ} (h : p ≤ q)
    (hd : ∀ t ∈ Icc p q, HasDerivAt f (f' t) t) (h0 : ∀ t ∈ Icc p q, 0 ≤ f' t)
    (hM : ∀ t ∈ Icc p q, f' t ≤ M) : 0 ≤ f q - f p ∧ f q - f p ≤ M * (q - p) := by
  rcases eq_or_lt_of_le h with e | h
  · subst e; simp
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => hd t (Ioo_subset_Icc_self ht)
  have t' := Ioo_subset_Icc_self ht
  have k : f q - f p = f' t * (q - p) := by
    rw [e]; field_simp [(sub_pos.2 h).ne']
  rw [k]
  exact ⟨mul_nonneg (h0 t t') (sub_pos.2 h).le,
    mul_le_mul_of_nonneg_right (hM t t') (sub_pos.2 h).le⟩

lemma Q_pos {l1 l2 u : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) (hu : 0 < u) : 0 < Q l1 l2 u :=
  sqrt_pos.2 (by positivity)

lemma Q_sq {l1 l2 u : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) (hu : 0 ≤ u) :
    Q l1 l2 u ^ 2 = u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u := sq_sqrt (by positivity)

/-- `d/dy (y²/R(y²)) = 2y ((l1-l2)² + (l1+l2) y²)/R³` lies in `[0, 4/(3√3 √c)]`. -/
lemma step_u {l1 l2 c y1 y2 : ℝ} (hc : 0 < c) (h1 : 0 < l1) (h2 : 0 < l2) (hS : c ≤ l1 + l2)
    (y0 : 0 ≤ y1) (hy : y1 ≤ y2) :
    0 ≤ y2 ^ 2 / Q l1 l2 (y2 ^ 2) - y1 ^ 2 / Q l1 l2 (y1 ^ 2) ∧
      y2 ^ 2 / Q l1 l2 (y2 ^ 2) - y1 ^ 2 / Q l1 l2 (y1 ^ 2)
        ≤ 4 / (3 * sqrt 3 * sqrt c) * (y2 - y1) := by
  have s3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have sc : sqrt c ^ 2 = c := sq_sqrt hc.le
  have p3 : 0 < sqrt 3 := sqrt_pos.2 (by norm_num)
  have pc : 0 < sqrt c := sqrt_pos.2 hc
  have key : ∀ y, 0 < y → HasDerivAt (fun y => y ^ 2 / Q l1 l2 (y ^ 2))
      (2 * y * ((l1 - l2) ^ 2 + (l1 + l2) * y ^ 2) / Q l1 l2 (y ^ 2) ^ 3) y ∧
      2 * y * ((l1 - l2) ^ 2 + (l1 + l2) * y ^ 2) / Q l1 l2 (y ^ 2) ^ 3
        ≤ 4 / (3 * sqrt 3 * sqrt c) := by
    intro y yp
    have u0 : 0 < y ^ 2 := by positivity
    have q0 := Q_pos h1 h2 u0
    have q2 := Q_sq h1 h2 u0.le
    constructor
    · have d2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      have dr : HasDerivAt (fun y : ℝ => (y ^ 2) ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * y ^ 2)
          (2 * y ^ 2 * (2 * y) + 2 * (l1 + l2) * (2 * y)) y := by
        have := ((d2.pow 2).add_const ((l1 - l2) ^ 2)).add (d2.const_mul (2 * (l1 + l2)))
        refine this.congr_deriv ?_
        simp
      have dQ : HasDerivAt (fun y : ℝ => Q l1 l2 (y ^ 2))
          ((2 * y ^ 2 * (2 * y) + 2 * (l1 + l2) * (2 * y)) / (2 * Q l1 l2 (y ^ 2))) y :=
        dr.sqrt (by positivity)
      refine (d2.div dQ q0.ne').congr_deriv ?_
      field_simp
      linear_combination q2
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      have A : 0 ≤ (l1 - l2) ^ 2 := sq_nonneg _
      generalize (l1 - l2) ^ 2 = D at A q2 ⊢
      obtain ⟨S, hSd⟩ : ∃ S, S = l1 + l2 := ⟨_, rfl⟩
      rw [← hSd] at hS q2 ⊢
      have S0 : 0 < S := hc.trans_le hS
      have low : D + 2 * S * y ^ 2 ≤ Q l1 l2 (y ^ 2) ^ 2 := by rw [q2]; nlinarith [sq_nonneg (y ^ 2)]
      have cub := pow_le_pow_left₀ (by positivity) low 3
      have am : 27 * (S * y ^ 2) * (D + S * y ^ 2) ^ 2 ≤ 4 * (D + 2 * S * y ^ 2) ^ 3 := by
        have : 4 * (D + 2 * S * y ^ 2) ^ 3 - 27 * (S * y ^ 2) * (D + S * y ^ 2) ^ 2
            = (D - S * y ^ 2) ^ 2 * (4 * D + 5 * (S * y ^ 2)) := by ring
        have : 0 ≤ (D - S * y ^ 2) ^ 2 * (4 * D + 5 * (S * y ^ 2)) := by positivity
        linarith
      have cS : 27 * (c * y ^ 2) * (D + S * y ^ 2) ^ 2 ≤ 27 * (S * y ^ 2) * (D + S * y ^ 2) ^ 2 := by
        gcongr
      have e1 : (2 * y * (D + S * y ^ 2) * (3 * sqrt 3 * sqrt c)) ^ 2
          = 4 * (27 * (c * y ^ 2) * (D + S * y ^ 2) ^ 2) := by
        rw [mul_pow, mul_pow (3 * sqrt 3), mul_pow 3, s3, sc]; ring
      have e2 : (4 * Q l1 l2 (y ^ 2) ^ 3) ^ 2 = 16 * (Q l1 l2 (y ^ 2) ^ 2) ^ 3 := by ring
      rw [e1, e2]; linarith
  have m0 : 0 ≤ 4 / (3 * sqrt 3 * sqrt c) := by positivity
  have pos : ∀ y, 0 < y → 0 ≤ 2 * y * ((l1 - l2) ^ 2 + (l1 + l2) * y ^ 2) / Q l1 l2 (y ^ 2) ^ 3 :=
    fun y yp => div_nonneg (by positivity) (pow_nonneg (sqrt_nonneg _) 3)
  rcases eq_or_lt_of_le y0 with e | yp
  · -- `y1 = 0`: `y²/R ≤ y/√(2c)`
    subst e
    rcases eq_or_lt_of_le hy with e | y2p
    · subst e; simp
    have u0 : 0 < y2 ^ 2 := by positivity
    have q0 := Q_pos h1 h2 u0
    have q2 := Q_sq h1 h2 u0.le
    have z0 : (0 : ℝ) ^ 2 / Q l1 l2 (0 ^ 2) = 0 := by simp
    rw [z0, sub_zero, sub_zero]
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ q0 (by positivity)]
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    have e1 : (y2 ^ 2 * (3 * sqrt 3 * sqrt c)) ^ 2 = 27 * c * y2 ^ 4 := by
      rw [mul_pow, mul_pow (3 * sqrt 3), mul_pow 3, s3, sc]; ring
    have e2 : (4 * y2 * Q l1 l2 (y2 ^ 2)) ^ 2 = 16 * y2 ^ 2 * Q l1 l2 (y2 ^ 2) ^ 2 := by ring
    rw [e1, e2, q2]
    have t1 : c * y2 ^ 4 ≤ (l1 + l2) * y2 ^ 4 := by gcongr
    have t2 : 0 ≤ 16 * y2 ^ 2 * ((y2 ^ 2) ^ 2 + (l1 - l2) ^ 2) := by positivity
    have t3 : 0 ≤ (l1 + l2) * y2 ^ 4 := by positivity
    nlinarith
  · exact grow (f := fun y => y ^ 2 / Q l1 l2 (y ^ 2)) hy (fun t ht => (key t (yp.trans_le ht.1)).1)
      (fun t ht => pos t (yp.trans_le ht.1)) fun t ht => (key t (yp.trans_le ht.1)).2

/-- `u dL/dλ'`. -/
def psi (l1 l2 u : ℝ) : ℝ := u * (log (Q l1 l2 u + l1 - l2 + u) - log (2 * u))

lemma dpsi {l1 l2 u : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) (hu : 0 ≤ u) :
    HasDerivAt (fun x => psi x l2 u) (u / Q l1 l2 u) l1 := by
  rcases eq_or_lt_of_le hu with e | hu
  · subst e; simpa [psi] using hasDerivAt_const l1 (0 : ℝ)
  have q0 := Q_pos h1 h2 hu
  have q2 := Q_sq h1 h2 hu.le
  have B0 : 0 < Q l1 l2 u + l1 - l2 + u := (E2Res.logs_pos h1 h2.le hu).2
  have dr : HasDerivAt (fun x => u ^ 2 + (x - l2) ^ 2 + 2 * (x + l2) * u)
      (2 * (l1 - l2) + 2 * u) l1 := by
    have p := (((hasDerivAt_id l1).sub_const l2).pow 2).const_add (u ^ 2)
    have q := (((hasDerivAt_id l1).add_const l2).const_mul 2).mul_const u
    refine (p.add q).congr_deriv ?_
    simp
  have dQ : HasDerivAt (fun x => Q x l2 u) ((2 * (l1 - l2) + 2 * u) / (2 * Q l1 l2 u)) l1 :=
    dr.sqrt (by positivity)
  have dB := ((dQ.add (hasDerivAt_id l1)).sub_const l2).add_const u
  refine (((dB.log B0.ne').sub_const (log (2 * u))).const_mul u).congr_deriv ?_
  simp only [id_eq, Pi.add_apply]
  field_simp
  ring

lemma dF {l1 l2 u : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) (hu : 0 ≤ u) :
    HasDerivAt (fun y => u * Lf l1 y u) (psi l1 l2 u) l2 := by
  rcases eq_or_lt_of_le hu with e | hu
  · subst e; simpa [psi] using hasDerivAt_const l2 (0 : ℝ)
  refine HasDerivAt.const_mul u ?_
  have q0 := Q_pos h1 h2 hu
  have q2 := Q_sq h1 h2 hu.le
  obtain ⟨A0, B0⟩ := E2Res.logs_pos h1 h2.le hu
  change 0 < Q l1 l2 u + l2 - l1 + u at A0
  change 0 < Q l1 l2 u + l1 - l2 + u at B0
  have dr : HasDerivAt (fun y => u ^ 2 + (l1 - y) ^ 2 + 2 * (l1 + y) * u)
      (-(2 * (l1 - l2)) + 2 * u) l2 := by
    have p := (((hasDerivAt_id l2).const_sub l1).pow 2).const_add (u ^ 2)
    have q := (((hasDerivAt_id l2).const_add l1).const_mul 2).mul_const u
    refine (p.add q).congr_deriv ?_
    simp
  have dQ : HasDerivAt (fun y => Q l1 y u)
      ((-(2 * (l1 - l2)) + 2 * u) / (2 * Q l1 l2 u)) l2 := dr.sqrt (by positivity)
  have dA := ((dQ.add (hasDerivAt_id l2)).sub_const l1).add_const u
  have dB := ((dQ.add_const l1).sub (hasDerivAt_id l2)).add_const u
  have ds := ((hasDerivAt_id l2).const_add l1).mul_const (1 + 2 * log (2 * u))
  have main := ((((dQ.sub ds).sub_const u).div_const 2).add
    ((dA.log A0.ne').const_mul l1)).add ((hasDerivAt_id l2).mul (dB.log B0.ne'))
  refine main.congr_deriv ?_
  simp only [id_eq, one_mul, Pi.add_apply, Pi.sub_apply]
  have c1 : ((-(2 * (l1 - l2)) + 2 * u) / (2 * Q l1 l2 u) + 1) / (Q l1 l2 u + l2 - l1 + u)
      = 1 / Q l1 l2 u := by
    rw [div_eq_div_iff A0.ne' q0.ne']; field_simp; ring
  have c2 : ((-(2 * (l1 - l2)) + 2 * u) / (2 * Q l1 l2 u) - 1) / (Q l1 l2 u + l1 - l2 + u)
      = (Q l1 l2 u - u - l1 - l2) / (2 * l2 * Q l1 l2 u) + 1 / (2 * l2) * 0 - 0 := by
    rw [mul_zero, add_zero, sub_zero, div_eq_div_iff B0.ne' (by positivity)]
    field_simp
    linear_combination (-1 : ℝ) * q2
  rw [c1, c2]
  field_simp
  ring

/-- **Estimate (D).** -/
theorem four_sum {a b z x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hz : 0 ≤ z)
    (hzx : z ≤ x) (hx : x ≤ a / 2) :
    0 ≤ G a b z x + G a b z (-x) + G a b (-z) x + G a b (-z) (-x) ∧
      G a b z x + G a b z (-x) + G a b (-z) x + G a b (-z) (-x)
        ≤ 32 / (3 * sqrt 3) * (b - a) ^ 2 * z ^ 2 * x / sqrt (a * b) := by
  have hb : 0 < b := ha.trans_le hab
  have c0 : 0 < a * b := mul_pos ha hb
  have x0 : 0 ≤ x := hz.trans hzx
  have low : ∀ y, 0 ≤ y → y ≤ a / 2 → a * b / 2 ≤ lam a b (-y) ∧ lam a b (-y) ≤ lam a b y ∧
      lam a b y - lam a b (-y) = 2 * (b - a) * y := by
    intro y y0 ya
    unfold lam
    refine ⟨by nlinarith, by nlinarith [mul_nonneg (sub_nonneg.2 hab) y0], by ring⟩
  obtain ⟨X1, X2, X3⟩ := low z hz (hzx.trans hx)
  obtain ⟨Y1, Y2, Y3⟩ := low x x0 hx
  set X := lam a b z
  set X' := lam a b (-z)
  set Y := lam a b x
  set Y' := lam a b (-x)
  set m := 4 / (3 * sqrt 3 * sqrt (a * b)) * (2 * z) with hm
  have sx : ∀ q ∈ Icc Y' Y,
      0 ≤ (psi X q ((x + z) ^ 2) - psi X q ((x - z) ^ 2))
          - (psi X' q ((x + z) ^ 2) - psi X' q ((x - z) ^ 2)) ∧
      (psi X q ((x + z) ^ 2) - psi X q ((x - z) ^ 2))
          - (psi X' q ((x + z) ^ 2) - psi X' q ((x - z) ^ 2)) ≤ m * (X - X') := by
    intro q hq
    have q0 : 0 < q := by linarith [hq.1]
    have st : ∀ p ∈ Icc X' X, _ := fun p hp => step_u (l1 := p) (l2 := q) c0
      (by linarith [hp.1]) q0 (by linarith [hp.1, hq.1]) (sub_nonneg.2 hzx)
      (by linarith : x - z ≤ x + z)
    refine grow (f := fun p => psi p q ((x + z) ^ 2) - psi p q ((x - z) ^ 2)) X2
      (fun p hp => (dpsi (by linarith [hp.1]) q0 (sq_nonneg _)).sub
        (dpsi (by linarith [hp.1]) q0 (sq_nonneg _))) (fun p hp => (st p hp).1) fun p hp => ?_
    refine (st p hp).2.trans (le_of_eq ?_)
    rw [hm]; ring
  have X0 : 0 < X' := by linarith
  have fin := grow (f := fun q => ((x + z) ^ 2 * Lf X q ((x + z) ^ 2)
        - (x - z) ^ 2 * Lf X q ((x - z) ^ 2))
      - ((x + z) ^ 2 * Lf X' q ((x + z) ^ 2) - (x - z) ^ 2 * Lf X' q ((x - z) ^ 2))) Y2
    (fun q hq => (((dF (X0.trans_le X2) (by linarith [hq.1]) (sq_nonneg _)).sub
        (dF (X0.trans_le X2) (by linarith [hq.1]) (sq_nonneg _))).sub
      ((dF X0 (by linarith [hq.1]) (sq_nonneg _)).sub
        (dF X0 (by linarith [hq.1]) (sq_nonneg _)))))
    (fun q hq => (sx q hq).1) fun q hq => (sx q hq).2
  have e : G a b z x + G a b z (-x) + G a b (-z) x + G a b (-z) (-x)
      = (((x + z) ^ 2 * Lf X Y ((x + z) ^ 2) - (x - z) ^ 2 * Lf X Y ((x - z) ^ 2))
        - ((x + z) ^ 2 * Lf X' Y ((x + z) ^ 2) - (x - z) ^ 2 * Lf X' Y ((x - z) ^ 2)))
        - (((x + z) ^ 2 * Lf X Y' ((x + z) ^ 2) - (x - z) ^ 2 * Lf X Y' ((x - z) ^ 2))
        - ((x + z) ^ 2 * Lf X' Y' ((x + z) ^ 2) - (x - z) ^ 2 * Lf X' Y' ((x - z) ^ 2))) := by
    unfold G
    rw [show (z + x) ^ 2 = (x + z) ^ 2 by ring, show (z - x) ^ 2 = (x - z) ^ 2 by ring,
      show (z + -x) ^ 2 = (x - z) ^ 2 by ring, show (z - -x) ^ 2 = (x + z) ^ 2 by ring,
      show (-z + x) ^ 2 = (x - z) ^ 2 by ring, show (-z - x) ^ 2 = (x + z) ^ 2 by ring,
      show (-z + -x) ^ 2 = (x + z) ^ 2 by ring, show (-z - -x) ^ 2 = (x - z) ^ 2 by ring]
    ring
  rw [e]
  refine ⟨fin.1, fin.2.trans (le_of_eq ?_)⟩
  rw [X3, Y3, hm]
  have p3 : 0 < sqrt 3 := sqrt_pos.2 (by norm_num)
  have pc : 0 < sqrt (a * b) := sqrt_pos.2 c0
  field_simp
  ring

/-- Estimate (D) with the constant `16`. -/
theorem four_sum_16 {a b z x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hz : 0 ≤ z)
    (hzx : z ≤ x) (hx : x ≤ a / 2) :
    G a b z x + G a b z (-x) + G a b (-z) x + G a b (-z) (-x)
      ≤ 16 * (b - a) ^ 2 * z ^ 2 * x / sqrt (a * b) := by
  refine (four_sum ha hab hz hzx hx).2.trans ?_
  have s3 : 1 ≤ sqrt 3 := one_le_sqrt.2 (by norm_num)
  have : 32 / (3 * sqrt 3) ≤ 16 := by rw [div_le_iff₀ (by positivity)]; linarith
  have x0 : 0 ≤ x := hz.trans hzx
  gcongr

/-! ### Witnesses -/

theorem four_sum_nonvacuous : ∃ (a b z x : ℝ), 0 < a ∧ a ≤ b ∧ 0 ≤ z ∧ z ≤ x ∧
    x ≤ a / 2 :=
  ⟨1 / 2, 3 / 2, 1 / 8, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- `k = 0` (`a = b = 1`): the four-term sum is exactly `0`. -/
theorem four_sum_instance : G 1 1 (1 / 4) (1 / 2) + G 1 1 (1 / 4) (-(1 / 2))
    + G 1 1 (-(1 / 4)) (1 / 2) + G 1 1 (-(1 / 4)) (-(1 / 2)) = 0 := by
  have h := four_sum (a := 1) (b := 1) (z := 1 / 4) (x := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine le_antisymm (h.2.trans (le_of_eq ?_)) h.1
  simp

/-- `k = 1`, `z = 1/8`, `x = 1/4`. -/
theorem four_sum_16_instance : G (1 / 2) (3 / 2) (1 / 8) (1 / 4)
    + G (1 / 2) (3 / 2) (1 / 8) (-(1 / 4)) + G (1 / 2) (3 / 2) (-(1 / 8)) (1 / 4)
    + G (1 / 2) (3 / 2) (-(1 / 8)) (-(1 / 4)) ≤ 1 / 16 / sqrt (3 / 4) := by
  have h := four_sum_16 (a := 1 / 2) (b := 3 / 2) (z := 1 / 8) (x := 1 / 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end R12.E12A.Corner

#print axioms R12.E12A.Corner.four_sum
#print axioms R12.E12A.Corner.four_sum_16