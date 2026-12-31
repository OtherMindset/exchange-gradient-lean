import LongTable.P_my9kwrr2_gbc57d

/-!
Exchange gradient, the middle range of request E5-8': for `k ≤ Q ≤ 2-k` the density `TA + TB`
(formulas of my9k0svd-rbq8mb, transcribed in the imported files) is exactly
`-(Q²/(4k)) log((2+k)/(2-k))`, with no additive constant, and `TB = -1/2` there.
The range `Q < k` is not treated. That `TA + TB` is the density of the many-body integral is a
paper derivation and is not machine-checked.
-/

open intervalIntegral MeasureTheory Set Real

noncomputable section

set_option maxHeartbeats 800000

namespace R5.E5L.Mid

open R5.E5L.Sum

lemma kap_one {k x x' Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (h : x ∈ Icc (-(k / 2)) (k / 2))
    (h' : x' ∈ Icc (-(k / 2)) (k / 2)) (ne : x' ≠ x) (Q0 : k ≤ Q) (Q1 : Q ≤ 2 - k) :
    kap k x x' Q = 1 := by
  -- `R y + y` increases and `R y - y` decreases, and both run over `[1-k/2, 1+k/2]`
  set g := 1 - (k / 2) ^ 2 with hg
  have g0 : 0 < g := by rw [hg]; nlinarith
  have facts : ∀ y ∈ Icc (-(k / 2)) (k / 2),
      R k y ^ 2 = g + y ^ 2 ∧ |y| < R k y ∧ 1 - k / 2 ≤ R k y + y ∧ R k y + y ≤ 1 + k / 2 ∧
      1 - k / 2 ≤ R k y - y ∧ R k y - y ≤ 1 + k / 2 := by
    intro y hy
    have s2 : R k y ^ 2 = g + y ^ 2 := by
      unfold R; rw [sq_sqrt (by nlinarith [sq_nonneg y])]
    have s0 : 0 ≤ R k y := sqrt_nonneg _
    have ay : |y| < R k y := abs_lt_of_sq_lt_sq (by rw [s2]; linarith) s0
    obtain ⟨a, b⟩ := abs_lt.1 ay
    have up : R k y ≤ 1 := by
      have : y ^ 2 ≤ (k / 2) ^ 2 := by nlinarith [hy.1, hy.2]
      exact (abs_le_of_sq_le_sq' (by rw [s2, hg]; linarith) zero_le_one).2
    have pp : (R k y + y) * (R k y - y) = g := by
      have : (R k y + y) * (R k y - y) = R k y ^ 2 - y ^ 2 := by ring
      rw [this, s2]; ring
    have gg : g = (1 - k / 2) * (1 + k / 2) := by rw [hg]; ring
    have c1 : (0 : ℝ) < 1 - k / 2 := by linarith
    have up1 : R k y + y ≤ 1 + k / 2 := by linarith [hy.2]
    have up2 : R k y - y ≤ 1 + k / 2 := by linarith [hy.1]
    have lo1 : 1 - k / 2 ≤ R k y + y := by
      have p : (1 - k / 2) * (1 + k / 2) ≤ (R k y + y) * (1 + k / 2) := by
        rw [← gg, ← pp]; exact mul_le_mul_of_nonneg_left up2 (by linarith)
      exact le_of_mul_le_mul_right p (by linarith)
    have lo2 : 1 - k / 2 ≤ R k y - y := by
      have p : (1 - k / 2) * (1 + k / 2) ≤ (R k y - y) * (1 + k / 2) := by
        rw [← gg, ← pp, mul_comm (R k y + y)]
        exact mul_le_mul_of_nonneg_left up1 (by linarith)
      exact le_of_mul_le_mul_right p (by linarith)
    exact ⟨s2, ay, lo1, up1, lo2, up2⟩
  obtain ⟨_, _, a1, a2, a3, a4⟩ := facts x h
  obtain ⟨_, _, b1, b2, b3, b4⟩ := facts x' h'
  have d0 : 0 < |x - x'| := abs_pos.2 (sub_ne_zero.2 ne.symm)
  have key : R k x + |x - x'| - R k x' ≤ k ∧ R k x' + |x - x'| - R k x ≤ k
      ∧ 2 - k ≤ R k x + R k x' - |x - x'| := by
    rcases le_total x' x with o | o
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - x')]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [abs_of_nonpos (by linarith : x - x' ≤ 0)]
      exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨u1, u2, u3⟩ := key
  have mn : min (R k x + |x - x'|) (R k x' + Q) = R k x + |x - x'| := min_eq_left (by linarith)
  have mx : max (R k x - |x - x'|) |R k x' - Q| = R k x - |x - x'| :=
    max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩)
  unfold kap
  rw [mn, mx, show R k x + |x - x'| - (R k x - |x - x'|) = 2 * |x - x'| by ring,
    max_eq_right (by linarith), div_self (by linarith : (2 : ℝ) * |x - x'| ≠ 0)]

theorem TB_mid {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : k ≤ Q) (Q1 : Q ≤ 2 - k) :
    TB k Q = -(1 / 2) := by
  have cc : -(k / 2) ≤ k / 2 := by linarith
  have e : (∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), kap k x x' Q)
      = ∫ _x in (-(k / 2))..(k / 2), k := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le cc] at hx
    have i : (∫ x' in (-(k / 2))..(k / 2), kap k x x' Q)
        = ∫ _x' in (-(k / 2))..(k / 2), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [MeasureTheory.Measure.ae_ne volume x] with x' ne hx'
      rw [uIoc_of_le cc] at hx'
      exact kap_one k0 k1 hx ⟨hx'.1.le, hx'.2⟩ ne Q0 Q1
    rw [i, intervalIntegral.integral_const, smul_eq_mul]
    ring
  unfold TB
  rw [e, intervalIntegral.integral_const, smul_eq_mul]
  have := k0.ne'
  field_simp
  ring

lemma G_mid {k s Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (s0 : 1 - k ≤ s) (s1 : s ≤ 1 + k)
    (Q0 : k ≤ Q) (Q1 : Q ≤ 2 - k) : G s Q = (1 - (s - Q) ^ 2) / 4 := by
  have m : min 1 ((s + Q) ^ 2) = 1 := min_eq_left (by
    have : 1 ≤ s + Q := by linarith
    nlinarith)
  have d : (s - Q) ^ 2 ≤ 1 := by
    have : |s - Q| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [sq_abs (s - Q), abs_nonneg (s - Q)]
  unfold G
  rw [m, max_eq_right (by linarith)]
  ring

theorem TA_mid {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : k ≤ Q) (Q1 : Q ≤ 2 - k) :
    TA k Q = 1 / 2 - R5.E5L.Sum.ell k * Q ^ 2 / (4 * k) := by
  have ab : 1 - k ≤ 1 + k := by linarith
  have g1 : G 1 Q = (2 * Q - Q ^ 2) / 4 := by
    rw [G_mid k0 k1 (by linarith) (by linarith) Q0 Q1]; ring
  have l1 : log ((1 + k + 1) / (1 - k + 1)) = R5.E5L.Sum.ell k := by
    unfold R5.E5L.Sum.ell
    rw [show 1 + k + 1 = 2 + k by ring, show 1 - k + 1 = 2 - k by ring]
  have l2 : log (1 + k / 2) - log (1 - k / 2) = R5.E5L.Sum.ell k := by
    have a : (2 : ℝ) - k ≠ 0 := by linarith
    rw [← log_div (by linarith) (by linarith)]
    unfold R5.E5L.Sum.ell
    congr 1
    rw [show 1 - k / 2 = (2 - k) / 2 by ring, show 1 + k / 2 = (2 + k) / 2 by ring]
    field_simp
  -- the middle term
  have m : (∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
      = k ^ 2 - k * Q * R5.E5L.Sum.ell k := by
    have e : (∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
        = ∫ s in (1 - k)..(1 + k), (k / 2 - k * Q * (s + 1)⁻¹) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [MeasureTheory.Measure.ae_ne volume (1 : ℝ)] with s s1 hs
      rw [uIoc_of_le ab] at hs
      rw [G_mid k0 k1 hs.1.le hs.2 Q0 Q1, g1]
      have n1 : (1 : ℝ) - s ≠ 0 := sub_ne_zero.2 s1.symm
      have n2 : s + 1 ≠ 0 := by linarith [hs.1]
      rw [show 1 - s ^ 2 = (1 - s) * (s + 1) by ring]
      field_simp
      ring
    have i : IntervalIntegrable (fun s : ℝ => (s + 1)⁻¹) volume (1 - k) (1 + k) := by
      refine ContinuousOn.intervalIntegrable
        ((continuousOn_id.add continuousOn_const).inv₀ fun s hs => ?_)
      rw [uIcc_of_le ab] at hs
      show s + 1 ≠ 0
      linarith [hs.1]
    rw [e, intervalIntegral.integral_sub intervalIntegrable_const (i.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun x => x⁻¹),
      integral_inv_of_pos (by linarith) (by linarith), smul_eq_mul, l1]
    ring
  -- the two outer terms: divide the polynomial by `s + c`
  have side : ∀ a b c : ℝ, a ≤ b → 1 - k ≤ a → b ≤ 1 + k → (∀ s ∈ Icc a b, 0 < s + c) →
      (∫ s in a..b, G s Q / (s + c))
        = ((1 - (Q + c) ^ 2) * (log (b + c) - log (a + c)) + 2 * (Q + c) * (b - a)
            - ((b + c) ^ 2 - (a + c) ^ 2) / 2) / 4 := by
    intro a b c ab' la bu pos
    have e : (∫ s in a..b, G s Q / (s + c))
        = ∫ s in a..b, ((1 - (Q + c) ^ 2) * (s + c)⁻¹ + 2 * (Q + c) - (s + c)) / 4 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ab'] at hs
      have n : s + c ≠ 0 := (pos s hs).ne'
      rw [G_mid k0 k1 (la.trans hs.1) (hs.2.trans bu) Q0 Q1]
      field_simp
      ring
    have der : ∀ s ∈ uIcc a b, HasDerivAt (fun s => ((1 - (Q + c) ^ 2) * log (s + c)
          + 2 * (Q + c) * s - (s + c) ^ 2 / 2) / 4)
        (((1 - (Q + c) ^ 2) * (s + c)⁻¹ + 2 * (Q + c) - (s + c)) / 4) s := by
      intro s hs
      rw [uIcc_of_le ab'] at hs
      have n : s + c ≠ 0 := (pos s hs).ne'
      have l := (((hasDerivAt_id s).add_const c).log n).const_mul (1 - (Q + c) ^ 2)
      have q := (((hasDerivAt_id s).add_const c).pow 2).div_const 2
      refine (((l.add ((hasDerivAt_id s).const_mul (2 * (Q + c)))).sub q).div_const
        4).congr_deriv ?_
      simp only [id_eq]
      push_cast
      ring
    have int : IntervalIntegrable
        (fun s => ((1 - (Q + c) ^ 2) * (s + c)⁻¹ + 2 * (Q + c) - (s + c)) / 4) volume a b := by
      have i : ContinuousOn (fun s : ℝ => (s + c)⁻¹) (uIcc a b) := by
        refine (continuousOn_id.add continuousOn_const).inv₀ fun s hs => ?_
        rw [uIcc_of_le ab'] at hs
        exact (pos s hs).ne'
      exact ContinuousOn.intervalIntegrable ((((continuousOn_const.mul i).add continuousOn_const).sub
        (continuousOn_id.add continuousOn_const)).div_const 4)
    rw [e, integral_eq_sub_of_hasDerivAt der int]
    ring
  have lo := side (1 - k) 1 (k / 2) (by linarith) le_rfl (by linarith)
    (fun s hs => by linarith [hs.1])
  have hi := side 1 (1 + k) (-(k / 2)) (by linarith) (by linarith) le_rfl
    (fun s hs => by linarith [hs.1])
  simp only [← sub_eq_add_neg] at hi
  rw [show 1 - k + k / 2 = 1 - k / 2 by ring] at lo
  rw [show 1 + k - k / 2 = 1 + k / 2 by ring] at hi
  unfold TA
  rw [m, lo, hi, g1, ← l2]
  have := k0.ne'
  field_simp
  ring

/-- On `k ≤ Q ≤ 2-k` the density `TA + TB` is exactly quadratic, with no constant term. -/
theorem T_mid {k y : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (y0 : k ^ 2 ≤ y) (y1 : y ≤ (2 - k) ^ 2) :
    R5.E5L.Sum.T k y = -(R5.E5L.Sum.ell k * y / (4 * k)) := by
  have p : 0 ≤ y := (sq_nonneg k).trans y0
  have a : k ≤ √y := le_sqrt_of_sq_le y0
  have b : √y ≤ 2 - k := (sqrt_le_left (by linarith)).2 y1
  unfold R5.E5L.Sum.T
  rw [TA_mid k0 k1 a b, TB_mid k0 k1 a b, sq_sqrt p]
  ring

/-- The range is not empty. -/
theorem nonvacuous : ∃ k y : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ k ^ 2 ≤ y ∧ y ≤ (2 - k) ^ 2 :=
  ⟨1 / 2, 1, by norm_num, le_rfl, by norm_num, by norm_num⟩

end R5.E5L.Mid

#print axioms R5.E5L.Mid.TB_mid
#print axioms R5.E5L.Mid.TA_mid
#print axioms R5.E5L.Mid.T_mid