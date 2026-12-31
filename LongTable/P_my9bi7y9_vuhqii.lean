import LongTable.P_my9bd8z4_huf7wz

/-!
Exchange gradient: E4A-1 and E4A-3 for formula (a) of my980c68-cvzcb9. That this formula is the
density of the many-body integral is a paper derivation, not machine-checked.
-/

open intervalIntegral MeasureTheory Set Real

noncomputable section

set_option maxHeartbeats 1600000

namespace R4.E4L.Density

/-- **E4A-1.** -/
theorem P_bound {k q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (q0 : 0 < q) (qk : q < k) :
    |P k q + k / 24 * (1 + 9 * (q / k) ^ 2 - 4 * (q / k) ^ 3)| ≤ k ^ 3 / 12 := by
  set u := k ^ 2 with hu
  set t := q / k with ht
  set x := 1 - t with hx
  set D := 4 - u + u * t * x with hD
  set e := D - u * t with he
  have u0 : 0 < u := by positivity
  have u1 : u ≤ 1 / 4 := by rw [hu]; nlinarith
  have t0 : 0 < t := div_pos q0 k0
  have t1 : t < 1 := (div_lt_one k0).2 qk
  have qt : q = k * t := by rw [ht]; field_simp
  have x0 : 0 < x := by rw [hx]; linarith
  have x1 : x < 1 := by rw [hx]; linarith
  have cu : 15 / 4 ≤ 4 - u := by linarith
  have c0 : 0 < 4 - u := by linarith
  have ut0 : 0 ≤ u * t := by positivity
  have cD : 4 - u ≤ D := by rw [hD]; have : 0 ≤ u * t * x := by positivity
                            linarith
  have D0 : 0 < D := by linarith
  have eD : e ≤ D := by rw [he]; linarith
  have e0 : 0 < e := by
    have : u * t ≤ u := mul_le_of_le_one_right u0.le t1.le
    rw [he]; linarith
  have E : 4 - k ^ 2 - q ^ 2 = e := by rw [he, hD, hx, hu, qt]; ring
  have Dq : e + k * q = D := by rw [he, hu, qt]; ring
  set X := 4 * u * t * x / (4 - u) with hX
  set ρ := k * x / D with hρ
  have X0 : 0 ≤ X := div_nonneg (by positivity) c0.le
  have XE : 4 * q * (k - q) / (4 - k ^ 2) = X := by rw [hX, hx, hu, qt]; ring
  have kq : k - q = k * x := by rw [hx, qt]; ring
  have VE : √e * (k - q) / D = √e * ρ := by rw [hρ, kq]; ring
  have ρ0 : 0 ≤ ρ := div_nonneg (by positivity) D0.le
  have se : √e ^ 2 = e := sq_sqrt e0.le
  have v0 : 0 ≤ √e * ρ := mul_nonneg (sqrt_nonneg _) ρ0
  set c1 := (4 - u + 2 * u * t) / (16 * u * k * t) with hc1
  set c2 := √e / (2 * u) with hc2
  have c10 : 0 ≤ c1 := div_nonneg (by linarith) (by positivity)
  have c20 : 0 ≤ c2 := div_nonneg (sqrt_nonneg _) (by positivity)
  have PE : P k q = -(k * x) / (4 * u) - c1 * log (1 + X) + c2 * arctan (√e * ρ)
      - t / 4 * ell q := by
    unfold P
    rw [E, Dq, XE, VE, hc1, hc2]
    have a : -(k - q) / (4 * k ^ 2) = -(k * x) / (4 * u) := by rw [kq, hu]
    have b : (4 - k ^ 2 + 2 * k * q) / (16 * k ^ 2 * q) = (4 - u + 2 * u * t) / (16 * u * k * t) := by
      rw [hu, qt]; ring
    have c : √e / (2 * k ^ 2) = √e / (2 * u) := by rw [hu]
    have d : q / (4 * k) = t / 4 := by rw [ht]; ring
    rw [a, b, c, d]
  set Mn := -(k * x) / (4 * u) - c1 * (X - X ^ 2 / 2) + c2 * (√e * ρ - (√e * ρ) ^ 3 / 3)
    - t / 4 * q with hMn
  have c2v : c2 * (√e * ρ - (√e * ρ) ^ 3 / 3) = e * ρ / (2 * u) - e ^ 2 * ρ ^ 3 / (6 * u) := by
    have a : √e * (√e * ρ) = e * ρ := by rw [← mul_assoc, ← sq, se]
    have b : √e * (√e * ρ) ^ 3 = e ^ 2 * ρ ^ 3 := by
      have : √e * (√e * ρ) ^ 3 = (√e ^ 2) ^ 2 * ρ ^ 3 := by ring
      rw [this, se]
    have : c2 * (√e * ρ - (√e * ρ) ^ 3 / 3)
        = √e * (√e * ρ) / (2 * u) - √e * (√e * ρ) ^ 3 / (6 * u) := by rw [hc2]; ring
    rw [this, a, b]
  have Me : Mn + k / 24 * (1 + 9 * t ^ 2 - 4 * t ^ 3)
      = k * (-(t * x) / (2 * D) - t * x / (2 * (4 - u))
        + (4 - u + 2 * u * t) * t * x ^ 2 / (2 * (4 - u) ^ 2)
        - x ^ 3 * e ^ 2 / (6 * D ^ 3) - t ^ 2 / 4 + (1 + 9 * t ^ 2 - 4 * t ^ 3) / 24) := by
    have eρ : e * ρ / (2 * u) - k * x / (4 * u) - c1 * X
        = -(k * (t * x)) / (2 * D) - k * (t * x) / (2 * (4 - u)) := by
      have ee : e = 4 - u + u * t * x - u * t := by rw [he, hD]
      rw [hc1, hX, hρ, ee]
      have a := u0.ne'; have b := k0.ne'; have c := t0.ne'; have d := c0.ne'
      have f : 4 - u + u * t * x ≠ 0 := by rw [← hD]; exact D0.ne'
      rw [show D = 4 - u + u * t * x from hD, hx]
      rw [hx] at f
      field_simp
      ring
    have c1X : c1 * (X ^ 2 / 2) = k * ((4 - u + 2 * u * t) * t * x ^ 2 / (2 * (4 - u) ^ 2)) := by
      rw [hc1, hX]
      have a := u0.ne'; have b := k0.ne'; have c := t0.ne'; have d := c0.ne'
      field_simp
      rw [hu]
      ring
    have r3 : e ^ 2 * ρ ^ 3 / (6 * u) = k * (x ^ 3 * e ^ 2 / (6 * D ^ 3)) := by
      rw [hρ]
      have a := u0.ne'
      have b := D0.ne'
      field_simp
      rw [hu]
    have tq : t / 4 * q = k * (t ^ 2 / 4) := by rw [qt]; ring
    rw [hMn, c2v, tq]
    linear_combination eρ + c1X - r3
  have mb := main_bound u0 u1 t0 t1 hx hD he
  have Mb : |Mn + k / 24 * (1 + 9 * t ^ 2 - 4 * t ^ 3)|
      ≤ k * (u * (1 / 60 + 4 / 810 + 1 / 225 + 1 / 42)) := by
    rw [Me, abs_mul, abs_of_pos k0]
    exact mul_le_mul_of_nonneg_left mb k0.le
  have ku : k * u = k ^ 3 := by rw [hu]; ring
  have R1 : 0 ≤ c1 * (log (1 + X) - (X - X ^ 2 / 2))
      ∧ c1 * (log (1 + X) - (X - X ^ 2 / 2)) ≤ k ^ 3 * (1 / 250) := by
    obtain ⟨l1, l2⟩ := log_bounds X0
    refine ⟨mul_nonneg c10 (by linarith), ?_⟩
    refine (mul_le_mul_of_nonneg_left (show log (1 + X) - (X - X ^ 2 / 2) ≤ X ^ 3 / 3 by linarith)
      c10).trans ?_
    have id1 : c1 * (X ^ 3 / 3)
        = k ^ 3 * (4 * (4 - u + 2 * u * t) / (3 * (4 - u) ^ 3) * (t ^ 2 * x ^ 3)) := by
      rw [hc1, hX]
      have a := u0.ne'; have b := k0.ne'; have c := t0.ne'; have d := c0.ne'
      field_simp
      rw [hu]
      ring
    rw [id1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 4 * (4 - u + 2 * u * t) / (3 * (4 - u) ^ 3) ≤ 11 / 100 := by
      have ut1 : u * t ≤ u := mul_le_of_le_one_right u0.le t1.le
      have c3 : (15 / 4 : ℝ) ^ 3 ≤ (4 - u) ^ 3 := pow_le_pow_left₀ (by norm_num) cu 3
      have n : (15 / 4 : ℝ) ^ 3 = 3375 / 64 := by norm_num
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h2 : t ^ 2 * x ^ 3 ≤ 1 / 28 := by
      have : t ^ 2 * (1 - t) ^ 3 ≤ 1 / 28 := by
        have q0 : 0 ≤ t ^ 3 - 11 / 5 * t ^ 2 + 27 / 25 * t + 27 / 125 := by
          have := mul_nonneg t0.le (sq_nonneg (t - 11 / 10))
          linarith [show t ^ 3 - 11 / 5 * t ^ 2 + 27 / 25 * t + 27 / 125
            = t * (t - 11 / 10) ^ 2 + (27 / 125 - 13 / 100 * t) by ring]
        have := mul_nonneg (sq_nonneg (t - 2 / 5)) q0
        linarith [show (t - 2 / 5) ^ 2 * (t ^ 3 - 11 / 5 * t ^ 2 + 27 / 25 * t + 27 / 125)
          = 108 / 3125 - t ^ 2 * (1 - t) ^ 3 by ring]
      rwa [hx]
    have h3 : 0 ≤ t ^ 2 * x ^ 3 := by positivity
    have := mul_le_mul h1 h2 h3 (by norm_num : (0 : ℝ) ≤ 11 / 100)
    exact this.trans (by norm_num)
  have R2 : 0 ≤ c2 * (arctan (√e * ρ) - (√e * ρ - (√e * ρ) ^ 3 / 3))
      ∧ c2 * (arctan (√e * ρ) - (√e * ρ - (√e * ρ) ^ 3 / 3)) ≤ k ^ 3 * (1 / 140) := by
    obtain ⟨l1, l2⟩ := arctan_bounds v0
    refine ⟨mul_nonneg c20 (by linarith), ?_⟩
    refine (mul_le_mul_of_nonneg_left (show arctan (√e * ρ) - (√e * ρ - (√e * ρ) ^ 3 / 3)
      ≤ (√e * ρ) ^ 5 / 5 by linarith) c20).trans ?_
    have id2 : c2 * ((√e * ρ) ^ 5 / 5) = k ^ 3 * (x ^ 5 * (e ^ 3 / D ^ 3) * (1 / (10 * D ^ 2))) := by
      have : c2 * ((√e * ρ) ^ 5 / 5) = (√e ^ 2) ^ 3 * ρ ^ 5 / (10 * u) := by rw [hc2]; ring
      rw [this, se, hρ]
      have a := u0.ne'
      have b := D0.ne'
      field_simp
      rw [hu]
    rw [id2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : x ^ 5 * (e ^ 3 / D ^ 3) ≤ 1 := by
      have a : e ^ 3 / D ^ 3 ≤ 1 :=
        (div_le_one (by positivity)).2 (pow_le_pow_left₀ e0.le eD 3)
      have b : x ^ 5 ≤ 1 := pow_le_one₀ x0.le x1.le
      exact (mul_le_mul b a (by positivity) zero_le_one).trans (one_mul 1).le
    have h2 : 1 / (10 * D ^ 2) ≤ 1 / 140 := by
      have : 14 ≤ D ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact (mul_le_of_le_one_left (by positivity) h1).trans h2
  have R3 : 0 ≤ t / 4 * (ell q - q) ∧ t / 4 * (ell q - q) ≤ k ^ 3 * (1 / 45) := by
    obtain ⟨l1, l2⟩ := ell_bounds q0.le (qk.le.trans k1)
    refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
    refine (mul_le_mul_of_nonneg_left (show ell q - q ≤ 4 / 45 * q ^ 3 by linarith)
      (show 0 ≤ t / 4 by linarith)).trans ?_
    have id3 : t / 4 * (4 / 45 * q ^ 3) = k ^ 3 * (t ^ 4 * (1 / 45)) := by rw [qt]; ring
    rw [id3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ t0.le t1.le)
  have split : P k q = Mn - c1 * (log (1 + X) - (X - X ^ 2 / 2))
      + c2 * (arctan (√e * ρ) - (√e * ρ - (√e * ρ) ^ 3 / 3)) - t / 4 * (ell q - q) := by
    rw [PE, hMn]; ring
  have k3 : 0 < k ^ 3 := by positivity
  have mm : k * (u * (1 / 60 + 4 / 810 + 1 / 225 + 1 / 42))
      = k ^ 3 * (1 / 60 + 4 / 810 + 1 / 225 + 1 / 42) := by rw [← ku]; ring
  rw [mm] at Mb
  have m := abs_le.1 Mb
  rw [split, abs_le]
  constructor <;> linarith [m.1, m.2, R1.1, R1.2, R2.1, R2.2, R3.1, R3.2]

/-- The leading profile of `T + q²/4` at `√y = Q ≤ k`. -/
def lead (k Q : ℝ) : ℝ := -(k ^ 2 / 12) * (Q / k) * (1 - Q / k) ^ 3

lemma P_int {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 ≤ Q) (Qk : Q ≤ k) :
    IntervalIntegrable (fun q => 2 * P k q) volume 0 Q := by
  have bd : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 Q := intervalIntegrable_const
  refine bd.mono_fun' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold P ell
    fun_prop
  · rw [uIoc_of_le Q0]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume k] with q qk hq
    have q0 := hq.1
    have q1 : q < k := lt_of_le_of_ne (hq.2.trans Qk) qk
    have h := abs_le.1 (P_bound k0 k1 q0 q1)
    set t := q / k with ht
    have t0 : 0 ≤ t := div_nonneg q0.le k0.le
    have t1 : t ≤ 1 := (div_le_one k0).2 q1.le
    have t2 : t ^ 2 ≤ 1 := pow_le_one₀ t0 t1
    have t3 : t ^ 3 ≤ 1 := pow_le_one₀ t0 t1
    have t30 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one t0 t1 (by norm_num)
    have s0 : 0 ≤ 1 + 9 * t ^ 2 - 4 * t ^ 3 := by nlinarith [sq_nonneg t]
    have s1 : 1 + 9 * t ^ 2 - 4 * t ^ 3 ≤ 6 := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 t1))
        (show 0 ≤ 4 * t + 3 / 2 by linarith), mul_nonneg t0 (sub_nonneg.2 t1)]
    have p0 : 0 ≤ k / 24 * (1 + 9 * t ^ 2 - 4 * t ^ 3) := mul_nonneg (by positivity) s0
    have p1 : k / 24 * (1 + 9 * t ^ 2 - 4 * t ^ 3) ≤ 1 / 48 * 6 :=
      mul_le_mul (by linarith) s1 s0 (by norm_num)
    have k3 : k ^ 3 ≤ 1 := pow_le_one₀ k0.le (by linarith)
    have : |P k q| ≤ 1 := abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    linarith

/-- **E4A-3.** -/
theorem T_low {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 ≤ Q) (Qk : Q ≤ k) :
    |(∫ q in (0 : ℝ)..Q, 2 * P k q) + Q ^ 2 / 4 - lead k Q| ≤ k ^ 3 * Q / 6 := by
  set d := fun q : ℝ => -(k / 12) * (1 - 6 * (q / k) + 9 * (q / k) ^ 2 - 4 * (q / k) ^ 3) with hd
  have der : ∀ q : ℝ, HasDerivAt (fun q => lead k q - q ^ 2 / 4) (d q - q / 2) q := by
    intro q
    have a := (hasDerivAt_id q).div_const k
    have b := (a.const_mul (-(k ^ 2 / 12))).mul ((a.const_sub 1).pow 3)
    have c := (hasDerivAt_pow 2 q).div_const 4
    refine (b.sub c).congr_deriv ?_
    have := k0.ne'
    simp only [hd, id_eq, Pi.pow_apply]
    push_cast
    field_simp
    ring
  have di : IntervalIntegrable (fun q => d q - q / 2) volume 0 Q := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [hd]; fun_prop
  have v := integral_eq_sub_of_hasDerivAt (fun q _ => der q) di
  have z : lead k 0 - (0 : ℝ) ^ 2 / 4 = 0 := by simp [lead]
  rw [z, sub_zero] at v
  have e : (∫ q in (0 : ℝ)..Q, 2 * P k q) + Q ^ 2 / 4 - lead k Q
      = ∫ q in (0 : ℝ)..Q, (2 * P k q - (d q - q / 2)) := by
    rw [intervalIntegral.integral_sub (P_int k0 k1 Q0 Qk) di, v]; ring
  rw [e, ← Real.norm_eq_abs]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := Q)
    (C := k ^ 3 / 6) (f := fun q => 2 * P k q - (d q - q / 2)) ?_
  · rw [sub_zero, abs_of_nonneg Q0] at b
    exact b.trans (le_of_eq (by ring))
  · filter_upwards [MeasureTheory.Measure.ae_ne volume k] with q qk hq
    rw [uIoc_of_le Q0] at hq
    have h := P_bound k0 k1 hq.1 (lt_of_le_of_ne (hq.2.trans Qk) qk)
    have i : 2 * P k q - (d q - q / 2)
        = 2 * (P k q + k / 24 * (1 + 9 * (q / k) ^ 2 - 4 * (q / k) ^ 3)) := by
      have := k0.ne'
      simp only [hd]
      field_simp
      ring
    rw [i, Real.norm_eq_abs, abs_mul, abs_two]
    linarith

end R4.E4L.Density

#print axioms R4.E4L.Density.P_bound
#print axioms R4.E4L.Density.T_low