import LongTable.P_my9kwrr2_gbc57d

/-!
Exchange gradient, inner range `0 < Q ≤ k`: two ingredients.
`TA`, `G` and `ell` are the definitions of the imported post (transcribed there from my9k0svd-rbq8mb).
-/

open intervalIntegral MeasureTheory Set Real

noncomputable section

set_option maxHeartbeats 800000

namespace R6.E6LB.Starter

open R5.E5L.Sum

/-- `TA(Q)` on `0 < Q ≤ k`, written with logarithms and polynomials. -/
def TAx (k Q : ℝ) : ℝ :=
  1 / k ^ 2 * (k * log ((2 + k) / (2 - k)) * ((2 * Q - Q ^ 2) / 4)
    + k * Q / 4 * ((2 + Q) * log (k / Q) + (Q - 6) * log ((2 - Q) / (2 - k)))
    + (k * Q - k * Q * log ((2 + Q) / (2 - Q)))
    - k * ((2 * Q - Q ^ 2) / 4) * (log ((2 + k) / (2 + Q)) - log (k / Q))
    - (Q * ((k - Q) - k / 2 * log ((1 + k / 2 - Q) / (1 - k / 2)))
      + ((1 - (k / 2 + Q) ^ 2) * log ((1 + k / 2) / (1 + k / 2 - Q))
          + 2 * (k / 2 + Q) * Q - (1 + k / 2) * Q + Q ^ 2 / 2) / 4)
    + ((1 - (Q - k / 2) ^ 2) * log ((1 - k / 2 + Q) / (1 - k / 2))
          + 2 * (Q - k / 2) * Q - (2 * (1 - k / 2) * Q + Q ^ 2) / 2) / 4)

lemma piece {f g F : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (der : ∀ x ∈ Icc a b, HasDerivAt F (g x) x) (cg : ContinuousOn g (Icc a b))
    (eq : ∀ x ∈ Ioc a b, x ≠ 1 → f x = g x) :
    IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) = F b - F a := by
  have ae : ∀ᵐ x : ℝ, x ∈ uIoc a b → g x = f x := by
    filter_upwards [MeasureTheory.Measure.ae_ne volume (1 : ℝ)] with x x1 hx
    rw [uIoc_of_le ab] at hx
    exact (eq x hx x1).symm
  have ig : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ab]
  refine ⟨ig.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 ae), ?_⟩
  rw [← intervalIntegral.integral_congr_ae ae]
  refine integral_eq_sub_of_hasDerivAt (fun x hx => der x ?_) ig
  rwa [uIcc_of_le ab] at hx

lemma G_low {s Q : ℝ} (h : s + Q ≤ 1) (s0 : 0 ≤ s) (Q0 : 0 ≤ Q) : G s Q = s * Q := by
  have m : min 1 ((s + Q) ^ 2) = (s + Q) ^ 2 := min_eq_right (by nlinarith)
  unfold G
  rw [m, max_eq_right (by nlinarith [mul_nonneg s0 Q0])]
  ring

lemma G_band {s Q : ℝ} (h : 1 ≤ s + Q) (u : |s - Q| ≤ 1) : G s Q = (1 - (s - Q) ^ 2) / 4 := by
  have m : min 1 ((s + Q) ^ 2) = 1 := min_eq_left (by nlinarith)
  have d : (s - Q) ^ 2 ≤ 1 := by nlinarith [sq_abs (s - Q), abs_nonneg (s - Q)]
  unfold G
  rw [m, max_eq_right (by linarith)]
  ring

lemma G_out {s Q : ℝ} (h : 1 + Q ≤ s) (Q0 : 0 ≤ Q) : G s Q = 0 := by
  have m : min 1 ((s + Q) ^ 2) = 1 := min_eq_left (by nlinarith)
  unfold G
  rw [m, max_eq_left (by nlinarith)]
  ring

/-- The explicit form of `TA` on the inner range. -/
theorem TA_explicit {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) (Qk : Q ≤ k) :
    TA k Q = TAx k Q := by
  have G1 : G 1 Q = (2 * Q - Q ^ 2) / 4 := by
    rw [G_band (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)]; ring
  have o1 : 1 - k ≤ 1 - Q := by linarith
  have o2 : 1 - Q ≤ 1 + Q := by linarith
  have o3 : 1 + Q ≤ 1 + k := by linarith
  -- middle integral
  have M1 := piece (f := fun s => 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
    (g := fun s => k * Q / 4 * ((2 + Q) / (1 - s) + (Q - 6) / (1 + s)))
    (F := fun s => k * Q / 4 * (-(2 + Q) * log (1 - s) + (Q - 6) * log (1 + s))) o1
    (fun s hs => by
      have p : (1 : ℝ) - s ≠ 0 := by intro h; linarith [hs.2]
      have q : (1 : ℝ) + s ≠ 0 := by intro h; linarith [hs.1]
      have d1 := (((hasDerivAt_id s).const_sub 1).log p).const_mul (-(2 + Q))
      have d2 := (((hasDerivAt_id s).const_add 1).log q).const_mul (Q - 6)
      refine ((d1.add d2).const_mul (k * Q / 4)).congr_deriv ?_
      try simp only [id_eq]
      ring)
    (by
      refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
      · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          fun s hs h => by (try simp only [id_eq, Pi.add_apply, Pi.sub_apply] at h); linarith [hs.2]
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          fun s hs h => by (try simp only [id_eq, Pi.add_apply, Pi.sub_apply] at h); linarith [hs.1])
    (fun s hs _ => by
      have p : (1 : ℝ) - s ≠ 0 := by intro h; linarith [hs.2]
      have q : (1 : ℝ) + s ≠ 0 := by intro h; linarith [hs.1]
      rw [G_low (by linarith [hs.2]) (by linarith [hs.1]) Q0.le, G1,
        show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
      field_simp
      ring)
  have M2 := piece (f := fun s => 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
    (g := fun s => k / 2 - k * Q / (1 + s))
    (F := fun s => k / 2 * s - k * Q * log (1 + s)) o2
    (fun s hs => by
      have q : (1 : ℝ) + s ≠ 0 := by intro h; linarith [hs.1]
      have d1 := (hasDerivAt_id s).const_mul (k / 2)
      have d2 := (((hasDerivAt_id s).const_add 1).log q).const_mul (k * Q)
      refine (d1.sub d2).congr_deriv ?_
      try simp only [id_eq]
      ring)
    (continuousOn_const.sub (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun s hs h => by (try simp only [id_eq, Pi.add_apply, Pi.sub_apply] at h); linarith [hs.1]))
    (fun s hs s1 => by
      have p : (1 : ℝ) - s ≠ 0 := sub_ne_zero.2 s1.symm
      have q : (1 : ℝ) + s ≠ 0 := by intro h; linarith [hs.1]
      rw [G_band (by linarith [hs.1]) (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩), G1,
        show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
      field_simp
      ring)
  have M3 := piece (f := fun s => 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
    (g := fun s => -(k * ((2 * Q - Q ^ 2) / 4)) * (1 / (1 + s) - 1 / (s - 1)))
    (F := fun s => -(k * ((2 * Q - Q ^ 2) / 4)) * (log (1 + s) - log (s - 1))) o3
    (fun s hs => by
      have p : s - 1 ≠ 0 := by intro h; linarith [hs.1]
      have q : (1 : ℝ) + s ≠ 0 := by intro h; linarith [hs.1]
      have d1 := ((hasDerivAt_id s).const_add 1).log q
      have d2 := ((hasDerivAt_id s).sub_const 1).log p
      refine ((d1.sub d2).const_mul _).congr_deriv ?_
      simp only [id_eq])
    (by
      refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          fun s hs h => by (try simp only [id_eq, Pi.add_apply, Pi.sub_apply] at h); linarith [hs.1]
      · exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
          fun s hs h => by (try simp only [id_eq, Pi.add_apply, Pi.sub_apply] at h); linarith [hs.1])
    (fun s hs _ => by
      have p : s - 1 ≠ 0 := by intro h; linarith [hs.1]
      have p' : (1 : ℝ) - s ≠ 0 := by intro h; linarith [hs.1]
      have q : (1 : ℝ) + s ≠ 0 := by intro h; linarith [hs.1]
      rw [G_out hs.1.le Q0.le, G1, show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
      field_simp
      ring)
  -- left side integral
  have L1 := piece (f := fun s => G s Q / (s + k / 2))
    (g := fun s => Q - Q * (k / 2) / (s + k / 2))
    (F := fun s => Q * s - Q * (k / 2) * log (s + k / 2)) o1
    (fun s hs => by
      have p : s + k / 2 ≠ 0 := by intro h; linarith [hs.1]
      have d1 := (hasDerivAt_id s).const_mul Q
      have d2 := (((hasDerivAt_id s).add_const (k / 2)).log p).const_mul (Q * (k / 2))
      refine (d1.sub d2).congr_deriv ?_
      try simp only [id_eq]
      ring)
    (continuousOn_const.sub (continuousOn_const.div (continuousOn_id.add continuousOn_const)
      fun s hs h => by (try simp only [id_eq, Pi.add_apply, Pi.sub_apply] at h); linarith [hs.1]))
    (fun s hs _ => by
      have p : s + k / 2 ≠ 0 := by intro h; linarith [hs.1]
      have p2 : s * 2 + k ≠ 0 := by intro h; linarith [hs.1]
      rw [G_low (by linarith [hs.2]) (by linarith [hs.1]) Q0.le]
      field_simp
      ring)
  have L2 := piece (f := fun s => G s Q / (s + k / 2))
    (g := fun s => ((1 - (k / 2 + Q) ^ 2) / (s + k / 2) + 2 * (k / 2 + Q) - (s + k / 2)) / 4)
    (F := fun s => ((1 - (k / 2 + Q) ^ 2) * log (s + k / 2) + 2 * (k / 2 + Q) * (s + k / 2)
      - (s + k / 2) ^ 2 / 2) / 4) (show 1 - Q ≤ 1 by linarith)
    (fun s hs => by
      have p : s + k / 2 ≠ 0 := by intro h; linarith [hs.1]
      have d0 := (hasDerivAt_id s).add_const (k / 2)
      have d1 := (d0.log p).const_mul (1 - (k / 2 + Q) ^ 2)
      have d2 := d0.const_mul (2 * (k / 2 + Q))
      have d3 := (d0.pow 2).div_const 2
      refine (((d1.add d2).sub d3).div_const 4).congr_deriv ?_
      try simp only [id_eq]
      push_cast
      ring)
    (((continuousOn_const.div (continuousOn_id.add continuousOn_const)
      fun s hs h => by (try simp only [id_eq, Pi.add_apply, Pi.sub_apply] at h); linarith [hs.1]).add continuousOn_const |>.sub
        (continuousOn_id.add continuousOn_const)).div_const 4)
    (fun s hs _ => by
      have p : s + k / 2 ≠ 0 := by intro h; linarith [hs.1]
      have p2 : s * 2 + k ≠ 0 := by intro h; linarith [hs.1]
      rw [G_band (by linarith [hs.1]) (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      field_simp
      ring)
  -- right side integral
  have R1 := piece (f := fun s => G s Q / (s - k / 2))
    (g := fun s => ((1 - (Q - k / 2) ^ 2) / (s - k / 2) + 2 * (Q - k / 2) - (s - k / 2)) / 4)
    (F := fun s => ((1 - (Q - k / 2) ^ 2) * log (s - k / 2) + 2 * (Q - k / 2) * (s - k / 2)
      - (s - k / 2) ^ 2 / 2) / 4) (show (1 : ℝ) ≤ 1 + Q by linarith)
    (fun s hs => by
      have p : s - k / 2 ≠ 0 := by intro h; linarith [hs.1]
      have d0 := (hasDerivAt_id s).sub_const (k / 2)
      have d1 := (d0.log p).const_mul (1 - (Q - k / 2) ^ 2)
      have d2 := d0.const_mul (2 * (Q - k / 2))
      have d3 := (d0.pow 2).div_const 2
      refine (((d1.add d2).sub d3).div_const 4).congr_deriv ?_
      try simp only [id_eq]
      push_cast
      ring)
    (((continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      fun s hs h => by (try simp only [id_eq, Pi.add_apply, Pi.sub_apply] at h); linarith [hs.1]).add continuousOn_const |>.sub
        (continuousOn_id.sub continuousOn_const)).div_const 4)
    (fun s hs _ => by
      have p : s - k / 2 ≠ 0 := by intro h; linarith [hs.1]
      have p2 : s * 2 - k ≠ 0 := by intro h; linarith [hs.1]
      rw [G_band (by linarith [hs.1]) (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      field_simp
      ring)
  have R2 := piece (f := fun s => G s Q / (s - k / 2)) (g := fun _ => 0) (F := fun _ => 0) o3
    (fun s _ => hasDerivAt_const s 0) continuousOn_const
    (fun s hs _ => by rw [G_out hs.1.le Q0.le, zero_div])
  have Mid : (∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
      = (∫ s in (1 - k)..(1 - Q), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
        + (∫ s in (1 - Q)..(1 + Q), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
        + ∫ s in (1 + Q)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2) := by
    rw [integral_add_adjacent_intervals M1.1 M2.1,
      integral_add_adjacent_intervals (M1.1.trans M2.1) M3.1]
  have Left := integral_add_adjacent_intervals L1.1 L2.1
  have Right := integral_add_adjacent_intervals R1.1 R2.1
  have a0 : (1 : ℝ) - k / 2 ≠ 0 := by intro h; linarith
  have b0 : (1 : ℝ) + k / 2 - Q ≠ 0 := by intro h; linarith
  have b1 : (1 : ℝ) + k / 2 ≠ 0 := by intro h; linarith
  have aQ : (1 : ℝ) - k / 2 + Q ≠ 0 := by intro h; linarith
  have p2k : (2 : ℝ) + k ≠ 0 := by intro h; linarith
  have m2k : (2 : ℝ) - k ≠ 0 := by intro h; linarith
  have p2Q : (2 : ℝ) + Q ≠ 0 := by intro h; linarith
  have m2Q : (2 : ℝ) - Q ≠ 0 := by intro h; linarith
  unfold TA TAx
  rw [Mid, ← Left, ← Right, M1.2, M2.2, M3.2, L1.2, L2.2, R1.2, R2.2, G1]
  unfold ell
  rw [log_div p2k m2k, log_div k0.ne' Q0.ne', log_div m2Q m2k, log_div p2Q m2Q,
    log_div p2k p2Q, log_div b0 a0, log_div b1 b0, log_div aQ a0]
  rw [show 1 - (1 - Q) = Q by ring, show 1 - (1 - k) = k by ring,
    show 1 + (1 - Q) = 2 - Q by ring, show 1 + (1 - k) = 2 - k by ring,
    show 1 + (1 + Q) = 2 + Q by ring, show 1 + (1 + k) = 2 + k by ring,
    show 1 + Q - 1 = Q by ring, show 1 + k - 1 = k by ring,
    show 1 - Q + k / 2 = 1 + k / 2 - Q by ring, show 1 - k + k / 2 = 1 - k / 2 by ring,
    show 1 + Q - k / 2 = 1 - k / 2 + Q by ring]
  ring

/-! ### Partial fractions and the two integrals of `h(q)` -/

theorem partial_fraction {U V g : ℝ} (hU : U ≠ 0) (hV : V ≠ 0) (hg : U * V + g ≠ 0) :
    (U ^ 2 + g) * (V ^ 2 + g) / (U * V * (U * V + g))
      = 1 + (g + (U - V) ^ 2) / (U * V) - (U - V) ^ 2 / (U * V + g) := by
  field_simp
  ring

theorem int_one {k q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1) (q0 : 0 < q) (qk : q ≤ k) :
    (∫ U in (1 - k / 2 + q)..(1 + k / 2), 1 / (U * (U - q)))
      = log ((1 + k / 2 - q) * (1 - k / 2 + q) / ((1 - k / 2) * (1 + k / 2))) / q := by
  have ab : 1 - k / 2 + q ≤ 1 + k / 2 := by linarith
  have nz : ∀ U ∈ Icc (1 - k / 2 + q) (1 + k / 2), U ≠ 0 ∧ U - q ≠ 0 := by
    intro U hU
    constructor <;> intro h <;> linarith [hU.1]
  have P := piece (f := fun U => 1 / (U * (U - q))) (g := fun U => 1 / (U * (U - q)))
    (F := fun U => (log (U - q) - log U) / q) ab
    (fun U hU => by
      obtain ⟨u0, uq⟩ := nz U hU
      have d1 := ((hasDerivAt_id U).sub_const q).log uq
      have d2 := (hasDerivAt_id U).log u0
      refine ((d1.sub d2).div_const q).congr_deriv ?_
      try simp only [id_eq]
      have := q0.ne'
      field_simp
      ring)
    (continuousOn_const.div (continuousOn_id.mul (continuousOn_id.sub continuousOn_const))
      fun U hU => mul_ne_zero (nz U hU).1 (nz U hU).2)
    (fun _ _ _ => rfl)
  have a0 : (1 : ℝ) - k / 2 ≠ 0 := by intro h; linarith
  have b0 : (1 : ℝ) + k / 2 ≠ 0 := by intro h; linarith
  have bq : (1 : ℝ) + k / 2 - q ≠ 0 := by intro h; linarith
  have aq : (1 : ℝ) - k / 2 + q ≠ 0 := by intro h; linarith
  rw [P.2, log_div (mul_ne_zero bq aq) (mul_ne_zero a0 b0), log_mul bq aq, log_mul a0 b0,
    show 1 - k / 2 + q - q = 1 - k / 2 by ring]
  ring

theorem int_two {k q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1) (q0 : 0 < q) (qk : q ≤ k) :
    (∫ U in (1 - k / 2 + q)..(1 + k / 2), 1 / (U * (U - q) + (1 - k ^ 2 / 4)))
      = 2 / √(4 - k ^ 2 - q ^ 2)
        * arctan (√(4 - k ^ 2 - q ^ 2) * (k - q) / (4 - k ^ 2 - q ^ 2 + k * q)) := by
  have ab : 1 - k / 2 + q ≤ 1 + k / 2 := by linarith
  have qq : q ^ 2 ≤ 1 := by nlinarith
  have kk : k ^ 2 ≤ 1 := by nlinarith
  have e0 : 0 < 4 - k ^ 2 - q ^ 2 := by linarith
  set r := √(4 - k ^ 2 - q ^ 2) with hr
  have r0 : 0 < r := sqrt_pos.2 e0
  have r2 : r ^ 2 = 4 - k ^ 2 - q ^ 2 := sq_sqrt e0.le
  have den : ∀ U : ℝ, U * (U - q) + (1 - k ^ 2 / 4) = ((2 * U - q) ^ 2 + r ^ 2) / 4 := by
    intro U; rw [r2]; ring
  have dpos : ∀ U : ℝ, 0 < U * (U - q) + (1 - k ^ 2 / 4) := by
    intro U; rw [den]; positivity
  have P := piece (f := fun U => 1 / (U * (U - q) + (1 - k ^ 2 / 4)))
    (g := fun U => 1 / (U * (U - q) + (1 - k ^ 2 / 4)))
    (F := fun U => 2 / r * arctan ((2 * U - q) / r)) ab
    (fun U _ => by
      have d1 := ((((hasDerivAt_id U).const_mul 2).sub_const q).div_const r).arctan
      refine (d1.const_mul (2 / r)).congr_deriv ?_
      try simp only [id_eq]
      rw [den]
      have := r0.ne'
      have : (2 * U - q) ^ 2 + r ^ 2 ≠ 0 := by positivity
      have : r ^ 2 + (U * 2 - q) ^ 2 ≠ 0 := by positivity
      field_simp
      ring)
    (continuousOn_const.div ((continuousOn_id.mul (continuousOn_id.sub continuousOn_const)).add
      continuousOn_const) fun U _ => (dpos U).ne')
    (fun _ _ _ => rfl)
  rw [P.2, ← mul_sub]
  congr 1
  set X := 2 * (1 - k / 2 + q) - q with hX
  set Y := 2 * (1 + k / 2) - q with hY
  have X0 : 0 < X := by rw [hX]; linarith
  have Y0 : 0 < Y := by rw [hY]; linarith
  have prod : Y / r * -(X / r) < 1 := by
    have : 0 ≤ Y / r * (X / r) := by positivity
    linarith [mul_neg (Y / r) (X / r)]
  rw [sub_eq_add_neg, ← arctan_neg, arctan_add prod]
  congr 1
  have s : 0 < 4 - k ^ 2 - q ^ 2 + k * q := by
    have := mul_pos k0 q0
    linarith
  have XY : r ^ 2 + Y * X = 2 * (4 - k ^ 2 - q ^ 2 + k * q) := by rw [r2, hX, hY]; ring
  have d : 1 - Y / r * -(X / r) = 2 * (4 - k ^ 2 - q ^ 2 + k * q) / r ^ 2 := by
    rw [← XY]
    have := r0.ne'
    field_simp
    ring
  have n : Y / r + -(X / r) = 2 * (k - q) / r := by
    rw [hX, hY]; ring
  rw [d, n]
  have := r0.ne'
  have := s.ne'
  field_simp

/-- The integral `h(q)` in closed form. -/
theorem h_closed {k q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1) (q0 : 0 < q) (qk : q ≤ k) :
    (∫ U in (1 - k / 2 + q)..(1 + k / 2),
        (U ^ 2 + (1 - k ^ 2 / 4)) * ((U - q) ^ 2 + (1 - k ^ 2 / 4))
          / (U * (U - q) * (U * (U - q) + (1 - k ^ 2 / 4))))
      = (k - q)
        + ((1 - k ^ 2 / 4) + q ^ 2)
          * (log ((1 + k / 2 - q) * (1 - k / 2 + q) / ((1 - k / 2) * (1 + k / 2))) / q)
        - q ^ 2 * (2 / √(4 - k ^ 2 - q ^ 2)
          * arctan (√(4 - k ^ 2 - q ^ 2) * (k - q) / (4 - k ^ 2 - q ^ 2 + k * q))) := by
  have ab : 1 - k / 2 + q ≤ 1 + k / 2 := by linarith
  have kk : k ^ 2 ≤ 1 := by nlinarith
  set g := 1 - k ^ 2 / 4 with hg
  have g0 : 0 < g := by rw [hg]; linarith
  have nz : ∀ U ∈ uIcc (1 - k / 2 + q) (1 + k / 2),
      U ≠ 0 ∧ U - q ≠ 0 ∧ U * (U - q) + g ≠ 0 := by
    intro U hU
    rw [uIcc_of_le ab] at hU
    have u0 : 0 < U := by linarith [hU.1]
    have uq : 0 < U - q := by linarith [hU.1]
    exact ⟨u0.ne', uq.ne', (add_pos (mul_pos u0 uq) g0).ne'⟩
  have i1 : IntervalIntegrable (fun U : ℝ => 1 / (U * (U - q))) volume (1 - k / 2 + q) (1 + k / 2) :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div
      (continuousOn_id.mul (continuousOn_id.sub continuousOn_const))
      fun U hU => mul_ne_zero (nz U hU).1 (nz U hU).2.1)
  have i2 : IntervalIntegrable (fun U : ℝ => 1 / (U * (U - q) + g)) volume (1 - k / 2 + q)
      (1 + k / 2) :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div
      ((continuousOn_id.mul (continuousOn_id.sub continuousOn_const)).add continuousOn_const)
      fun U hU => (nz U hU).2.2)
  have e : (∫ U in (1 - k / 2 + q)..(1 + k / 2),
        (U ^ 2 + g) * ((U - q) ^ 2 + g) / (U * (U - q) * (U * (U - q) + g)))
      = ∫ U in (1 - k / 2 + q)..(1 + k / 2),
        (1 + (g + q ^ 2) * (1 / (U * (U - q))) - q ^ 2 * (1 / (U * (U - q) + g))) := by
    refine intervalIntegral.integral_congr fun U hU => ?_
    obtain ⟨a, b, c⟩ := nz U hU
    try simp only
    rw [partial_fraction a b c, show U - (U - q) = q by ring]
    ring
  rw [e, intervalIntegral.integral_sub (intervalIntegrable_const.add (i1.const_mul _))
      (i2.const_mul _), intervalIntegral.integral_add intervalIntegrable_const (i1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_one k0 k1 q0 qk, hg, int_two k0 k1 q0 qk, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ### The same identity in the form used by the inner-range assembly -/

def N (k Q : ℝ) : ℝ :=
  k * ell k * (Q * (2 - Q) / 4)
  + k * (-Q * (log Q + log (2 - Q) - log k - log (2 - k))
      - Q * (2 - Q) / 4 * ((log (2 - Q) - log Q) - (log (2 - k) - log k)))
  + (k * Q - k * Q * (log (2 + Q) - log (2 - Q)))
  + k * (Q * (2 - Q) / 4) * ((log k - log (2 + k)) - (log Q - log (2 + Q)))
  - (Q * ((k - Q) - k / 2 * (log (1 + k / 2 - Q) - log (1 - k / 2)))
      + ((1 - (Q + k / 2) ^ 2) * (log (1 + k / 2) - log (1 + k / 2 - Q)) + 2 * (Q + k / 2) * Q
          - ((1 + k / 2) ^ 2 - (1 + k / 2 - Q) ^ 2) / 2) / 4)
  + ((1 - (Q - k / 2) ^ 2) * (log (1 - k / 2 + Q) - log (1 - k / 2)) + 2 * (Q - k / 2) * Q
      - ((1 - k / 2 + Q) ^ 2 - (1 - k / 2) ^ 2) / 2) / 4

theorem TA_N {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) (Qk : Q ≤ k) :
    k ^ 2 * TA k Q = N k Q := by
  have a0 : (1 : ℝ) - k / 2 ≠ 0 := by intro h; linarith
  have b0 : (1 : ℝ) + k / 2 - Q ≠ 0 := by intro h; linarith
  have b1 : (1 : ℝ) + k / 2 ≠ 0 := by intro h; linarith
  have aQ : (1 : ℝ) - k / 2 + Q ≠ 0 := by intro h; linarith
  have p2k : (2 : ℝ) + k ≠ 0 := by intro h; linarith
  have m2k : (2 : ℝ) - k ≠ 0 := by intro h; linarith
  have p2Q : (2 : ℝ) + Q ≠ 0 := by intro h; linarith
  have m2Q : (2 : ℝ) - Q ≠ 0 := by intro h; linarith
  have k2 : k ^ 2 ≠ 0 := pow_ne_zero 2 k0.ne'
  rw [TA_explicit k0 k1 Q0 Qk]
  unfold TAx N ell
  rw [log_div p2k m2k, log_div k0.ne' Q0.ne', log_div m2Q m2k, log_div p2Q m2Q,
    log_div p2k p2Q, log_div b0 a0, log_div b1 b0, log_div aQ a0, ← mul_assoc,
    mul_one_div_cancel k2, one_mul]
  ring

/-- Non-vacuity of the ranges. -/
theorem ranges : ∃ k Q : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < Q ∧ Q ≤ k :=
  ⟨1 / 4, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num⟩

end R6.E6LB.Starter

#print axioms R6.E6LB.Starter.TA_explicit
#print axioms R6.E6LB.Starter.TA_N
#print axioms R6.E6LB.Starter.partial_fraction
#print axioms R6.E6LB.Starter.h_closed