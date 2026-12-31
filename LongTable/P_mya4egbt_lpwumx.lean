import LongTable.P_mya3wmr9_4r71cr
import LongTable.P_my9l365k_ssjvc2
import LongTable.P_mya4c3dh_e2iv26
import LongTable.P_mya3yj4x_5m0mv8
import LongTable.P_mya3gxd0_ldbqkd

/-!
Exchange gradient, request E5-8': the hypothesis `inner` of `limit_points_of_inner_first`
(my9l07au-ry4z4i). For `0 < k ≤ 1/2` and `0 ≤ y ≤ (2-k)²` the density `T = TA + TB` equals the
integral `Tin` of formulas (a), (b). `T`, `TA`, `TB`, `kap` are defined in my9kugkb-f4911i, `P` in
my9bd8z4-huf7wz, `Tin` in my9btdxv-ngrt8t. That this `T` is the density of the many-body integral is
a paper derivation and is not machine-checked.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R5.E5L.Sum R4.E4L.Setup

noncomputable section

set_option maxHeartbeats 800000

namespace R6.E6.Inner

/-- The weight of `TB` in closed form. -/
lemma h_eq {k q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (q0 : 0 < q) (q1 : q ≤ k) :
    R6.E6.Red2.h k q = R6.E6.Der.hc k q := by
  have c := R6.E6LB.Starter.h_closed k0 (by linarith) q0 q1
  rw [(R6.E6.Der.Lg_eq k0 k1 q0 q1).2, R6.E6.Der.At_eq k0 k1 q0 q1] at c
  have g : 1 - (k / 2) ^ 2 = 1 - k ^ 2 / 4 := by ring
  unfold R6.E6.Red2.h R6.E6.Red2.W R6.E6.Der.hc
  rw [g, c]
  ring

lemma N_same (k Q : ℝ) : R6.E6LB.Starter.N k Q = R6.E6.Der.N k Q := rfl

/-- For `0 < Q ≤ k`: the density is its value at `k` less the integral of `2 P`. -/
lemma T_step {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) (Q1 : Q ≤ k) :
    TA k Q + TB k Q
      = R6.E6.Der.N k k / k ^ 2 - 1 / 2 - 2 * ∫ q in Q..k, R4.E4L.Density.P k q := by
  have a := R6.E6LB.Starter.TA_N k0 k1 Q0 Q1
  rw [N_same] at a
  have e : (∫ q in Q..k, (1 - Q / q) * R6.E6.Red2.h k q)
      = ∫ q in Q..k, (1 - Q / q) * R6.E6.Der.hc k q := by
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [uIcc_of_le Q1] at hq
    simp only [h_eq k0 k1 (Q0.trans_le hq.1) hq.2]
  rw [R6.E6.Red2.TB_low k0 k1 Q0 Q1, e, R6.E6.Der.weight_int k0 k1 Q0 Q1, ← a]
  have := k0.ne'
  field_simp
  ring

/-! ### The limit at `Q = 0` -/

lemma kap_zero (k x x' : ℝ) : kap k x x' 0 = 0 := by
  have r : 0 ≤ R k x' := sqrt_nonneg _
  have a := min_le_right (R k x + |x - x'|) (R k x' + 0)
  have b := le_max_right (R k x - |x - x'|) |R k x' - 0|
  rw [sub_zero, abs_of_nonneg r] at b
  unfold kap
  rw [sub_zero, abs_of_nonneg r, max_eq_left (by linarith), zero_div]

lemma kap_lim (k x x' : ℝ) : Tendsto (fun Q => kap k x x' Q) (𝓝 0) (𝓝 0) := by
  have c : Continuous fun Q => kap k x x' Q := by unfold kap; fun_prop
  have t := c.tendsto 0
  rwa [kap_zero] at t

section
attribute [local irreducible] kap

lemma kap_slice (k x Q : ℝ) : Measurable fun x' => kap k x x' Q := by
  have m : Measurable fun p : ℝ × ℝ × ℝ => kap k p.1 p.2.1 p.2.2 := kap_meas k
  exact m.comp (g := fun p : ℝ × ℝ × ℝ => kap k p.1 p.2.1 p.2.2) (f := fun x' : ℝ => (x, x', Q))
    (by fun_prop)

lemma TB_zero {k : ℝ} (k0 : 0 < k) : Tendsto (TB k) (𝓝 0) (𝓝 0) := by
  have cc : -(k / 2) ≤ k / 2 := by linarith
  have bd : ∀ x x' Q, ‖kap k x x' Q‖ ≤ 1 := fun x x' Q => R6.E6.Red2.kap_bd k Q x x'
  have inn : ∀ x, Tendsto (fun Q => ∫ x' in (-(k / 2))..(k / 2), kap k x x' Q) (𝓝 0) (𝓝 0) := by
    intro x
    have t := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := -(k / 2)) (b := k / 2) (l := 𝓝 (0 : ℝ))
      (F := fun Q x' => kap k x x' Q) (f := fun _ => 0) (fun _ => 1)
      (Eventually.of_forall fun Q => (kap_slice k x Q).aestronglyMeasurable)
      (Eventually.of_forall fun Q => ae_of_all _ fun x' _ => bd x x' Q)
      intervalIntegrable_const (ae_of_all _ fun x' _ => kap_lim k x x')
    simpa using t
  have out := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := -(k / 2)) (b := k / 2) (l := 𝓝 (0 : ℝ))
    (F := fun Q x => ∫ x' in (-(k / 2))..(k / 2), kap k x x' Q) (f := fun _ => 0)
    (fun _ => 1 * |k / 2 - -(k / 2)|)
    (Eventually.of_forall fun Q => (R6.E6.Red2.inner_meas cc (R6.E6.Red2.kapQ_meas k Q)).aestronglyMeasurable)
    (Eventually.of_forall fun Q => ae_of_all _ fun x _ =>
      intervalIntegral.norm_integral_le_of_norm_le_const fun x' _ => bd x x' Q)
    intervalIntegrable_const (ae_of_all _ fun x _ => inn x)
  have r := out.const_mul (-(1 / (2 * k ^ 2)))
  simp only [intervalIntegral.integral_zero, mul_zero] at r
  exact r

end

lemma N_zero {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    Tendsto (R6.E6.Der.N k) (𝓝 0) (𝓝 0) := by
  have l1 : ContinuousAt (fun Q : ℝ => log (2 - Q)) 0 :=
    ContinuousAt.log (by fun_prop) (by norm_num)
  have l2 : ContinuousAt (fun Q : ℝ => log (2 + Q)) 0 :=
    ContinuousAt.log (by fun_prop) (by norm_num)
  have l3 : ContinuousAt (fun Q : ℝ => log (1 + k / 2 - Q)) 0 :=
    ContinuousAt.log (by fun_prop) (by linarith)
  have l4 : ContinuousAt (fun Q : ℝ => log (1 - k / 2 + Q)) 0 :=
    ContinuousAt.log (by fun_prop) (by linarith)
  have l5 : ContinuousAt (fun Q : ℝ => Q * log Q) 0 := continuous_mul_log.continuousAt
  set M : ℝ → ℝ := fun Q =>
    k * R5.E5L.Sum.ell k * (Q * (2 - Q) / 4)
     + k * (-Q * (log (2 - Q) - log k - log (2 - k)) - Q * log Q
        - Q * (2 - Q) / 4 * (log (2 - Q) - (log (2 - k) - log k)))
     + (k * Q - k * Q * (log (2 + Q) - log (2 - Q)))
     + k * (Q * (2 - Q) / 4) * ((log k - log (2 + k)) + log (2 + Q))
     - (Q * ((k - Q) - k / 2 * (log (1 + k / 2 - Q) - log (1 - k / 2)))
        + ((1 - (Q + k / 2) ^ 2) * (log (1 + k / 2) - log (1 + k / 2 - Q)) + 2 * (Q + k / 2) * Q
          - ((1 + k / 2) ^ 2 - (1 + k / 2 - Q) ^ 2) / 2) / 4)
     + ((1 - (Q - k / 2) ^ 2) * (log (1 - k / 2 + Q) - log (1 - k / 2)) + 2 * (Q - k / 2) * Q
          - ((1 - k / 2 + Q) ^ 2 - (1 - k / 2) ^ 2) / 2) / 4 with hM
  have e : R6.E6.Der.N k = M := by
    funext Q; rw [hM]; unfold R6.E6.Der.N; ring
  have c : ContinuousAt M 0 := by rw [hM]; fun_prop
  have z : M 0 = 0 := by rw [hM]; simp
  have t : Tendsto M (𝓝 0) (𝓝 (M 0)) := c
  rwa [z, ← e] at t

lemma T_zero {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    Tendsto (fun Q => TA k Q + TB k Q) (𝓝[>] 0) (𝓝 0) := by
  have n := ((N_zero k0 k1).div_const (k ^ 2)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have b := (TB_zero k0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have s := n.add b
  rw [zero_div, add_zero] at s
  refine s.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT k0] with Q hQ
  have a := R6.E6LB.Starter.TA_N k0 k1 hQ.1 hQ.2.le
  rw [N_same] at a
  rw [← a, mul_div_cancel_left₀ _ (pow_ne_zero 2 k0.ne')]

/-- For `0 < Q ≤ k` the density in the variable `Q` is the integral of formula (a). -/
theorem T_low {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) (Q1 : Q ≤ k) :
    TA k Q + TB k Q = ∫ q in (0 : ℝ)..Q, 2 * R4.E4L.Density.P k q := by
  have int := R4.E4L.Density.P_int k0 k1 k0.le le_rfl
  have cP : ContinuousOn (fun t => ∫ q in k..t, 2 * R4.E4L.Density.P k q) (uIcc 0 k) :=
    intervalIntegral.continuousOn_primitive_interval' int right_mem_uIcc
  have lim : Tendsto (fun t => ∫ q in k..t, 2 * R4.E4L.Density.P k q) (𝓝[>] 0)
      (𝓝 (∫ q in k..(0 : ℝ), 2 * R4.E4L.Density.P k q)) := by
    refine (cP 0 left_mem_uIcc).mono_left ?_
    rw [uIcc_of_le k0.le, ← nhdsWithin_Ioc_eq_nhdsGT k0]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have st : ∀ t, 0 < t → t ≤ k → TA k t + TB k t = R6.E6.Der.N k k / k ^ 2 - 1 / 2
      + ∫ q in k..t, 2 * R4.E4L.Density.P k q := fun t t0 t1 => by
    rw [T_step k0 k1 t0 t1, intervalIntegral.integral_const_mul, intervalIntegral.integral_symm k t]
    ring
  have l2 := lim.const_add (R6.E6.Der.N k k / k ^ 2 - 1 / 2)
  have l1 := (T_zero k0 k1).congr' (f₂ := fun t => R6.E6.Der.N k k / k ^ 2 - 1 / 2
      + ∫ q in k..t, 2 * R4.E4L.Density.P k q) (by
    filter_upwards [Ioo_mem_nhdsGT k0] with t ht
    exact st t ht.1 ht.2.le)
  have v := tendsto_nhds_unique l1 l2
  have i1 := R4.E4L.Density.P_int k0 k1 Q0.le Q1
  rw [st Q Q0 Q1, ← integral_add_adjacent_intervals int.symm i1]
  linarith

/-- The hypothesis `inner`: on `0 ≤ y ≤ (2-k)²` the density is the integral of (a), (b). -/
theorem inner {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    ∀ y ∈ Icc 0 ((2 - k) ^ 2), R5.E5L.Sum.T k y = Tin k y := by
  have low : ∀ y, 0 ≤ y → y ≤ k ^ 2 → R5.E5L.Sum.T k y = Tin k y := by
    intro y y0 y1
    have sk : √y ≤ k := (sqrt_le_left k0.le).2 y1
    rw [Tin_low sk]
    rcases eq_or_lt_of_le (sqrt_nonneg y) with e | e
    · unfold R5.E5L.Sum.T
      rw [← e, intervalIntegral.integral_same]
      have b0 : TB k 0 = 0 := by unfold TB; simp [kap_zero]
      have g : ∀ s : ℝ, G s 0 = 0 := fun s => by
        unfold G
        rw [add_zero, sub_zero, max_eq_left (by linarith [min_le_right (1 : ℝ) (s ^ 2)]),
          mul_zero]
      rw [b0]
      unfold TA
      simp [g]
    · exact T_low k0 k1 e sk
  intro y hy
  rcases le_total y (k ^ 2) with o | o
  · exact low y hy.1 o
  · rw [R5.E5L.Mid.T_mid k0 k1 o hy.2, Tin_high k0 k1 o]
    have a := low (k ^ 2) (sq_nonneg k) le_rfl
    rw [Tin_low (by rw [sqrt_sq k0.le]), sqrt_sq k0.le] at a
    have b := R5.E5L.Mid.T_mid k0 k1 le_rfl (by nlinarith : k ^ 2 ≤ (2 - k) ^ 2)
    rw [← a, b]
    have l : R4.E4L.Density.ell k = R5.E5L.Sum.ell k := rfl
    rw [l]
    ring

/-- The range is not empty. -/
theorem nonvacuous : ∃ k y : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ y ∈ Icc 0 ((2 - k) ^ 2) :=
  ⟨1 / 2, 1 / 8, by norm_num, le_rfl, by norm_num, by norm_num⟩

/-- `limit_points_of_inner_first` with both hypotheses proved (`first` is from mya3wmr9-4r71cr). -/
theorem limit_points :
    {x | MapClusterPt x R3.E3L.Ray.nq fun p => K R5.E5L.Sum.T p.1 p.2}
      = Icc (1 / 36) (5 / 72) :=
  R6.E6LA.Third.limit_points_of_inner fun _ hk => inner hk.1 hk.2.le

end R6.E6.Inner

#print axioms R6.E6.Inner.T_low
#print axioms R6.E6.Inner.inner
#print axioms R6.E6.Inner.limit_points