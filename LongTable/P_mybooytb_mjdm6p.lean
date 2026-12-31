import LongTable.P_mybompg9_7zssf1
import LongTable.P_mybk61ol_cbirjj
import LongTable.P_mybif6x8_c45b92

/-!
Exchange gradient, Y16A file 2 of 3 (supporting). `uniform`: the `ε²` coefficient of the box determinants
(finite sum of `R12.E12C.Box.exchange_second`) changes by at most `Cu k * m^(1/4)` when the screening `m`
is replaced by `0`, with `Cu k` independent of the box. `bare_energy_limit`: hence its infinite-volume
limit exists at `m = 0` and is `I k / π³`, `I` the closed form of `R14.E14D.Bare`. `complete_any`: with all
plane waves the `ε²` coefficient is that finite sum, for `m ≥ 0` and any number `c` added to the interaction at
zero momentum transfer: that term is `c` times `∑ |γ|² = N`, the same for every determinant.
-/
noncomputable section
open MeasureTheory Set Filter Topology Real
set_option maxHeartbeats 800000

namespace R16.Y16A.Unif
open R11.E11.Final (P Ig)
open R11.E11.Geo (J vv dist2 fk)
open R12.E12C.Box (Z Big pt)
open R12.E12C.Limit
variable {k m : ℝ} {j : ℕ}

/-! ### The box coefficient as a double sum, and its change when the screening is removed -/
/-- The coefficient of `ε²` in the exchange energy per volume (`R12.E12C.Box.exchange_second`). -/
def Ebox (B : Finset Z) (k m : ℝ) (j : ℕ) : ℝ :=
  2 * ∑ p ∈ B, ∑ p' ∈ B, (1 / sd k j ^ 3) ^ 2 * (Ig (2 * π * ((j : ℤ) : ℝ) / sd k j) m 0 (pt (sd k j) p) (pt (sd k j) p')).re
lemma refl_sum (k0 : 0 < k) (j0 : 0 < j) {B : Finset Z} (hB : Big B (sd k j) j) (V F : P → ℝ)
    (hV : ∀ q, V q ≠ 0 → J k q ≠ 0) (hR : ∀ q, V (Rf q) = V q) :
    ∑ b ∈ B, V (qz k j b) * F (qz k j b) = ∑ b ∈ B, V (qz k j b) * F (Rf (qz k j b)) := by
  have inv : ∀ a, rf j (rf j a) = a := by intro a; unfold rf; ext <;> simp
  have rr2 : ∀ q : P, Rf (Rf q) = q := by intro q; unfold Rf; simp
  have mm : ∀ a, V (qz k j a) ≠ 0 → rf j a ∈ B := fun a h =>
    mem_of_fk k0 j0 hB (J_ne (by rw [rf_qz k0 j0, J_Rf]; exact hV _ h))
  refine Finset.sum_bij_ne_zero (fun a _ _ => rf j a) (fun a _ h => mm a (left_ne_zero_of_mul h))
    (fun a _ _ b _ _ h => by rw [← inv a, h, inv]) (fun b hb h => ?_) (fun a _ _ => ?_)
  · refine ⟨rf j b, mm b (left_ne_zero_of_mul h), ?_, inv b⟩
    rw [rf_qz k0 j0, hR]; exact h
  · rw [rf_qz k0 j0, hR, rr2]
lemma Ebox_eq (k0 : 0 < k) (j0 : 0 < j) {B : Finset Z} (hB : Big B (sd k j) j) (m : ℝ) :
    Ebox B k m j = 8 * π / (k ^ 2 * (2 * π) ^ 6) * (dl k j ^ 3 * ∑ a ∈ B, dl k j ^ 3 * ∑ b ∈ B,
      J k (qz k j a) * J k (qz k j b) * ((qz k j b).2 / (qz k j a).2 - 1) * vv m (qz k j a) (qz k j b)) := by
  unfold Ebox
  rw [box_int k0 j0 hB]
  have g : ∀ q, Gj k m j q = dl k j ^ 3 * ∑ b ∈ B, J k (qz k j b) * ((qz k j b).2 * vv m q (qz k j b)) := fun q =>
    sum_int k0 j0 B (fun b => J k (qz k j b) * ((qz k j b).2 * vv m q (qz k j b))) fun _ => mJ k0 j0 hB
  have h : ∀ q, Hj k m j q = dl k j ^ 3 * ∑ b ∈ B, J k (qz k j b) * vv m q (qz k j b) := fun q =>
    sum_int k0 j0 B (fun b => J k (qz k j b) * vv m q (qz k j b)) fun _ => mJ k0 j0 hB
  have o : ∫ x, J k (Qr k j x) * (Gj k m j (Qr k j x) / (Qr k j x).2 - Hj k m j (Qr k j x)) = _ :=
    sum_int k0 j0 B (fun a => J k (qz k j a) * (Gj k m j (qz k j a) / (qz k j a).2 - Hj k m j (qz k j a)))
      fun _ => mJ k0 j0 hB
  rw [o]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [g, h]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring
/-- The bound: a constant that depends on `k` only. -/
def Cu (k : ℝ) : ℝ := 8 * π / (k ^ 2 * (2 * π) ^ 6) * (9 * (2 * (C1 k * C2) + C1 k ^ 2))
/-- **Removing the screening is uniform in the box.** -/
theorem uniform (k0 : 0 < k) (k1 : k ≤ 1/2) (m0 : 0 < m) (j0 : 0 < j) {B : Finset Z} (hB : Big B (sd k j) j) :
    |Ebox B k 0 j - Ebox B k m j| ≤ Cu k * m ^ (1/4 : ℝ) := by
  have p := pi_pos
  have d0 := dl_pos k0 j0
  set d := dl k j ^ 3 with hd
  have d3 : 0 < d := by positivity
  set A : Z → ℝ := fun a => |J k (qz k j a)| with hA
  have A0 : ∀ a, 0 ≤ A a := fun a => abs_nonneg _
  -- one row
  have row : ∀ a, |∑ b ∈ B, J k (qz k j a) * J k (qz k j b) * ((qz k j b).2 / (qz k j a).2 - 1)
      * (vv 0 (qz k j a) (qz k j b) - vv m (qz k j a) (qz k j b))|
      ≤ 9 * ∑ b ∈ B, A a * A b * g m (qz k j a) (qz k j b) := fun a => by
    by_cases za : J k (qz k j a) = 0
    · simp [za, hA]
    have z2 : (qz k j a).2 ≠ 0 := fun z => za (by unfold J; rw [z, div_zero])
    set q := qz k j a with hq
    have e1 : ∀ b, J k q * J k (qz k j b) * ((qz k j b).2 / q.2 - 1) * (vv 0 q (qz k j b) - vv m q (qz k j b))
        = J k q / q.2 * (J k (qz k j b) * ((qz k j b).2 * g m q (qz k j b))) - J k q * (J k (qz k j b) * g m q (qz k j b)) := fun b => by
      by_cases h : q = qz k j b
      · rw [← h]
        have : g m q q = 0 := ite_eq_left rfl
        rw [this, div_self z2]; ring
      · have : vv 0 q (qz k j b) - vv m q (qz k j b) = g m q (qz k j b) := by
          unfold g gd vv; rw [ite_eq_right h]; norm_num
        rw [this]; ring
    simp_rw [e1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have r1 := refl_sum k0 j0 hB (J k) (fun y => y.2 * g m q y) (fun _ h => h) (J_Rf k)
    have r2 := refl_sum k0 j0 hB (fun y => |J k y|) (fun y => g m q y) (fun _ h => abs_ne_zero.1 h) (fun y => by rw [J_Rf])
    have t1 : 2 * ∑ b ∈ B, J k (qz k j b) * ((qz k j b).2 * g m q (qz k j b))
        = ∑ b ∈ B, J k (qz k j b) * ((qz k j b).2 * (g m q (qz k j b) - g m q (Rf (qz k j b)))) := by
      rw [two_mul]
      nth_rewrite 2 [r1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have : (Rf (qz k j b)).2 = -(qz k j b).2 := rfl
      rw [this]; ring
    have t2 : |∑ b ∈ B, J k (qz k j b) * ((qz k j b).2 * g m q (qz k j b))|
        ≤ 8 * |q.2| * ∑ b ∈ B, |J k (qz k j b)| * g m q (qz k j b) := by
      have : |2 * ∑ b ∈ B, J k (qz k j b) * ((qz k j b).2 * g m q (qz k j b))|
          ≤ ∑ b ∈ B, |J k (qz k j b)| * (8 * |q.2| * (g m q (qz k j b) + g m q (Rf (qz k j b)))) := by
        rw [t1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (g_refl m _ z2) (abs_nonneg _)
      have s : ∑ b ∈ B, |J k (qz k j b)| * (8 * |q.2| * (g m q (qz k j b) + g m q (Rf (qz k j b))))
          = 2 * (8 * |q.2| * ∑ b ∈ B, |J k (qz k j b)| * g m q (qz k j b)) := by
        have : ∀ b, |J k (qz k j b)| * (8 * |q.2| * (g m q (qz k j b) + g m q (Rf (qz k j b))))
          = 8 * |q.2| * (|J k (qz k j b)| * g m q (qz k j b)) + 8 * |q.2| * (|J k (qz k j b)| * g m q (Rf (qz k j b))) := fun b => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← r2]; ring
      rw [s, abs_mul, abs_of_pos two_pos] at this
      linarith
    have t3 : |∑ b ∈ B, J k (qz k j b) * g m q (qz k j b)| ≤ ∑ b ∈ B, |J k (qz k j b)| * g m q (qz k j b) :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun b _ => by
        rw [abs_mul, abs_of_nonneg (g_nn _ _ _)])
    set S := ∑ b ∈ B, |J k (qz k j b)| * g m q (qz k j b) with hS
    have fin : ∑ b ∈ B, A a * A b * g m q (qz k j b) = |J k q| * S := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by simp only [hA, ← hq]; ring
    rw [fin]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div]
    have qp := abs_pos.2 z2
    have := mul_le_mul_of_nonneg_left t2 (div_nonneg (abs_nonneg (J k q)) qp.le)
    have e : |J k q| / |q.2| * (8 * |q.2| * S) = 8 * (|J k q| * S) := by field_simp
    rw [e] at this
    have := mul_le_mul_of_nonneg_left t3 (abs_nonneg (J k q))
    linarith
  -- the double sum of absolute values
  set m4 := m ^ (1/4 : ℝ) with hm4
  have m40 : 0 < m4 := by positivity
  set S1 := ∑ a ∈ B, A a ^ (7/4 : ℝ) with hS1
  have S10 : 0 ≤ S1 := Finset.sum_nonneg fun a _ => by have := A0 a; positivity
  have b1 : d * S1 ≤ C1 k := sum_J k0 k1 j0 hB
  set N' : Z → Z → ℝ := fun a b => if J k (qz k j b) = 0 then 0 else N (qz k j a) (qz k j b) with hN'
  have Nsym : ∀ q y : P, N q y = N y q := fun q y => by
    unfold N; rw [norm_sub_rev]
    by_cases h : q = y
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have b2 : ∀ a, A a ^ (7/4 : ℝ) * (d * ∑ b ∈ B, N' a b) ≤ A a ^ (7/4 : ℝ) * C2 := fun a => by
    have a0 := A0 a
    by_cases z : J k (qz k j a) = 0
    · have : A a = 0 := by simp [hA, z]
      rw [this, zero_rpow (by norm_num), zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (sum_N k0 k1 j0 hB z) (by positivity)
  have pr : ∀ a b, A a * A b * g m (qz k j a) (qz k j b) ≤
      m4 * (A a ^ (7/4 : ℝ) * N' a b + A b ^ (7/4 : ℝ) * N' b a + A a ^ (7/4 : ℝ) * A b ^ (7/4 : ℝ)) := fun a b => by
    have a0 := A0 a
    have b0 := A0 b
    by_cases za : J k (qz k j a) = 0
    · have : A a = 0 := by simp [hA, za]
      have e : N' b a = 0 := ite_eq_left za
      rw [this, e, zero_rpow (by norm_num)]; simp
    by_cases zb : J k (qz k j b) = 0
    · have : A b = 0 := by simp [hA, zb]
      have e : N' a b = 0 := ite_eq_left zb
      rw [this, e, zero_rpow (by norm_num)]; simp
    have e1 : N' a b = N (qz k j a) (qz k j b) := ite_eq_right zb
    have e2 : N' b a = N (qz k j a) (qz k j b) := (ite_eq_right za).trans (Nsym _ _)
    rw [e1, e2]
    exact pair_bd m0 _ _ a0 b0
  have tot : d * ∑ a ∈ B, d * ∑ b ∈ B, A a * A b * g m (qz k j a) (qz k j b) ≤ m4 * (2 * (C1 k * C2) + C1 k ^ 2) := by
    have s1 : d * ∑ a ∈ B, d * ∑ b ∈ B, A a * A b * g m (qz k j a) (qz k j b) ≤
        d * ∑ a ∈ B, d * ∑ b ∈ B, m4 * (A a ^ (7/4 : ℝ) * N' a b + A b ^ (7/4 : ℝ) * N' b a + A a ^ (7/4 : ℝ) * A b ^ (7/4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun b _ => pr a b) d3.le) d3.le
    set X := ∑ a ∈ B, A a ^ (7/4 : ℝ) * (d * ∑ b ∈ B, N' a b) with hX
    have s2 : d * ∑ a ∈ B, d * ∑ b ∈ B, m4 * (A a ^ (7/4 : ℝ) * N' a b + A b ^ (7/4 : ℝ) * N' b a + A a ^ (7/4 : ℝ) * A b ^ (7/4 : ℝ))
        = m4 * (d * X + d * X + (d * S1) * (d * S1)) := by
      have x1 : ∑ a ∈ B, ∑ b ∈ B, A a ^ (7/4 : ℝ) * N' a b * d = X := by
        rw [hX]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      have x2 : ∑ a ∈ B, ∑ b ∈ B, A b ^ (7/4 : ℝ) * N' b a * d = X := by rw [Finset.sum_comm, x1]
      have x3 : ∑ a ∈ B, ∑ b ∈ B, A a ^ (7/4 : ℝ) * A b ^ (7/4 : ℝ) = S1 * S1 := by rw [hS1, Finset.sum_mul_sum]
      have x4 : ∑ a ∈ B, d * ∑ b ∈ B, m4 * (A a ^ (7/4 : ℝ) * N' a b + A b ^ (7/4 : ℝ) * N' b a + A a ^ (7/4 : ℝ) * A b ^ (7/4 : ℝ))
          = m4 * (∑ a ∈ B, ∑ b ∈ B, A a ^ (7/4 : ℝ) * N' a b * d + ∑ a ∈ B, ∑ b ∈ B, A b ^ (7/4 : ℝ) * N' b a * d
            + d * ∑ a ∈ B, ∑ b ∈ B, A a ^ (7/4 : ℝ) * A b ^ (7/4 : ℝ)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [x4, x1, x2, x3]; ring
    have s3 : d * X ≤ C1 k * C2 := by
      have : X ≤ S1 * C2 := by rw [hX, hS1, Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => b2 a
      calc _ ≤ d * (S1 * C2) := mul_le_mul_of_nonneg_left this d3.le
        _ = d * S1 * C2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right b1 C2_nn
    have s4 : (d * S1) * (d * S1) ≤ C1 k ^ 2 := by
      rw [sq]; exact mul_le_mul b1 b1 (by positivity) (C1_nn k)
    rw [s2] at s1
    exact s1.trans (mul_le_mul_of_nonneg_left (by linarith) m40.le)
  rw [Ebox_eq k0 j0 hB, Ebox_eq k0 j0 hB, ← hd, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  have e : ∀ a, d * ∑ b ∈ B, J k (qz k j a) * J k (qz k j b) * ((qz k j b).2 / (qz k j a).2 - 1) * vv 0 (qz k j a) (qz k j b)
      - d * ∑ b ∈ B, J k (qz k j a) * J k (qz k j b) * ((qz k j b).2 / (qz k j a).2 - 1) * vv m (qz k j a) (qz k j b)
      = d * ∑ b ∈ B, J k (qz k j a) * J k (qz k j b) * ((qz k j b).2 / (qz k j a).2 - 1)
      * (vv 0 (qz k j a) (qz k j b) - vv m (qz k j a) (qz k j b)) := fun a => by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [e]
  have c0 : 0 ≤ 8 * π / (k ^ 2 * (2 * π) ^ 6) := by positivity
  rw [abs_mul, abs_of_nonneg c0, abs_mul, abs_of_pos d3]
  have u : |∑ a ∈ B, d * ∑ b ∈ B, J k (qz k j a) * J k (qz k j b) * ((qz k j b).2 / (qz k j a).2 - 1)
      * (vv 0 (qz k j a) (qz k j b) - vv m (qz k j a) (qz k j b))|
      ≤ 9 * ∑ a ∈ B, d * ∑ b ∈ B, A a * A b * g m (qz k j a) (qz k j b) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_pos d3]
    calc _ ≤ d * (9 * ∑ b ∈ B, A a * A b * g m (qz k j a) (qz k j b)) := mul_le_mul_of_nonneg_left (row a) d3.le
      _ = _ := by ring
  unfold Cu
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ c0
  calc _ ≤ d * (9 * ∑ a ∈ B, d * ∑ b ∈ B, A a * A b * g m (qz k j a) (qz k j b)) := mul_le_mul_of_nonneg_left u d3.le
    _ = 9 * (d * ∑ a ∈ B, d * ∑ b ∈ B, A a * A b * g m (qz k j a) (qz k j b)) := by ring
    _ ≤ 9 * (m4 * (2 * (C1 k * C2) + C1 k ^ 2)) := mul_le_mul_of_nonneg_left tot (by norm_num)
    _ = _ := by ring

/-- **Infinite volume for the bare interaction.** -/
theorem bare_energy_limit (k0 : 0 < k) (k1 : k ≤ 1/2) {B : ℕ → Finset Z} (hB : ∀ j, 0 < j → Big (B j) (sd k j) j) :
    Tendsto (fun j => Ebox (B j) k 0 j) atTop (𝓝 (R14.E14D.Bare.I k / π ^ 3)) := by
  have p := pi_pos
  have r : Tendsto (fun m => R11.E11.Final.resp k m / π ^ 3) (𝓝[>] 0) (𝓝 (R14.E14D.Bare.I k / π ^ 3)) := by
    have t := (R14.E14D.Bare.bare_value k0 k1).2
    rw [R14.E14D.Bare.density_closed k0 k1] at t
    refine (t.congr' ?_).div_const _
    filter_upwards [self_mem_nhdsWithin] with m (m0 : 0 < m)
    exact (R11.E11.Final.response_eq k0 k1 m0).symm
  have s : Tendsto (fun m : ℝ => Cu k * m ^ (1/4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun m : ℝ => Cu k * m ^ (1/4 : ℝ) :=
      continuous_const.mul (Real.continuous_rpow_const (by norm_num))
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_rpow (by norm_num), mul_zero] at this
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  obtain ⟨m, ⟨h1, h2⟩, m0⟩ := (((Metric.tendsto_nhds.1 r (ε / 3) (by positivity)).and
    (s.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))).and self_mem_nhdsWithin).exists
  have m0 : 0 < m := m0
  filter_upwards [Metric.tendsto_nhds.1 (energy_limit k0 k1 m0 hB) (ε / 3) (by positivity), eventually_gt_atTop 0] with j h3 j0
  have h4 := uniform k0 k1 m0 j0 (hB j j0)
  have h3 : |Ebox (B j) k m j - R11.E11.Final.resp k m / π ^ 3| < ε / 3 := h3
  rw [Real.dist_eq] at h1 ⊢
  have a := abs_lt.1 h1
  have b := abs_lt.1 h3
  have c := abs_le.1 h4
  rw [abs_lt]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
end R16.Y16A.Unif

namespace R16.Y16A.Box
open scoped ComplexConjugate
open R12.E12C.Box (Z sh ez vz pt Big)
open R13.E13B.Orb R13.E13B.Lat
open R11.E11.Final (nsq n en up)
variable {L m : ℝ} {M : ℕ} {B : Finset Z}
lemma hs_congr' {ι : Type*} {f g : ι → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ i, f i = g i) : HasSum g a :=
  (funext e : f = g) ▸ h
lemma vz_bd0 (L0 : 0 < L) (a : Z) : |vz L 0 a| ≤ 4 * π / (2 * π / L) ^ 2 := by
  have p := pi_pos
  have q : 0 < 2 * π / L := by positivity
  have e : nsq (pt L a) = (2 * π / L) ^ 2 * ((a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 : ℤ) : ℝ) := by
    unfold nsq pt; push_cast; ring
  unfold vz R11.E11.Final.v
  rw [e]
  set z : ℤ := a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2
  have z0 : 0 ≤ z := by positivity
  rcases z0.eq_or_lt with h | h
  · rw [← h]; simp; positivity
  · have h : (1:ℝ) ≤ z := by exact_mod_cast h
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [pow_pos q 2])
/-- The interaction in the box with a number `c` added at zero momentum transfer. -/
def vc (L m c : ℝ) (a : Z) : ℝ := vz L m a + if a = 0 then c else 0
/-- The part of the exchange sum with zero momentum transfer is the same for all determinants. -/
lemma diag_sum {e : Z → ℝ} {N : ℕ} {φ : Fin N → Z → ℂ} (h : Orth e φ) (c : ℝ) :
    HasSum (fun p : Z × Z × Z => if p.1 = p.2.2 then
      (c : ℂ) * (dm φ p.1 p.2.1 * conj (dm φ p.2.2 (p.2.1 - p.1 + p.2.2))) else 0) ((c : ℂ) * ((N : ℝ) : ℂ)) := by
  have sm : Summable fun q : Z × Z => ‖dm φ q.1 q.2‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ => sq_nonneg _).2 ⟨fun a => (dm_row h a).summable,
      (xs_sum h).summable.congr fun a => ((dm_row h a).tsum_eq).symm⟩
  have a1 : HasSum (fun q : Z × Z => ‖dm φ q.1 q.2‖ ^ 2) (N : ℝ) := by
    rw [← (sm.hasSum.prod_fiberwise fun a => dm_row h a).unique (xs_sum h)]; exact sm.hasSum
  have a2 := (Complex.hasSum_ofReal.2 a1).mul_left (c : ℂ)
  have inj : Function.Injective fun q : Z × Z => ((q.1, q.2, q.1) : Z × Z × Z) := fun q q' h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
  refine (inj.hasSum_iff fun p hp => ?_).1 (hs_congr' a2 ?_)
  · exact ite_eq_right fun x => hp ⟨(p.1, p.2.1), by ext1 <;> [rfl; (ext1 <;> [rfl; exact x])]⟩
  · intro q
    simp only [Function.comp, ite_true, sub_add_cancel]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
/-- **All plane waves, screened or bare, any value at zero momentum transfer.** -/
theorem complete_any (L0 : 0 < L) (M0 : 0 < M) {V : ℝ} (hV : ∀ a, |vz L m a| ≤ V) (c : ℝ) (hB : Big B L M) {N : ℕ}
    (hN : N = (Sf L0).card) {φ : ℝ → Fin N → Z → ℂ} (h : ∀ ε, Gr (ez L) (sh (M:ℤ)) ε (φ ε)) :
    Tendsto (fun ε => (-(1 / L ^ 3) ^ 2 * (∑' p, qt (vc L m c) (dm (φ ε)) p).re
        - -(1 / L ^ 3) ^ 2 * (∑' p, qt (vc L m c) (dm (φ 0)) p).re) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (2 * ∑ p ∈ B, ∑ p' ∈ B, (1 / L ^ 3) ^ 2 * (R11.E11.Final.Ig (2 * π * ((M:ℤ):ℝ) / L) m 0 (pt L p) (pt L p')).re)) ∧
    Tendsto (fun ε : ℝ => 2 / (L:ℂ) ^ 3 * (∑' a, dm (φ ε) a (a + sh M)) / ε) (𝓝[≠] 0)
      (𝓝 ((2 * ∑ p ∈ B, 1 / L ^ 3 * ((n (pt L p) - n (up (2 * π * ((M:ℤ):ℝ) / L) (pt L p)))
        / (en (pt L p) - en (up (2 * π * ((M:ℤ):ℝ) / L) (pt L p)))) : ℝ) : ℂ)) := by
  refine ⟨?_, (complete L0 M0 one_pos hB hN h).2.1⟩
  subst hN
  obtain ⟨μ, g, c', W, K, H⟩ := hyp L0 M0
  have hs := w_sum L0
  have add : ∀ ε, Summable (qt (vz L m) (dm (φ ε))) →
      ∑' p, qt (vc L m c) (dm (φ ε)) p = ∑' p, qt (vz L m) (dm (φ ε)) p + (c : ℂ) * (((Sf L0).card : ℝ) : ℂ) := fun ε s => by
    refine (hs_congr' (s.hasSum.add (diag_sum (h ε).1 c)) fun p => ?_).tsum_eq
    unfold qt vc
    by_cases x : p.1 = p.2.2
    · rw [ite_eq_left x, ite_eq_left (sub_eq_zero.2 x)]; push_cast; ring
    · rw [ite_eq_right x, ite_eq_right (sub_ne_zero.2 x)]; simp
  have s0 : Summable (qt (vz L m) (dm (φ 0))) := by
    rw [at_zero H h]; exact qt_sm H hs hV (P0_bd H) (by positivity)
  have x := exch H hs h hV
  rw [ql_sum L0 hB] at x
  have r := ((Complex.continuous_re.tendsto _).comp x).const_mul (-(1 / L ^ 3) ^ 2)
  rw [RB_val M0 hB] at r
  refine r.congr' ?_
  filter_upwards [exch_sm H hs h hV] with ε s
  rw [add ε s, add 0 s0]
  simp only [Function.comp]
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.sub_re, Complex.add_re, Complex.add_re]; ring
end R16.Y16A.Box
end

#print axioms R16.Y16A.Unif.uniform
#print axioms R16.Y16A.Unif.bare_energy_limit
#print axioms R16.Y16A.Box.complete_any