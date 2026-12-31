import LongTable.P_myboieca_9skpfl
import LongTable.P_myb5v7uu_m61s2n
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Exchange gradient, Yukawa screening: how fast the two end values `10/81` and `7/81` are approached,
with bounds for every `c = k/m > 0`. Long Table, exchange-gradient.

`F = R3.E3L.Ray.F` (#my9mgzay-5fwx69, restated below) is the limit of the gradient coefficient `K`
along `k = c m`; `nuRay c = (12 - 72 F c)/81` is the same limit for `ν`, `81 ν = 12 - 72 K`.
`ray_nu` ties `nuRay` to the responses of the box determinants (`R12.E12C.Reader.Response`,
#myb5v7uu-m61s2n). `k_F = 1`; `k` wave number, `m` screening wave number.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R14.E14C.Reg R14.E14C.Ends R3.E3L.Ray R16.Y16C.Ends

noncomputable section

set_option maxHeartbeats 800000

namespace R16.Y16C.Speed

/-! ### Reader's form -/

theorem F_def (c : ℝ) : F c = 1 / 36 + 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 / (1 + c ^ 2 * t ^ 2) :=
  rfl

/-- The coefficient `ν` in the limit along `k = c m` for Yukawa screening: `81 ν = 12 - 72 F c`. -/
def nuRay (c : ℝ) : ℝ := (12 - 72 * F c) / 81

/-! ### (3) Yukawa: both rates, valid for every `c > 0` -/

theorem yukawa_far {c : ℝ} (c0 : 0 < c) :
    π / (12 * c) - (2 + 3 * log (1 + c ^ 2)) / (12 * c ^ 2) ≤ F c - 1 / 36 ∧
      F c - 1 / 36 ≤ π / (12 * c) := by
  have i1 : Continuous fun t : ℝ => 1 / (1 + c ^ 2 * t ^ 2) :=
    continuous_const.div (by fun_prop) fun t => (den c t).ne'
  have i2 : Continuous fun t : ℝ => t / (1 + c ^ 2 * t ^ 2) :=
    continuous_id.div (by fun_prop) fun t => (den c t).ne'
  have up := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (ii c 0 1)
    (i1.intervalIntegrable 0 1) fun t ht => by
      refine div_le_div_of_nonneg_right ?_ (den c t).le
      exact pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
  have lo := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((i1.intervalIntegrable 0 1).sub ((i2.intervalIntegrable 0 1).const_mul 3)) (ii c 0 1)
    fun t ht => by
      have e : 1 / (1 + c ^ 2 * t ^ 2) - 3 * (t / (1 + c ^ 2 * t ^ 2))
          = (1 - 3 * t) / (1 + c ^ 2 * t ^ 2) := by ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (den c t).le
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 3 - t by linarith [ht.2])]
  rw [intervalIntegral.integral_sub (i1.intervalIntegrable 0 1)
    ((i2.intervalIntegrable 0 1).const_mul 3), intervalIntegral.integral_const_mul, den_int c0.ne',
    lin_int c0.ne'] at lo
  rw [den_int c0.ne'] at up
  have a1 : arctan c ≤ π / 2 := (arctan_lt_pi_div_two c).le
  have a2 : π / 2 - 1 / c ≤ arctan c := by
    have h := arctan_inv_of_pos c0
    have z : arctan c⁻¹ ≤ c⁻¹ := by
      have p : 0 ≤ arctan c⁻¹ := by
        rw [← arctan_zero]; exact arctan_strictMono.monotone (inv_nonneg.2 c0.le)
      have := le_tan p (arctan_lt_pi_div_two _)
      rwa [tan_arctan] at this
    rw [one_div]; linarith
  have d : F c - 1 / 36 = 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 / (1 + c ^ 2 * t ^ 2) := by
    unfold F; ring
  have u := up.trans (div_le_div_of_nonneg_right a1 c0.le)
  have l := (sub_le_sub_right (div_le_div_of_nonneg_right a2 c0.le) _).trans lo
  rw [d]
  constructor
  · have e : π / (12 * c) - (2 + 3 * log (1 + c ^ 2)) / (12 * c ^ 2)
        = 1 / 6 * ((π / 2 - 1 / c) / c - 3 * (log (1 + c ^ 2) / (2 * c ^ 2))) := by
      field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left l (by norm_num)
  · have e : π / (12 * c) = 1 / 6 * ((π / 2) / c) := by field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left u (by norm_num)

theorem yukawa_near (c : ℝ) :
    c ^ 2 / 360 - c ^ 4 / 1680 ≤ 5 / 72 - F c ∧ 5 / 72 - F c ≤ c ^ 2 / 360 := by
  have d : 5 / 72 - F c
      = 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (c ^ 2 * t ^ 2 / (1 + c ^ 2 * t ^ 2)) := by
    rw [F_alt]; ring
  have im : IntervalIntegrable
      (fun t : ℝ => (1 - t) ^ 3 * (c ^ 2 * t ^ 2 / (1 + c ^ 2 * t ^ 2))) volume 0 1 := by
    refine Continuous.intervalIntegrable (Continuous.mul (by fun_prop) ?_) _ _
    exact (by fun_prop : Continuous fun t : ℝ => c ^ 2 * t ^ 2).div (by fun_prop)
      fun t => (den c t).ne'
  have iu : IntervalIntegrable (fun t : ℝ => c ^ 2 * ((1 - t) ^ 3 * t ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => c ^ 2 * ((1 - t) ^ 3 * t ^ 2)).intervalIntegrable _ _
  have il : IntervalIntegrable (fun t : ℝ => c ^ 4 * ((1 - t) ^ 3 * t ^ 4)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => c ^ 4 * ((1 - t) ^ 3 * t ^ 4)).intervalIntegrable _ _
  have up := intervalIntegral.integral_mono_on zero_le_one im iu fun t ht => by
    have h0 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith [ht.2]) 3
    have q : c ^ 2 * t ^ 2 / (1 + c ^ 2 * t ^ 2) ≤ c ^ 2 * t ^ 2 :=
      div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
    exact (mul_le_mul_of_nonneg_left q h0).trans_eq (by ring)
  have lo := intervalIntegral.integral_mono_on zero_le_one (iu.sub il) im fun t ht => by
    have h0 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith [ht.2]) 3
    have q : c ^ 2 * t ^ 2 - c ^ 4 * t ^ 4 ≤ c ^ 2 * t ^ 2 / (1 + c ^ 2 * t ^ 2) := by
      rw [le_div_iff₀ (den c t)]
      nlinarith [pow_nonneg (mul_nonneg (sq_nonneg c) (sq_nonneg t)) 3]
    exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left q h0)
  rw [intervalIntegral.integral_const_mul, sq_int] at up
  rw [intervalIntegral.integral_sub iu il, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, sq_int, four_int] at lo
  rw [d]
  constructor <;> linarith

/-- The two constants: `π/12` and `1/360`. -/
theorem yukawa_rates :
    Tendsto (fun c => c * (F c - 1 / 36)) atTop (𝓝 (π / 12)) ∧
      Tendsto (fun c => (5 / 72 - F c) / c ^ 2) (𝓝[>] 0) (𝓝 (1 / 360)) := by
  constructor
  · have l1 : Tendsto (fun c : ℝ => c⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have l2 : Tendsto (fun c : ℝ => log c / c) atTop (𝓝 0) := by
      have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using this
    have err : Tendsto (fun c : ℝ => (2 + 3 * log (1 + c ^ 2)) / (12 * c)) atTop (𝓝 0) := by
      have up : Tendsto (fun c : ℝ => (2 + 3 * log 2) / 12 * c⁻¹ + 1 / 2 * (log c / c)) atTop
          (𝓝 0) := by
        have := (l1.const_mul ((2 + 3 * log 2) / 12)).add (l2.const_mul (1 / 2))
        rwa [mul_zero, mul_zero, add_zero] at this
      refine squeeze_zero' ?_ ?_ up
      · filter_upwards [eventually_ge_atTop 1] with c hc
        have : 0 ≤ log (1 + c ^ 2) := log_nonneg (by nlinarith)
        positivity
      · filter_upwards [eventually_ge_atTop 1] with c hc
        have c0 : 0 < c := by linarith
        have h : log (1 + c ^ 2) ≤ log 2 + 2 * log c := by
          have : log (2 * c ^ 2) = log 2 + 2 * log c := by
            rw [log_mul two_ne_zero (pow_ne_zero 2 c0.ne'), log_pow]; norm_num
          rw [← this]
          exact log_le_log (by positivity) (by nlinarith)
        have e : (2 + 3 * log 2) / 12 * c⁻¹ + 1 / 2 * (log c / c)
            = (2 + 3 * (log 2 + 2 * log c)) / (12 * c) := by field_simp; ring
        rw [e]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have low := (tendsto_const_nhds (x := π / 12)).sub err
    rw [sub_zero] at low
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with c c0
      have := mul_le_mul_of_nonneg_left (yukawa_far c0).1 c0.le
      refine Eq.trans_le ?_ this
      field_simp
    · filter_upwards [eventually_gt_atTop 0] with c c0
      have := mul_le_mul_of_nonneg_left (yukawa_far c0).2 c0.le
      refine this.trans_eq ?_
      field_simp
  · have low : Tendsto (fun c : ℝ => 1 / 360 - c ^ 2 / 1680) (𝓝[>] 0) (𝓝 (1 / 360)) := by
      have : Tendsto (fun c : ℝ => 1 / 360 - c ^ 2 / 1680) (𝓝 0) (𝓝 (1 / 360 - 0 ^ 2 / 1680)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [show (1 : ℝ) / 360 - 0 ^ 2 / 1680 = 1 / 360 by norm_num] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with c (c0 : 0 < c)
      rw [le_div_iff₀ (pow_pos c0 2)]
      refine Eq.trans_le ?_ (yukawa_near c).1
      ring
    · filter_upwards [self_mem_nhdsWithin] with c (c0 : 0 < c)
      rw [div_le_iff₀ (pow_pos c0 2)]
      exact (yukawa_near c).2.trans_eq (by ring)

/-! ### The same in `ν`, and (4) the corollary -/

theorem nu_far {c : ℝ} (c0 : 0 < c) :
    2 * π / (27 * c) - 2 * (2 + 3 * log (1 + c ^ 2)) / (27 * c ^ 2) ≤ 10 / 81 - nuRay c ∧
      10 / 81 - nuRay c ≤ 2 * π / (27 * c) := by
  obtain ⟨a, b⟩ := yukawa_far c0
  have e : 10 / 81 - nuRay c = 8 / 9 * (F c - 1 / 36) := by unfold nuRay; ring
  have e1 : 2 * π / (27 * c) - 2 * (2 + 3 * log (1 + c ^ 2)) / (27 * c ^ 2)
      = 8 / 9 * (π / (12 * c) - (2 + 3 * log (1 + c ^ 2)) / (12 * c ^ 2)) := by field_simp; ring
  have e2 : 2 * π / (27 * c) = 8 / 9 * (π / (12 * c)) := by field_simp; ring
  rw [e]
  exact ⟨e1.trans_le (by linarith), le_trans (by linarith) e2.symm.le⟩

theorem nu_near (c : ℝ) :
    c ^ 2 / 405 - c ^ 4 / 1890 ≤ nuRay c - 7 / 81 ∧ nuRay c - 7 / 81 ≤ c ^ 2 / 405 := by
  obtain ⟨a, b⟩ := yukawa_near c
  have e : nuRay c - 7 / 81 = 8 / 9 * (5 / 72 - F c) := by unfold nuRay; ring
  rw [e]
  constructor <;> linarith

/-- **Which value to use, to within `δ`.** -/
theorem within {δ : ℝ} (δ0 : 0 < δ) :
    (∀ c, 1 / (4 * δ) ≤ c → |nuRay c - 10 / 81| < δ) ∧
      ∀ c, 0 < c → c ≤ 20 * √δ → |nuRay c - 7 / 81| < δ := by
  constructor
  · intro c h
    have c0 : 0 < c := lt_of_lt_of_le (by positivity) h
    obtain ⟨-, b⟩ := nu_far c0
    have pos : 0 ≤ 10 / 81 - nuRay c := by
      have := (F_bounds c0.le).1
      unfold nuRay; linarith
    rw [abs_sub_comm, abs_of_nonneg pos]
    refine b.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h
    nlinarith [pi_lt_d2]
  · intro c c0 h
    have pos : 0 ≤ nuRay c - 7 / 81 := by
      have := (F_bounds c0.le).2
      unfold nuRay; linarith
    rw [abs_of_nonneg pos]
    refine (nu_near c).2.trans_lt ?_
    have s : √δ ^ 2 = δ := sq_sqrt δ0.le
    have : c ^ 2 ≤ (20 * √δ) ^ 2 := pow_le_pow_left₀ c0.le h 2
    rw [mul_pow, s] at this
    linarith

/-- **`nuRay c` is the limit along `k = c m` of the coefficient of the box determinants.** `X1`, `X0` are
the infinite-volume responses and `κ₀`, `ν` the objects of `R12.E12C.Reader.gradient_coefficient`. -/
theorem ray_nu (X1 X0 : ℝ → ℝ → ℝ)
    (hX : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → R12.E12C.Reader.Response k m (X1 k m) (X0 k m)) :
    ∃ κ₀ : ℝ → ℝ,
    (∀ m, 0 < m → m < 1 → Tendsto (fun k => X1 k m / X0 k m ^ 2) (𝓝[>] 0) (𝓝 (κ₀ m))) ∧
    ∀ ν : ℝ → ℝ → ℝ, (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m →
      -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4) = (X1 k m / X0 k m ^ 2 - κ₀ m) / 4) →
    ∀ c : ℝ, 0 < c → Tendsto (fun m => ν (c * m) m) (𝓝[>] 0) (𝓝 (nuRay c)) := by
  obtain ⟨κ₀, hκ, h⟩ := R12.E12C.Reader.gradient_coefficient X1 X0 hX
  refine ⟨κ₀, hκ, fun ν hν c c0 => ?_⟩
  obtain ⟨-, -, -, -, H⟩ := h ν hν
  have t : Tendsto (fun m : ℝ => (c * m, m)) (𝓝[>] 0) (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) := by
    have x : Continuous fun m : ℝ => (c * m, m) := by fun_prop
    have y := x.tendsto 0
    rw [mul_zero] at y
    refine tendsto_nhdsWithin_iff.2 ⟨y.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with m hm
    exact ⟨mul_pos c0 hm, hm⟩
  have r : Tendsto (fun m => R11.E11.Final.K (c * m) m) (𝓝[>] 0) (𝓝 (F c)) := yukawa_ray c0
  have s := (((H.comp t).add ((r.const_mul 72).const_sub 12)).div_const 81)
  rw [zero_add] at s
  refine s.congr fun m => ?_
  simp only [Function.comp_apply]
  ring

/-! ### Witnesses and known values -/

theorem yukawa_far_nonvacuous : ∃ c : ℝ, 0 < c := ⟨1, one_pos⟩

theorem nu_far_nonvacuous : ∃ c : ℝ, 0 < c := ⟨1, one_pos⟩

theorem within_nonvacuous : ∃ δ : ℝ, 0 < δ := ⟨1, one_pos⟩

theorem ray_nu_nonvacuous : ∃ X1 X0 : ℝ → ℝ → ℝ,
    ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → R12.E12C.Reader.Response k m (X1 k m) (X0 k m) :=
  R12.E12C.Reader.gradient_coefficient_nonvacuous

theorem yukawa_far_instance :
    π / (12 * 100) - (2 + 3 * log (1 + 100 ^ 2)) / (12 * 100 ^ 2) ≤ F 100 - 1 / 36 ∧
      F 100 - 1 / 36 ≤ π / (12 * 100) := yukawa_far (by norm_num)

theorem yukawa_near_instance : (1 / 10 : ℝ) ^ 2 / 360 - (1 / 10) ^ 4 / 1680 ≤ 5 / 72 - F (1 / 10) ∧
    5 / 72 - F (1 / 10) ≤ (1 / 10) ^ 2 / 360 := yukawa_near _

theorem nu_far_instance :
    2 * π / (27 * 100) - 2 * (2 + 3 * log (1 + 100 ^ 2)) / (27 * 100 ^ 2) ≤ 10 / 81 - nuRay 100 ∧
      10 / 81 - nuRay 100 ≤ 2 * π / (27 * 100) := nu_far (by norm_num)

theorem nu_near_instance : nuRay 0 = 7 / 81 := by
  have h := nu_near 0
  norm_num at h
  linarith [h.1, h.2]

/-- Within `1/1000` of `10/81` from `c = 250` on; within `1/1000` of `7/81` at `c = 1/2`. -/
theorem within_instance : |nuRay 250 - 10 / 81| < 1 / 1000 ∧ |nuRay (1 / 2) - 7 / 81| < 1 / 1000 := by
  have h := within (δ := 1 / 1000) (by norm_num)
  refine ⟨h.1 250 (by norm_num), h.2 _ (by norm_num) ?_⟩
  have s : (1 / 40 : ℝ) ≤ √(1 / 1000) := le_sqrt_of_sq_le (by norm_num)
  linarith

theorem ray_nu_instance : ∃ ν : ℝ → ℝ → ℝ,
    Tendsto (fun m => ν (1 * m) m) (𝓝[>] 0) (𝓝 (nuRay 1)) := by
  obtain ⟨X1, X0, hX⟩ := ray_nu_nonvacuous
  obtain ⟨κ₀, -, h⟩ := ray_nu X1 X0 hX
  refine ⟨fun k m => -(8 / (9 * π)) * ((X1 k m / X0 k m ^ 2 - κ₀ m) / k ^ 2), ?_⟩
  exact h (fun k m => -(8 / (9 * π)) * ((X1 k m / X0 k m ^ 2 - κ₀ m) / k ^ 2))
    (fun k m k0 _ _ => by have := pi_pos; field_simp; ring) 1 one_pos

end R16.Y16C.Speed

open R16.Y16C.Speed
#check @yukawa_far
#check @yukawa_near
#check @yukawa_rates
#check @nu_far
#check @nu_near
#check @within
#check @ray_nu
#print axioms yukawa_far
#print axioms yukawa_near
#print axioms yukawa_rates
#print axioms nu_far
#print axioms nu_near
#print axioms within
#print axioms ray_nu