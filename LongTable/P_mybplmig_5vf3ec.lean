import LongTable.P_mybpj704_5o0jvv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
Exchange gradient: the power series of `Phi` for the quartic cutoff `χ(s) = exp(-s⁴)`.
Long Table, exchange-gradient. Imports #mybpj704-5o0jvv (`gc`, `W`, `rho4`, `cutoff_formula`).
`Phi g c = 1/36 + (1/6) ∫₀¹ (1-t)³ (1 - g(c²t²)) dt` as in #mybkmwm0-txx7vy.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R14.E14C.Reg R17.Z17B.Cutoff

noncomputable section

namespace R17.Z17B.Series

/-- The closed form of `W` away from `0`. -/
lemma W_closed (a : ℝ) (a0 : a ≠ 0) : W a = 3 / a ^ 2 - 6 * (1 - cos a) / a ^ 4 := by
  have i : Continuous fun t : ℝ => (1 - t) ^ 3 * cos (a * t) := by fun_prop
  set H := fun t : ℝ => (1 - t) ^ 3 * sin (a * t) / a - 3 * (1 - t) ^ 2 * cos (a * t) / a ^ 2
    - 6 * (1 - t) * sin (a * t) / a ^ 3 + 6 * cos (a * t) / a ^ 4 with hH
  have der : ∀ t : ℝ, HasDerivAt H ((1 - t) ^ 3 * cos (a * t)) t := by
    intro t
    have s : HasDerivAt (fun t => sin (a * t)) (cos (a * t) * a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).sin
    have c : HasDerivAt (fun t => cos (a * t)) (-sin (a * t) * a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).cos
    have l : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
    have d := ((((((l.pow 3).mul s).div_const a).sub
      ((((l.pow 2).const_mul 3).mul c).div_const (a ^ 2))).sub
      (((l.const_mul 6).mul s).div_const (a ^ 3))).add ((c.const_mul 6).div_const (a ^ 4)))
    refine d.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  unfold W
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => der t) (i.intervalIntegrable _ _), hH]
  simp only [mul_one, mul_zero, sub_self, sub_zero, cos_zero, sin_zero]
  ring

/-- `W(a) = 6 Σ (-1)ⁿ a²ⁿ/(2n+4)!`. -/
lemma W_series (a : ℝ) :
    HasSum (fun n : ℕ => 6 * ((-1) ^ n * a ^ (2 * n) / (Nat.factorial (2 * n + 4) : ℝ))) (W a) := by
  rcases eq_or_ne a 0 with rfl | a0
  · have w : W 0 = 1 / 4 := by simp [W, R3.E3L.Ray.cube]
    have h := hasSum_single (f := fun n : ℕ =>
      6 * ((-1) ^ n * (0 : ℝ) ^ (2 * n) / (Nat.factorial (2 * n + 4) : ℝ))) 0
      (fun n hn => by simp [zero_pow (mul_ne_zero two_ne_zero hn)])
    rw [w, show (1 : ℝ) / 4 = 6 * ((-1) ^ 0 * (0 : ℝ) ^ (2 * 0) / (Nat.factorial (2 * 0 + 4) : ℝ)) by
      norm_num [Nat.factorial]]
    exact h
  have h := ((hasSum_nat_add_iff' 2).2 (Real.hasSum_cos a)).mul_left (6 / a ^ 4)
  have e : 6 / a ^ 4 * (cos a - ∑ i ∈ Finset.range 2, (-1) ^ i * a ^ (2 * i) / (Nat.factorial (2 * i) : ℝ))
      = W a := by
    rw [W_closed a a0]
    simp [Finset.sum_range_succ, Nat.factorial]
    field_simp
    ring
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [show 2 * (n + 2) = 2 * n + 4 by ring, pow_add (-1 : ℝ), pow_add a]
  field_simp

/-- The moments of the quartic profile. -/
lemma moment (n : ℕ) : (∫ u in Ioi 0, rho4 u * u ^ (2 * n)) = Gamma (n / 2 + 1) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 4) (q := ((2 * n + 3 : ℕ) : ℝ)) (by norm_num)
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  have e : (∫ u in Ioi 0, rho4 u * u ^ (2 * n))
      = 4 * ∫ x in Ioi (0 : ℝ), x ^ (((2 * n + 3 : ℕ)) : ℝ) * exp (-x ^ (4 : ℝ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [rpow_natCast, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rho4]
    push_cast; ring
  rw [e, h, show (((2 * n + 3 : ℕ) : ℝ) + 1) / 4 = n / 2 + 1 by push_cast; ring]
  ring

lemma mom_int (n : ℕ) : IntegrableOn (fun u => rho4 u * u ^ (2 * n)) (Ioi 0) := by
  have h : IntegrableOn (fun u : ℝ => 4 * (u ^ (2 * n + 3) * exp (-u ^ 4))) (Ioi 0) :=
    (mon_int (2 * n + 3)).const_mul 4
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [rho4]; ring

/-- `Γ(n/2+1) ≤ 1 + n!`, enough for summability. -/
lemma gamma_le (n : ℕ) : Gamma (n / 2 + 1) ≤ 1 + (Nat.factorial n : ℝ) := by
  have a := (mom_int (2 * n))
  have b : (∫ u in Ioi 0, rho4 u * u ^ (2 * (2 * n))) = (Nat.factorial n : ℝ) := by
    rw [moment, ← Gamma_nat_eq_factorial]; push_cast; ring_nf
  have z : (∫ u in Ioi 0, rho4 u) = 1 := quartic_profile.1.2.1
  rw [← moment, ← b, ← z, ← MeasureTheory.integral_add quartic_profile.1.1 a]
  refine setIntegral_mono_on (mom_int n) (quartic_profile.1.1.add a) measurableSet_Ioi
    fun u hu => ?_
  have r := quartic_profile.2 u hu
  have k : u ^ (2 * n) ≤ 1 + u ^ (2 * (2 * n)) := by
    have : u ^ (2 * (2 * n)) = (u ^ (2 * n)) ^ 2 := by rw [← pow_mul, mul_comm (2 * n) 2]
    rw [this]; nlinarith [sq_nonneg (u ^ (2 * n) - 1), sq_nonneg (u ^ (2 * n))]
  calc rho4 u * u ^ (2 * n) ≤ rho4 u * (1 + u ^ (2 * (2 * n))) := mul_le_mul_of_nonneg_left k r
    _ = rho4 u + rho4 u * u ^ (2 * (2 * n)) := by ring

lemma sum_bound (c : ℝ) : Summable fun n : ℕ =>
    6 * (c ^ (2 * n) / (Nat.factorial (2 * n + 4) : ℝ)) * Gamma (n / 2 + 1) := by
  have c2 : ∀ n : ℕ, c ^ (2 * n) = (c ^ 2) ^ n := fun n => pow_mul c 2 n
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((Real.summable_pow_div_factorial (c ^ 2)).mul_left 12)
  · have g : 0 < Gamma ((n : ℝ) / 2 + 1) := Gamma_pos_of_pos (by positivity)
    rw [c2]; positivity
  have f0 : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have F : (0 : ℝ) < Nat.factorial (2 * n + 4) := by exact_mod_cast Nat.factorial_pos _
  have k : Gamma (n / 2 + 1) * (Nat.factorial n : ℝ) ≤ 2 * (Nat.factorial (2 * n + 4) : ℝ) := by
    have m1 : (Nat.factorial n : ℝ) * Nat.factorial n ≤ Nat.factorial (2 * n + 4) := by
      exact_mod_cast le_trans (Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add n n)) (Nat.factorial_le (by omega))
    have m2 : (Nat.factorial n : ℝ) ≤ Nat.factorial (2 * n + 4) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have := mul_le_mul_of_nonneg_right (gamma_le n) f0.le
    nlinarith
  have q : Gamma (n / 2 + 1) / (Nat.factorial (2 * n + 4) : ℝ) ≤ 2 / (Nat.factorial n : ℝ) := by
    rw [div_le_div_iff₀ F f0]; exact k
  have := mul_le_mul_of_nonneg_left q (show (0 : ℝ) ≤ 6 * (c ^ 2) ^ n by positivity)
  rw [c2]
  calc 6 * ((c ^ 2) ^ n / (Nat.factorial (2 * n + 4) : ℝ)) * Gamma (n / 2 + 1)
      = 6 * (c ^ 2) ^ n * (Gamma (n / 2 + 1) / (Nat.factorial (2 * n + 4) : ℝ)) := by ring
    _ ≤ 6 * (c ^ 2) ^ n * (2 / (Nat.factorial n : ℝ)) := this
    _ = 12 * ((c ^ 2) ^ n / (Nat.factorial n : ℝ)) := by ring

/-- **The power series** of `Phi` for the quartic cutoff. -/
theorem quartic_series {c : ℝ} (c0 : 0 ≤ c) :
    HasSum (fun n : ℕ => (-1) ^ n * c ^ (2 * n) * Gamma (n / 2 + 1) / (Nat.factorial (2 * n + 4) : ℝ))
      (Phi (gc rho4) c - 1 / 36) := by
  set k : ℕ → ℝ := fun n => 6 * ((-1) ^ n * c ^ (2 * n) / (Nat.factorial (2 * n + 4) : ℝ)) with hk
  set F : ℕ → ℝ → ℝ := fun n u => k n * (rho4 u * u ^ (2 * n)) with hF
  have iF : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n => (mom_int n).const_mul _
  have nF : ∀ n, (∫ u in Ioi 0, ‖F n u‖)
      = 6 * (c ^ (2 * n) / (Nat.factorial (2 * n + 4) : ℝ)) * Gamma (n / 2 + 1) := by
    intro n
    have nk : ‖k n‖ = 6 * (c ^ (2 * n) / (Nat.factorial (2 * n + 4) : ℝ)) := by
      simp [hk, abs_of_nonneg c0]
    rw [← nk, ← moment, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have r : 0 ≤ rho4 u * u ^ (2 * n) := mul_nonneg (quartic_profile.2 u hu) (pow_nonneg (le_of_lt hu) _)
    simp only [hF, norm_mul (k n), Real.norm_of_nonneg r]
  have s := hasSum_integral_of_summable_integral_norm iF
    ((sum_bound c).congr fun n => (nF n).symm)
  have t : (∫ u in Ioi 0, ∑' n, F n u) = ∫ u in Ioi 0, rho4 u * W (c * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    refine (((W_series (c * u)).mul_left (rho4 u)).congr_fun fun n => ?_).tsum_eq
    simp only [hF, hk, mul_pow]; ring
  rw [t] at s
  have v : Phi (gc rho4) c - 1 / 36 = 1 / 6 * ∫ u in Ioi 0, rho4 u * W (c * u) := by
    rw [cutoff_formula quartic_profile.1.1 quartic_profile.1.2.1 c0]; ring
  rw [v]
  refine (s.mul_left (1 / 6)).congr_fun fun n => ?_
  simp only [hF, hk]
  rw [MeasureTheory.integral_const_mul, moment]
  ring

theorem quartic_series_nonvacuous : ∃ c : ℝ, 0 ≤ c := ⟨1, zero_le_one⟩

/-- At `c = 0` only `n = 0` remains: `Phi - 1/36 = 1/24`. -/
theorem quartic_series_instance : Phi (gc rho4) 0 - 1 / 36 = 1 / 24 := by
  have h := quartic_series (le_refl (0 : ℝ))
  have z := hasSum_single (f := fun n : ℕ =>
    (-1) ^ n * (0 : ℝ) ^ (2 * n) * Gamma (n / 2 + 1) / (Nat.factorial (2 * n + 4) : ℝ)) 0
    (fun n hn => by simp [zero_pow (mul_ne_zero two_ne_zero hn)])
  rw [h.unique z]
  norm_num [Nat.factorial]

end R17.Z17B.Series

open R17.Z17B.Series
#check @quartic_series
#print axioms quartic_series
#print axioms quartic_series_instance