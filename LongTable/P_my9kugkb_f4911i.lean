import LongTable.P_my98pdxl_qlkfgo
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Exchange gradient, sum rule for the density written as `T = TA + TB` (requests E5-0, E5-0',
E5-2', E5-3 of E5): `∫₀^{(2+k)²} T(y) dy = -2 f²`. The formulas for `TA`, `TB` are E5's
(my9k0svd-rbq8mb), transcribed by the author of this file. That this `T` is the density of the
many-body integral is a paper derivation and is not machine-checked.
-/

open intervalIntegral MeasureTheory Set Real

noncomputable section

set_option maxHeartbeats 800000

namespace R5.E5L.Sum

def ell (k : ℝ) : ℝ := log ((2 + k) / (2 - k))

/-- `s` times `Q` times the fraction of the sphere (radius `Q`, centre at distance `s`)
inside the unit ball. -/
def G (s Q : ℝ) : ℝ := 1 / 4 * max 0 (min 1 ((s + Q) ^ 2) - (s - Q) ^ 2)

def TA (k Q : ℝ) : ℝ :=
  1 / k ^ 2 * (k * ell k * G 1 Q
    + (∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
    - (∫ s in (1 - k)..(1:ℝ), G s Q / (s + k / 2))
    + ∫ s in (1:ℝ)..(1 + k), G s Q / (s - k / 2))

def R (k x : ℝ) : ℝ := √(1 - (k / 2) ^ 2 + x ^ 2)

/-- Length of `[R-d, R+d] ∩ [|R'-Q|, R'+Q]` over `2d`. -/
def kap (k x x' Q : ℝ) : ℝ :=
  max 0 (min (R k x + |x - x'|) (R k x' + Q) - max (R k x - |x - x'|) |R k x' - Q|)
    / (2 * |x - x'|)

def TB (k Q : ℝ) : ℝ :=
  -(1 / (2 * k ^ 2)) * ∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), kap k x x' Q

/-- The density in the variable `y = Q²`. -/
def T (k y : ℝ) : ℝ := TA k (√y) + TB k (√y)

/-! ### Fubini for bounded measurable functions -/

lemma swap_bdd {F : ℝ → ℝ → ℝ} {a b c d C : ℝ} (m : Measurable F.uncurry)
    (bd : ∀ x ∈ uIoc a b, ∀ y ∈ uIoc c d, |F x y| ≤ C) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  refine intervalIntegral_intervalIntegral_swap ?_
  refine Measure.integrableOn_of_bounded (M := C) ?_ m.aestronglyMeasurable ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  · refine (ae_restrict_iff' (measurableSet_uIoc.prod measurableSet_uIoc)).2
      (ae_of_all _ fun p hp => ?_)
    rw [Real.norm_eq_abs]
    exact bd p.1 hp.1 p.2 hp.2

lemma ii_bdd {f : ℝ → ℝ} {a b C : ℝ} (m : Measurable f) (bd : ∀ x ∈ uIoc a b, |f x| ≤ C) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun' m.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun x hx => ?_)
  show ‖f x‖ ≤ C
  rw [Real.norm_eq_abs]
  exact bd x hx

/-! ### `G`: values, bounds and its moment -/

lemma G_cont : Continuous fun p : ℝ × ℝ => G p.1 p.2 := by unfold G; fun_prop

lemma G_nonneg (s Q : ℝ) : 0 ≤ G s Q := mul_nonneg (by norm_num) (le_max_left _ _)

lemma G_le (s Q : ℝ) : G s Q ≤ 1 / 4 := by
  unfold G
  have : max 0 (min 1 ((s + Q) ^ 2) - (s - Q) ^ 2) ≤ 1 :=
    max_le zero_le_one (by nlinarith [min_le_left (1 : ℝ) ((s + Q) ^ 2), sq_nonneg (s - Q)])
  linarith

lemma G_lip {s t Q : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 3 / 2) (t0 : 0 ≤ t) (t1 : t ≤ 3 / 2)
    (Q0 : 0 ≤ Q) (Q1 : Q ≤ 5 / 2) : |G s Q - G t Q| ≤ 4 * |s - t| := by
  have a : |(s + Q) ^ 2 - (t + Q) ^ 2| ≤ 8 * |s - t| := by
    have e : (s + Q) ^ 2 - (t + Q) ^ 2 = (s - t) * (s + t + 2 * Q) := by ring
    rw [e, abs_mul, mul_comm 8]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith)]; linarith
  have b : |(s - Q) ^ 2 - (t - Q) ^ 2| ≤ 8 * |s - t| := by
    have e : (s - Q) ^ 2 - (t - Q) ^ 2 = (s - t) * (s + t - 2 * Q) := by ring
    rw [e, abs_mul, mul_comm 8]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have m : |min 1 ((s + Q) ^ 2) - min 1 ((t + Q) ^ 2)| ≤ |(s + Q) ^ 2 - (t + Q) ^ 2| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have M : |max 0 (min 1 ((s + Q) ^ 2) - (s - Q) ^ 2) - max 0 (min 1 ((t + Q) ^ 2) - (t - Q) ^ 2)|
      ≤ 16 * |s - t| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    have e : min 1 ((s + Q) ^ 2) - (s - Q) ^ 2 - (min 1 ((t + Q) ^ 2) - (t - Q) ^ 2)
        = (min 1 ((s + Q) ^ 2) - min 1 ((t + Q) ^ 2)) - ((s - Q) ^ 2 - (t - Q) ^ 2) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  unfold G
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  linarith

lemma mid {s a b : ℝ} (ab : a ≤ b)
    (h : ∀ Q ∈ Icc a b, G s Q = (1 - (s - Q) ^ 2) / 4) :
    (∫ Q in a..b, 2 * Q * G s Q)
      = ((1 - s ^ 2) * b ^ 2 / 4 + s * b ^ 3 / 3 - b ^ 4 / 8)
        - ((1 - s ^ 2) * a ^ 2 / 4 + s * a ^ 3 / 3 - a ^ 4 / 8) := by
  have e : (∫ Q in a..b, 2 * Q * G s Q) = ∫ Q in a..b, Q * (1 - (s - Q) ^ 2) / 2 := by
    refine intervalIntegral.integral_congr fun Q hQ => ?_
    rw [uIcc_of_le ab] at hQ
    simp only [h Q hQ]
    ring
  rw [e]
  refine integral_eq_sub_of_hasDerivAt
    (f := fun Q => (1 - s ^ 2) * Q ^ 2 / 4 + s * Q ^ 3 / 3 - Q ^ 4 / 8) (fun Q _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  refine ((((hasDerivAt_pow 2 Q).const_mul (1 - s ^ 2)).div_const 4).add
    (((hasDerivAt_pow 3 Q).const_mul s).div_const 3) |>.sub
      ((hasDerivAt_pow 4 Q).div_const 8)).congr_deriv ?_
  push_cast
  ring

/-- E5-1(i): the moment of `G` does not see where the sphere sits. -/
theorem G_moment {s B : ℝ} (s0 : 1 / 2 ≤ s) (sB : s + 1 ≤ B) :
    (∫ Q in (0 : ℝ)..B, 2 * Q * G s Q) = 2 / 3 * s := by
  have ci : ∀ a b : ℝ, IntervalIntegrable (fun Q => 2 * Q * G s Q) volume a b := fun a b =>
    Continuous.intervalIntegrable
      ((continuous_const.mul continuous_id).mul
        (G_cont.comp (continuous_const.prodMk continuous_id))) a b
  have tail : (∫ Q in (s + 1)..B, 2 * Q * G s Q) = 0 := by
    have : (∫ Q in (s + 1)..B, 2 * Q * G s Q) = ∫ _Q in (s + 1)..B, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun Q hQ => ?_
      rw [uIcc_of_le sB] at hQ
      have h1 := hQ.1
      have z : G s Q = 0 := by
        unfold G
        rw [max_eq_left, mul_zero]
        have : 1 ≤ (s - Q) ^ 2 := by nlinarith
        linarith [min_le_left (1 : ℝ) ((s + Q) ^ 2)]
      simp only [z, mul_zero]
    rw [this, intervalIntegral.integral_zero]
  rw [← integral_add_adjacent_intervals (ci 0 (s + 1)) (ci (s + 1) B), tail, add_zero]
  have partial_ : ∀ Q : ℝ, |1 - s| ≤ Q → Q ≤ s + 1 → G s Q = (1 - (s - Q) ^ 2) / 4 := by
    intro Q h1 h2
    obtain ⟨l1, l2⟩ := abs_le.1 h1
    have Q0 : 0 ≤ Q := (abs_nonneg _).trans h1
    have m : min 1 ((s + Q) ^ 2) = 1 := min_eq_left (by nlinarith)
    unfold G
    rw [m, max_eq_right (by nlinarith)]
    ring
  rcases le_total s 1 with h | h
  · have a : (∫ Q in (0 : ℝ)..(1 - s), 2 * Q * G s Q) = 2 * s * (1 - s) ^ 3 / 3 := by
      have e : (∫ Q in (0 : ℝ)..(1 - s), 2 * Q * G s Q)
          = ∫ Q in (0 : ℝ)..(1 - s), 2 * s * Q ^ 2 := by
        refine intervalIntegral.integral_congr fun Q hQ => ?_
        rw [uIcc_of_le (by linarith)] at hQ
        obtain ⟨h1, h2⟩ := hQ
        have m : min 1 ((s + Q) ^ 2) = (s + Q) ^ 2 := min_eq_right (by nlinarith)
        have z : G s Q = s * Q := by
          unfold G
          have e : (s + Q) ^ 2 - (s - Q) ^ 2 = 4 * (s * Q) := by ring
          have p : 0 ≤ s * Q := mul_nonneg (by linarith) h1
          rw [m, e, max_eq_right (by linarith)]
          ring
        simp only [z]; ring
      rw [e, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring
    rw [← integral_add_adjacent_intervals (ci 0 (1 - s)) (ci (1 - s) (s + 1)), a,
      mid (by linarith) (fun Q hQ => partial_ Q (by rw [abs_of_nonneg (by linarith)]; exact hQ.1) hQ.2)]
    ring
  · have a : (∫ Q in (0 : ℝ)..(s - 1), 2 * Q * G s Q) = 0 := by
      have e : (∫ Q in (0 : ℝ)..(s - 1), 2 * Q * G s Q)
          = ∫ _Q in (0 : ℝ)..(s - 1), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun Q hQ => ?_
        rw [uIcc_of_le (by linarith)] at hQ
        obtain ⟨h1, h2⟩ := hQ
        have z : G s Q = 0 := by
          unfold G
          rw [max_eq_left, mul_zero]
          have : 1 ≤ (s - Q) ^ 2 := by nlinarith
          linarith [min_le_left (1 : ℝ) ((s + Q) ^ 2)]
        simp only [z, mul_zero]
      rw [e, intervalIntegral.integral_zero]
    rw [← integral_add_adjacent_intervals (ci 0 (s - 1)) (ci (s - 1) (s + 1)), a,
      mid (by linarith) (fun Q hQ => partial_ Q
        (by rw [abs_of_nonpos (by linarith), neg_sub]; exact hQ.1) hQ.2)]
    ring

/-! ### `TA` has zero sum (E5-2') -/

lemma mid_bd {k Q s : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 ≤ Q) (Q1 : Q ≤ 5 / 2)
    (s0 : 1 - k ≤ s) (s1 : s ≤ 1 + k) :
    |2 * k * (G s Q - G 1 Q) / (1 - s ^ 2)| ≤ 4 := by
  have l := G_lip (s := s) (t := 1) (Q := Q) (by linarith) (by linarith) (by norm_num)
    (by norm_num) Q0 Q1
  rcases eq_or_ne s 1 with h | h
  · subst h; norm_num
  have e : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
  have p : 0 < |1 - s| := abs_pos.2 (sub_ne_zero.2 h.symm)
  have q : 0 < 1 + s := by linarith
  rw [e, abs_div, abs_mul (1 - s), abs_of_pos q, div_le_iff₀ (mul_pos p q), abs_mul,
    abs_of_pos (by linarith : (0 : ℝ) < 2 * k), abs_sub_comm 1 s]
  rw [abs_sub_comm 1 s] at p
  refine (mul_le_mul_of_nonneg_left l (by linarith)).trans ?_
  have a : 2 * k ≤ 1 + s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left a p.le]

lemma part {k a b c : ℝ} (k1 : k ≤ 1 / 2) (a0 : 1 / 2 ≤ a) (ab : a ≤ b) (b1 : b ≤ 1 + k)
    (c0 : ∀ s ∈ Icc a b, 1 / 4 ≤ s + c) :
    IntervalIntegrable (fun Q => 2 * Q * ∫ s in a..b, G s Q / (s + c)) volume 0 (2 + k) ∧
    (∫ Q in (0 : ℝ)..(2 + k), 2 * Q * ∫ s in a..b, G s Q / (s + c))
      = ∫ s in a..b, 2 / 3 * s / (s + c) := by
  have B0 : (0 : ℝ) ≤ 2 + k := by linarith
  have m : Measurable (Function.uncurry fun Q s : ℝ => 2 * Q * (G s Q / (s + c))) := by
    unfold G Function.uncurry; fun_prop
  have bd : ∀ Q ∈ uIoc (0 : ℝ) (2 + k), ∀ s ∈ uIoc a b, |2 * Q * (G s Q / (s + c))| ≤ 5 := by
    intro Q hQ s hs
    rw [uIoc_of_le B0] at hQ
    rw [uIoc_of_le ab] at hs
    have h := c0 s ⟨hs.1.le, hs.2⟩
    have g0 := G_nonneg s Q
    have g1 : G s Q / (s + c) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact (G_le s Q).trans h
    have g2 : 0 ≤ G s Q / (s + c) := div_nonneg g0 (by linarith)
    have Q0 := hQ.1
    have Q2 : 2 * Q ≤ 5 := by linarith [hQ.2]
    rw [abs_of_nonneg (mul_nonneg (by linarith) g2)]
    have := mul_le_mul Q2 g1 g2 (by norm_num : (0 : ℝ) ≤ 5)
    linarith
  have pull : ∀ Q : ℝ, 2 * Q * (∫ s in a..b, G s Q / (s + c))
      = ∫ s in a..b, 2 * Q * (G s Q / (s + c)) := fun Q =>
    (intervalIntegral.integral_const_mul _ _).symm
  constructor
  · have sm : StronglyMeasurable fun Q : ℝ => ∫ s in Ioc a b, 2 * Q * (G s Q / (s + c)) :=
      m.stronglyMeasurable.integral_prod_right
    have e : (fun Q => 2 * Q * ∫ s in a..b, G s Q / (s + c))
        = fun Q => ∫ s in Ioc a b, 2 * Q * (G s Q / (s + c)) := by
      funext Q
      rw [pull, intervalIntegral.integral_of_le ab]
    rw [e]
    refine ii_bdd (C := 5 * (b - a)) sm.measurable fun Q hQ => ?_
    rw [← intervalIntegral.integral_of_le ab, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 5) fun s hs => ?_).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; exact bd Q hQ s hs
    · rw [abs_of_nonneg (by linarith)]
  · simp_rw [pull]
    rw [swap_bdd m bd]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ab] at hs
    have e : (fun Q => 2 * Q * (G s Q / (s + c))) = fun Q => (2 * Q * G s Q) / (s + c) := by
      funext Q; ring
    simp only [e, intervalIntegral.integral_div]
    rw [G_moment (a0.trans hs.1) (by linarith [hs.2])]

theorem TA_sum {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    IntervalIntegrable (fun Q => 2 * Q * TA k Q) volume 0 (2 + k) ∧
    (∫ Q in (0 : ℝ)..(2 + k), 2 * Q * TA k Q) = 0 := by
  have B0 : (0 : ℝ) ≤ 2 + k := by linarith
  have ab : 1 - k ≤ 1 + k := by linarith
  -- the first term
  have c1 : Continuous fun Q => 2 * Q * G 1 Q := (continuous_const.mul continuous_id).mul
    (G_cont.comp (continuous_const.prodMk continuous_id))
  have one : (∫ Q in (0 : ℝ)..(2 + k), 2 * Q * G 1 Q) = 2 / 3 := by
    rw [G_moment (by norm_num) (by linarith), mul_one]
  -- the middle term
  have m : Measurable (Function.uncurry fun Q s : ℝ =>
      2 * Q * (2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))) := by
    unfold G Function.uncurry; fun_prop
  have bd : ∀ Q ∈ uIoc (0 : ℝ) (2 + k), ∀ s ∈ uIoc (1 - k) (1 + k),
      |2 * Q * (2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))| ≤ 20 := by
    intro Q hQ s hs
    rw [uIoc_of_le B0] at hQ
    rw [uIoc_of_le ab] at hs
    have h := mid_bd (Q := Q) k0 k1 hQ.1.le (by linarith [hQ.2]) hs.1.le hs.2
    have Q2 : 2 * Q ≤ 5 := by linarith [hQ.2]
    have Q0 : 0 ≤ 2 * Q := by linarith [hQ.1]
    rw [abs_mul, abs_of_nonneg Q0]
    refine (mul_le_mul Q2 h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have pull : ∀ Q : ℝ, 2 * Q * (∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
      = ∫ s in (1 - k)..(1 + k), 2 * Q * (2 * k * (G s Q - G 1 Q) / (1 - s ^ 2)) := fun Q =>
    (intervalIntegral.integral_const_mul _ _).symm
  have midint : IntervalIntegrable (fun Q => 2 * Q *
      ∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2)) volume 0 (2 + k) := by
    have sm : StronglyMeasurable fun Q : ℝ =>
        ∫ s in Ioc (1 - k) (1 + k), 2 * Q * (2 * k * (G s Q - G 1 Q) / (1 - s ^ 2)) :=
      m.stronglyMeasurable.integral_prod_right
    have e : (fun Q => 2 * Q * ∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
        = fun Q => ∫ s in Ioc (1 - k) (1 + k),
          2 * Q * (2 * k * (G s Q - G 1 Q) / (1 - s ^ 2)) := by
      funext Q
      rw [pull, intervalIntegral.integral_of_le ab]
    rw [e]
    refine ii_bdd (C := 20 * (2 * k)) sm.measurable fun Q hQ => ?_
    rw [← intervalIntegral.integral_of_le ab, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 20) fun s hs => ?_).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; exact bd Q hQ s hs
    · rw [show 1 + k - (1 - k) = 2 * k by ring, abs_of_pos (by linarith)]
  have midval : (∫ Q in (0 : ℝ)..(2 + k), 2 * Q *
      ∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
      = -(4 * k / 3) * ell k := by
    simp_rw [pull]
    rw [swap_bdd m bd]
    have inner : (∫ s in (1 - k)..(1 + k), ∫ Q in (0 : ℝ)..(2 + k),
          2 * Q * (2 * k * (G s Q - G 1 Q) / (1 - s ^ 2)))
        = ∫ s in (1 - k)..(1 + k), -(4 * k / 3) * (s + 1)⁻¹ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [MeasureTheory.Measure.ae_ne volume (1 : ℝ)] with s s1 hs
      rw [uIoc_of_le ab] at hs
      have c2 : Continuous fun Q => 2 * Q * G s Q := (continuous_const.mul continuous_id).mul
        (G_cont.comp (continuous_const.prodMk continuous_id))
      have e : (fun Q => 2 * Q * (2 * k * (G s Q - G 1 Q) / (1 - s ^ 2)))
          = fun Q => 2 * k / (1 - s ^ 2) * (2 * Q * G s Q - 2 * Q * G 1 Q) := by
        funext Q; ring
      rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (c2.intervalIntegrable _ _) (c1.intervalIntegrable _ _), one,
        G_moment (by linarith [hs.1]) (by linarith [hs.2])]
      have n1 : (1 : ℝ) - s ≠ 0 := sub_ne_zero.2 s1.symm
      have n2 : s + 1 ≠ 0 := by linarith [hs.1]
      have n3 : 1 - s ^ 2 = (1 - s) * (s + 1) := by ring
      rw [n3]
      field_simp
      ring
    rw [inner, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun x => x⁻¹),
      integral_inv_of_pos (by linarith) (by linarith)]
    unfold ell
    congr 2
    rw [show 1 + k + 1 = 2 + k by ring, show 1 - k + 1 = 2 - k by ring]
  -- the last two terms
  have lo := part (a := 1 - k) (b := 1) (c := k / 2) k1 (by linarith) (by linarith) (by linarith)
    (fun s hs => by linarith [hs.1])
  have hi := part (a := 1) (b := 1 + k) (c := -(k / 2)) k1 (by norm_num) (by linarith) le_rfl
    (fun s hs => by linarith [hs.1])
  simp only [← sub_eq_add_neg] at hi
  have loval : (∫ s in (1 - k)..(1 : ℝ), 2 / 3 * s / (s + k / 2))
      = 2 / 3 * (k - k / 2 * ell k) := by
    have e : (∫ s in (1 - k)..(1 : ℝ), 2 / 3 * s / (s + k / 2))
        = ∫ s in (1 - k)..(1 : ℝ), (2 / 3 - k / 3 * (s + k / 2)⁻¹) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (by linarith)] at hs
      have h1 : s + k / 2 ≠ 0 := by linarith [hs.1]
      have h2 : s * 2 + k ≠ 0 := by linarith [hs.1]
      have h3 : 2 * s + k ≠ 0 := by linarith [hs.1]
      field_simp
      ring
    have i : IntervalIntegrable (fun s : ℝ => (s + k / 2)⁻¹) volume (1 - k) 1 := by
      refine ContinuousOn.intervalIntegrable
        ((continuousOn_id.add continuousOn_const).inv₀ fun s hs => ?_)
      rw [uIcc_of_le (by linarith)] at hs
      show s + k / 2 ≠ 0
      linarith [hs.1]
    rw [e, intervalIntegral.integral_sub intervalIntegrable_const (i.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun x => x⁻¹),
      integral_inv_of_pos (by linarith) (by linarith), smul_eq_mul]
    have l : (1 + k / 2) / (1 - k + k / 2) = (2 + k) / (2 - k) := by
      have a : (2 : ℝ) - k ≠ 0 := by linarith
      rw [show 1 - k + k / 2 = (2 - k) / 2 by ring, show 1 + k / 2 = (2 + k) / 2 by ring]
      field_simp
    rw [l]; unfold ell; ring
  have hival : (∫ s in (1 : ℝ)..(1 + k), 2 / 3 * s / (s - k / 2))
      = 2 / 3 * (k + k / 2 * ell k) := by
    have e : (∫ s in (1 : ℝ)..(1 + k), 2 / 3 * s / (s - k / 2))
        = ∫ s in (1 : ℝ)..(1 + k), (2 / 3 + k / 3 * (s - k / 2)⁻¹) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (by linarith)] at hs
      have h1 : s - k / 2 ≠ 0 := by linarith [hs.1]
      have h2 : s * 2 - k ≠ 0 := by linarith [hs.1]
      have h3 : 2 * s - k ≠ 0 := by linarith [hs.1]
      field_simp
      ring
    have i : IntervalIntegrable (fun s : ℝ => (s - k / 2)⁻¹) volume 1 (1 + k) := by
      refine ContinuousOn.intervalIntegrable
        ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs => ?_)
      rw [uIcc_of_le (by linarith)] at hs
      show s - k / 2 ≠ 0
      linarith [hs.1]
    rw [e, intervalIntegral.integral_add intervalIntegrable_const (i.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x => x⁻¹),
      integral_inv_of_pos (by linarith) (by linarith), smul_eq_mul]
    have l : (1 + k - k / 2) / (1 - k / 2) = (2 + k) / (2 - k) := by
      have a : (2 : ℝ) - k ≠ 0 := by linarith
      rw [show 1 + k - k / 2 = (2 + k) / 2 by ring, show 1 - k / 2 = (2 - k) / 2 by ring]
      field_simp
    rw [l]; unfold ell; ring
  have split : (fun Q => 2 * Q * TA k Q) = fun Q => 1 / k ^ 2 * (k * ell k * (2 * Q * G 1 Q)
      + 2 * Q * (∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
      - 2 * Q * (∫ s in (1 - k)..(1:ℝ), G s Q / (s + k / 2))
      + 2 * Q * ∫ s in (1:ℝ)..(1 + k), G s Q / (s - k / 2)) := by
    funext Q; unfold TA; ring
  have i1 := (c1.intervalIntegrable (μ := volume) 0 (2 + k)).const_mul (k * ell k)
  rw [split]
  refine ⟨(((i1.add midint).sub lo.1).add hi.1).const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((i1.add midint).sub lo.1) hi.1, intervalIntegral.integral_sub (i1.add midint) lo.1,
    intervalIntegral.integral_add i1 midint, intervalIntegral.integral_const_mul, one, midval,
    lo.2, hi.2, loval, hival]
  ring

end R5.E5L.Sum

#print axioms R5.E5L.Sum.G_moment
#print axioms R5.E5L.Sum.TA_sum