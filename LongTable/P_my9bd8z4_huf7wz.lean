import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Exchange gradient. Formula (a) of my980c68-cvzcb9 (`q T'(q²)`, 0<q≤k) and its bound (E4A-1, E4A-3).
That it is the density of the many-body integral is a paper derivation, not machine-checked.
-/

open intervalIntegral MeasureTheory Set Real

noncomputable section

set_option maxHeartbeats 1600000

namespace R4.E4L.Density

/-- `0 ≤ f x` from `f 0 = 0` and a nonnegative derivative on `[0, b]`. -/
lemma nonneg_of_deriv {f f' : ℝ → ℝ} {b x : ℝ} (h0 : f 0 = 0)
    (hd : ∀ t ∈ Icc 0 b, HasDerivAt f (f' t) t) (hp : ∀ t ∈ Icc 0 b, 0 ≤ f' t)
    (hx : x ∈ Icc 0 b) : 0 ≤ f x := by
  have m : MonotoneOn f (Icc 0 b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hp t (interior_subset ht))
  have := m ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  rwa [h0] at this

lemma log_bounds {X : ℝ} (hX : 0 ≤ X) :
    X - X ^ 2 / 2 ≤ log (1 + X) ∧ log (1 + X) ≤ X - X ^ 2 / 2 + X ^ 3 / 3 := by
  have dl : ∀ t ∈ Icc 0 X, HasDerivAt (fun t : ℝ => log (1 + t)) (1 / (1 + t)) t := by
    intro t ht
    have : 1 + t ≠ 0 := by have := ht.1; positivity
    exact ((hasDerivAt_id t).const_add 1).log this
  have dp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - t) t := by
    intro t
    refine ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
    push_cast; ring
  have dc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 3 / 3) (t ^ 2) t := by
    intro t
    refine ((hasDerivAt_pow 3 t).div_const 3).congr_deriv ?_
    push_cast; ring
  have x : X ∈ Icc 0 X := ⟨hX, le_rfl⟩
  constructor
  · have := nonneg_of_deriv (b := X) (x := X) (f := fun t => log (1 + t) - (t - t ^ 2 / 2))
      (f' := fun t => 1 / (1 + t) - (1 - t)) (by simp) (fun t ht => (dl t ht).sub (dp t))
      (fun t ht => by
        have p : 0 < 1 + t := by have := ht.1; positivity
        have e : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by field_simp; ring
        rw [e]; positivity) x
    linarith
  · have := nonneg_of_deriv (b := X) (x := X)
      (f := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3) - log (1 + t))
      (f' := fun t => (1 - t + t ^ 2) - 1 / (1 + t)) (by simp)
      (fun t ht => ((dp t).add (dc t)).sub (dl t ht))
      (fun t ht => by
        have t0 := ht.1
        have p : 0 < 1 + t := by positivity
        have e : (1 - t + t ^ 2) - 1 / (1 + t) = t ^ 3 / (1 + t) := by field_simp; ring
        rw [e]; positivity) x
    linarith

lemma arctan_bounds {v : ℝ} (hv : 0 ≤ v) :
    v - v ^ 3 / 3 ≤ arctan v ∧ arctan v ≤ v - v ^ 3 / 3 + v ^ 5 / 5 := by
  have da : ∀ t : ℝ, HasDerivAt arctan (1 / (1 + t ^ 2)) t := hasDerivAt_arctan
  have dp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t - t ^ 3 / 3) (1 - t ^ 2) t := by
    intro t
    refine ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv ?_
    push_cast; ring
  have dc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 5 / 5) (t ^ 4) t := by
    intro t
    refine ((hasDerivAt_pow 5 t).div_const 5).congr_deriv ?_
    push_cast; ring
  have x : v ∈ Icc 0 v := ⟨hv, le_rfl⟩
  constructor
  · have := nonneg_of_deriv (b := v) (x := v) (f := fun t => arctan t - (t - t ^ 3 / 3))
      (f' := fun t => 1 / (1 + t ^ 2) - (1 - t ^ 2)) (by simp) (fun t _ => (da t).sub (dp t))
      (fun t _ => by
        have p : 0 < 1 + t ^ 2 := by positivity
        have e : 1 / (1 + t ^ 2) - (1 - t ^ 2) = t ^ 4 / (1 + t ^ 2) := by field_simp; ring
        rw [e]; positivity) x
    linarith
  · have := nonneg_of_deriv (b := v) (x := v)
      (f := fun t => (t - t ^ 3 / 3 + t ^ 5 / 5) - arctan t)
      (f' := fun t => (1 - t ^ 2 + t ^ 4) - 1 / (1 + t ^ 2)) (by simp)
      (fun t _ => ((dp t).add (dc t)).sub (da t))
      (fun t _ => by
        have p : 0 < 1 + t ^ 2 := by positivity
        have e : (1 - t ^ 2 + t ^ 4) - 1 / (1 + t ^ 2) = t ^ 6 / (1 + t ^ 2) := by
          field_simp; ring
        rw [e]; positivity) x
    linarith

/-- `ℓ(x) = ln((2+x)/(2-x))`. -/
def ell (x : ℝ) : ℝ := log ((2 + x) / (2 - x))

lemma ell_bounds {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) :
    q ≤ ell q ∧ ell q ≤ q + 4 / 45 * q ^ 3 := by
  have dl : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt ell (4 / (4 - t ^ 2)) t := by
    intro t ht
    have a : (0 : ℝ) < 2 + t := by linarith [ht.1]
    have b : (0 : ℝ) < 2 - t := by linarith [ht.2]
    have := (((hasDerivAt_id t).const_add 2).div ((hasDerivAt_id t).const_sub 2) b.ne').log
      (div_pos a b).ne'
    refine this.congr_deriv ?_
    have c : (0 : ℝ) < 4 - t ^ 2 := by nlinarith [mul_pos a b]
    simp only [id_eq, Pi.div_apply]
    have := a.ne'
    have := b.ne'
    have := c.ne'
    field_simp
    ring
  have e0 : ell 0 = 0 := by simp [ell]
  have x : q ∈ Icc (0 : ℝ) (1 / 2) := ⟨h0, h1⟩
  have pos : ∀ t ∈ Icc (0 : ℝ) (1 / 2), (0 : ℝ) < 4 - t ^ 2 := fun t ht => by
    nlinarith [ht.1, ht.2]
  constructor
  · have := nonneg_of_deriv (x := q) (f := fun t => ell t - t) (f' := fun t => 4 / (4 - t ^ 2) - 1)
      (by simp [e0]) (fun t ht => (dl t ht).sub (hasDerivAt_id t))
      (fun t ht => by
        have p := pos t ht
        rw [sub_nonneg, le_div_iff₀ p]
        nlinarith [sq_nonneg t]) x
    linarith
  · have dp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t + 4 / 45 * t ^ 3) (1 + 4 / 15 * t ^ 2) t := by
      intro t
      refine ((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).const_mul (4 / 45))).congr_deriv ?_
      push_cast; ring
    have := nonneg_of_deriv (x := q) (f := fun t => (t + 4 / 45 * t ^ 3) - ell t)
      (f' := fun t => (1 + 4 / 15 * t ^ 2) - 4 / (4 - t ^ 2)) (by simp [e0])
      (fun t ht => (dp t).sub (dl t ht))
      (fun t ht => by
        have p := pos t ht
        have u : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
        rw [sub_nonneg, div_le_iff₀ p]
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 u)]) x
    linarith

/-- `q T'(q²)` for `0 < q ≤ k` (formula (a) of my980c68-cvzcb9). -/
def P (k q : ℝ) : ℝ :=
  -(k - q) / (4 * k ^ 2)
    - (4 - k ^ 2 + 2 * k * q) / (16 * k ^ 2 * q) * log (1 + 4 * q * (k - q) / (4 - k ^ 2))
    + √(4 - k ^ 2 - q ^ 2) / (2 * k ^ 2)
        * arctan (√(4 - k ^ 2 - q ^ 2) * (k - q) / (4 - k ^ 2 - q ^ 2 + k * q))
    - q / (4 * k) * ell q

/-- The abstract estimate behind E4A-1, in `u = k²` and `t = q/k`. -/
lemma main_bound {u t x D e : ℝ} (u0 : 0 < u) (u1 : u ≤ 1 / 4) (t0 : 0 < t) (t1 : t < 1)
    (hx : x = 1 - t) (hD : D = 4 - u + u * t * x) (he : e = D - u * t) :
    |-(t * x) / (2 * D) - t * x / (2 * (4 - u)) + (4 - u + 2 * u * t) * t * x ^ 2 / (2 * (4 - u) ^ 2)
        - x ^ 3 * e ^ 2 / (6 * D ^ 3) - t ^ 2 / 4 + (1 + 9 * t ^ 2 - 4 * t ^ 3) / 24|
      ≤ u * (1 / 60 + 4 / 810 + 1 / 225 + 1 / 42) := by
  have x0 : 0 < x := by rw [hx]; linarith
  have x1 : x < 1 := by rw [hx]; linarith
  have tx : t * x ≤ 1 / 4 := by rw [hx]; nlinarith [sq_nonneg (t - 1 / 2)]
  have tx0 : 0 < t * x := mul_pos t0 x0
  have tx2 : t * x ^ 2 ≤ 4 / 27 := by
    rw [hx]; nlinarith [mul_nonneg (sq_nonneg (t - 1 / 3)) (show 0 ≤ 4 / 3 - t by linarith)]
  have ut : u * t * x ≤ u / 4 := by nlinarith [mul_le_mul_of_nonneg_left tx u0.le]
  have utx0 : 0 ≤ u * t * x := by positivity
  have c0 : 15 / 4 ≤ 4 - u := by linarith
  have cD : 4 - u ≤ D := by rw [hD]; linarith
  have D4 : D ≤ 4 := by rw [hD]; linarith
  have D0 : 0 < D := by linarith
  have c00 : 0 < 4 - u := by linarith
  set a := 1 / (2 * D) - 1 / 8 with ha
  set b := 1 / (2 * (4 - u)) - 1 / 8 with hb
  set c := (4 - u + 2 * u * t) / (2 * (4 - u) ^ 2) - 1 / 8 with hc
  set d := e ^ 2 / D ^ 3 - 1 / 4 with hd
  have A : |a| ≤ u / 30 := by
    have e1 : a = (4 - D) / (8 * D) := by rw [ha]; field_simp; ring
    rw [e1, abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
      div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show 15 / 4 ≤ D by linarith) u0.le]
  have B : |b| ≤ u / 30 := by
    have e1 : b = u / (8 * (4 - u)) := by rw [hb]; field_simp; ring
    rw [e1, abs_of_nonneg (div_nonneg u0.le (by linarith)), div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left c0 u0.le]
  have C : 0 ≤ c ∧ c ≤ u / 30 + 16 / 225 * (u * t) := by
    have e1 : c = u / (8 * (4 - u)) + u * t / (4 - u) ^ 2 := by rw [hc]; field_simp; ring
    have p : u / (8 * (4 - u)) ≤ u / 30 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left c0 u0.le]
    have q : u * t / (4 - u) ^ 2 ≤ 16 / 225 * (u * t) := by
      rw [div_le_iff₀ (by positivity)]
      have : 225 / 16 ≤ (4 - u) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_pos u0 t0).le]
    refine ⟨?_, by rw [e1]; linarith⟩
    rw [e1]
    exact add_nonneg (div_nonneg u0.le (by linarith)) (div_nonneg (mul_pos u0 t0).le (sq_nonneg _))
  have Dd : |d| ≤ u / 7 := by
    have ut1 : u * t ≤ u := mul_le_of_le_one_right u0.le t1.le
    have ut0 : 0 ≤ u * t := by positivity
    have ub : e ≤ 4 - u := by
      have : u * t * x ≤ u * t := mul_le_of_le_one_right ut0 x1.le
      rw [he, hD]; linarith
    have lb : 4 - 2 * u ≤ e := by rw [he, hD]; linarith
    have ev : e = D - u * t := he
    have e1 : d = (4 * e ^ 2 - D ^ 3) / (4 * D ^ 3) := by rw [hd]; field_simp
    have D3 : 0 < 4 * D ^ 3 := by positivity
    rw [e1, abs_div, abs_of_pos D3, div_le_iff₀ D3, abs_le]
    have e0 : 0 ≤ e := by linarith
    have eD : e ≤ D := by linarith
    have De : D - e ≤ u := by linarith
    have D2 : (225 : ℝ) / 16 ≤ D ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 4) (show (15 : ℝ) / 4 ≤ D by linarith) 2
      linarith [show ((15 : ℝ) / 4) ^ 2 = 225 / 16 by norm_num]
    have D30 : 0 ≤ D ^ 2 := sq_nonneg D
    constructor
    · have h1 : D ^ 2 * (4 - D) ≥ 0 := mul_nonneg D30 (by linarith)
      have h2 : D ^ 2 - e ^ 2 ≤ 2 * D * u := by
        have : (D - e) * (D + e) ≤ u * (2 * D) :=
          mul_le_mul De (by linarith) (by linarith) u0.le
        nlinarith
      have h3 : 8 * D * u ≤ u / 7 * (4 * D ^ 3) := by
        have : 14 ≤ D ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left this (mul_pos u0 D0).le]
      nlinarith
    · have h1 : e ^ 2 ≤ D ^ 2 := by nlinarith
      have h2 : D ^ 2 * (4 - D) ≤ D ^ 2 * u := mul_le_mul_of_nonneg_left (by linarith) D30
      have h3 : D ^ 2 * u ≤ u / 7 * (4 * D ^ 3) := by
        have : 7 / 4 ≤ D := by linarith
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg D30 u0.le)]
      nlinarith
  have key : -(t * x) / (2 * D) - t * x / (2 * (4 - u))
      + (4 - u + 2 * u * t) * t * x ^ 2 / (2 * (4 - u) ^ 2)
      - x ^ 3 * e ^ 2 / (6 * D ^ 3) - t ^ 2 / 4 + (1 + 9 * t ^ 2 - 4 * t ^ 3) / 24
      = -(t * x * a) - t * x * b + t * x ^ 2 * c - x ^ 3 / 6 * d := by
    have e1 : -(t * x * (1 / 8)) - t * x * (1 / 8) + t * x ^ 2 * (1 / 8) - x ^ 3 / 6 * (1 / 4)
        - t ^ 2 / 4 + (1 + 9 * t ^ 2 - 4 * t ^ 3) / 24 = 0 := by rw [hx]; ring
    have e2 : a + 1 / 8 = 1 / (2 * D) := by rw [ha]; ring
    have e3 : b + 1 / 8 = 1 / (2 * (4 - u)) := by rw [hb]; ring
    have e4 : c + 1 / 8 = (4 - u + 2 * u * t) / (2 * (4 - u) ^ 2) := by rw [hc]; ring
    have e5 : d + 1 / 4 = e ^ 2 / D ^ 3 := by rw [hd]; ring
    have l : -(t * x) / (2 * D) - t * x / (2 * (4 - u))
        + (4 - u + 2 * u * t) * t * x ^ 2 / (2 * (4 - u) ^ 2) - x ^ 3 * e ^ 2 / (6 * D ^ 3)
        = -(t * x * (a + 1 / 8)) - t * x * (b + 1 / 8) + t * x ^ 2 * (c + 1 / 8)
          - x ^ 3 / 6 * (d + 1 / 4) := by
      rw [e2, e3, e4, e5]; ring
    rw [l]
    linear_combination e1
  rw [key]
  have p1 : |t * x * a| ≤ 1 / 4 * (u / 30) := by
    rw [abs_mul, abs_of_pos tx0]
    exact mul_le_mul tx A (abs_nonneg _) (by norm_num)
  have p2 : |t * x * b| ≤ 1 / 4 * (u / 30) := by
    rw [abs_mul, abs_of_pos tx0]
    exact mul_le_mul tx B (abs_nonneg _) (by norm_num)
  have p3 : |t * x ^ 2 * c| ≤ 4 / 27 * (u / 30) + 1 / 225 * u := by
    have q0 : 0 ≤ t * x ^ 2 := by positivity
    rw [abs_of_nonneg (mul_nonneg q0 C.1)]
    have h1 := mul_le_mul_of_nonneg_left C.2 q0
    have h2 := mul_le_mul_of_nonneg_right tx2 (show 0 ≤ u / 30 by positivity)
    have h3 : (t * x) ^ 2 ≤ 1 / 16 := by
      have := pow_le_pow_left₀ tx0.le tx 2
      linarith [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 16 / 225 * u by positivity)
    have i : t * x ^ 2 * (16 / 225 * (u * t)) = 16 / 225 * u * (t * x) ^ 2 := by ring
    rw [mul_add, i] at h1
    linarith
  have p4 : |x ^ 3 / 6 * d| ≤ 1 / 6 * (u / 7) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have : x ^ 3 ≤ 1 := pow_le_one₀ x0.le x1.le
    exact mul_le_mul (by linarith) Dd (abs_nonneg _) (by norm_num)
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (le_of_eq (abs_neg _)) le_rfl)) le_rfl)) le_rfl).trans ?_
  linarith

end R4.E4L.Density

#print axioms R4.E4L.Density.log_bounds
#print axioms R4.E4L.Density.arctan_bounds
#print axioms R4.E4L.Density.ell_bounds
#print axioms R4.E4L.Density.main_bound