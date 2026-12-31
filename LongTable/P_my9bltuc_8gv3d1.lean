import LongTable.P_my9bi7y9_vuhqii
import LongTable.P_my98pdxl_qlkfgo

/-!
Exchange gradient, E4A-7: a rate for the closed form Eq. (3) of arXiv:1506.08342v2 as transcribed
in `R3.E3L.SmallK.I`. That the many-body integral equals Eq. (3) is not machine-checked.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R4.E4L.Density

noncomputable section

set_option maxHeartbeats 800000

namespace R4.E4L.Final

/-! ### Eq. (3) with a rate (E4A-7) -/

lemma h_q {t : ℝ} (t0 : 0 < t) : |R3.E3L.SmallK.h t - R3.E3L.SmallK.q t| ≤ t ^ 4 / 720 := by
  have x : t ∈ Icc 0 t := ⟨t0.le, le_rfl⟩
  have e := fun s => hasDerivAt_exp s
  have p1 := fun s : ℝ => hasDerivAt_pow 1 s
  have p2 := fun s : ℝ => hasDerivAt_pow 2 s
  set f0 := fun s : ℝ => exp s * (s ^ 2 / 12 - s / 2 + 1) - (s ^ 2 / 12 + s / 2 + 1) with h0
  set f1 := fun s : ℝ => exp s * (s ^ 2 / 12 - s / 3 + 1 / 2) - (s / 6 + 1 / 2) with h1
  set f2 := fun s : ℝ => exp s * (s ^ 2 / 12 - s / 6 + 1 / 6) - 1 / 6 with h2
  set f3 := fun s : ℝ => exp s * (s ^ 2 / 12) with h3
  have d0 : ∀ s, HasDerivAt f0 (f1 s) s := fun s => by
    refine (((e s).mul ((((p2 s).div_const 12).sub ((hasDerivAt_id s).div_const 2)).add_const 1)).sub
      ((((p2 s).div_const 12).add ((hasDerivAt_id s).div_const 2)).add_const 1)).congr_deriv ?_
    simp only [h1, id_eq, Pi.sub_apply]; push_cast; ring
  have d1 : ∀ s, HasDerivAt f1 (f2 s) s := fun s => by
    refine (((e s).mul ((((p2 s).div_const 12).sub ((hasDerivAt_id s).div_const 3)).add_const
      (1 / 2))).sub (((hasDerivAt_id s).div_const 6).add_const (1 / 2))).congr_deriv ?_
    simp only [h2, id_eq, Pi.sub_apply]; push_cast; ring
  have d2 : ∀ s, HasDerivAt f2 (f3 s) s := fun s => by
    refine (((e s).mul ((((p2 s).div_const 12).sub ((hasDerivAt_id s).div_const 6)).add_const
      (1 / 6))).sub_const (1 / 6)).congr_deriv ?_
    simp only [h3, id_eq, Pi.sub_apply]; push_cast; ring
  have f30 : ∀ s, 0 ≤ f3 s := fun s => by simp only [h3]; positivity
  have n2 : ∀ s, 0 ≤ s → 0 ≤ f2 s := fun s s0 =>
    nonneg_of_deriv (b := s) (by simp [h2]) (fun u _ => d2 u) (fun u _ => f30 u) ⟨s0, le_rfl⟩
  have n1 : ∀ s, 0 ≤ s → 0 ≤ f1 s := fun s s0 =>
    nonneg_of_deriv (b := s) (by simp [h1]) (fun u _ => d1 u) (fun u hu => n2 u hu.1) ⟨s0, le_rfl⟩
  have n0 : 0 ≤ f0 t :=
    nonneg_of_deriv (b := t) (by simp [h0]) (fun u _ => d0 u) (fun u hu => n1 u hu.1) x
  -- the upper bound
  set g0 := fun s : ℝ => s ^ 4 * (exp s - 1) / 720 - f0 s with k0
  set g1 := fun s : ℝ => (exp s * (s ^ 4 + 4 * s ^ 3) - 4 * s ^ 3) / 720 - f1 s with k1
  set g2 := fun s : ℝ => (exp s * (s ^ 4 + 8 * s ^ 3 + 12 * s ^ 2) - 12 * s ^ 2) / 720 - f2 s with k2
  have p3 := fun s : ℝ => hasDerivAt_pow 3 s
  have p4 := fun s : ℝ => hasDerivAt_pow 4 s
  have e0 : ∀ s, HasDerivAt g0 (g1 s) s := fun s => by
    refine ((((p4 s).mul ((e s).sub_const 1)).div_const 720).sub (d0 s)).congr_deriv ?_
    simp only [k1]; push_cast; ring
  have e1 : ∀ s, HasDerivAt g1 (g2 s) s := fun s => by
    refine (((((e s).mul ((p4 s).add ((p3 s).const_mul 4))).sub ((p3 s).const_mul 4)).div_const
      720).sub (d1 s)).congr_deriv ?_
    simp only [k2, Pi.add_apply]; push_cast; ring
  have e2 : ∀ s, HasDerivAt g2
      ((exp s * (s ^ 4 + 12 * s ^ 3 + 36 * s ^ 2 + 24 * s) - 24 * s) / 720 - f3 s) s := fun s => by
    refine (((((e s).mul (((p4 s).add ((p3 s).const_mul 8)).add ((p2 s).const_mul 12))).sub
      ((p2 s).const_mul 12)).div_const 720).sub (d2 s)).congr_deriv ?_
    simp only [Pi.add_apply]; push_cast; ring
  have pos : ∀ s, 0 ≤ s →
      0 ≤ (exp s * (s ^ 4 + 12 * s ^ 3 + 36 * s ^ 2 + 24 * s) - 24 * s) / 720 - f3 s := by
    intro s s0
    have p : 0 ≤ s ^ 4 + 12 * s ^ 3 - 24 * s ^ 2 + 24 * s := by
      have : 0 ≤ s * (s - 1) ^ 2 := mul_nonneg s0 (sq_nonneg _)
      have : 0 ≤ s ^ 4 := by positivity
      have : 0 ≤ s ^ 3 := by positivity
      nlinarith
    have a := mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg s0) p
    have b : 24 * s ≤ (1 + s + s ^ 2 / 2) * (s ^ 4 + 12 * s ^ 3 - 24 * s ^ 2 + 24 * s) := by
      have i : (1 + s + s ^ 2 / 2) * (s ^ 4 + 12 * s ^ 3 - 24 * s ^ 2 + 24 * s) - 24 * s
          = s ^ 4 + 7 * s ^ 5 + s ^ 6 / 2 := by ring
      have : 0 ≤ s ^ 4 + 7 * s ^ 5 + s ^ 6 / 2 := by positivity
      linarith
    have i : (exp s * (s ^ 4 + 12 * s ^ 3 + 36 * s ^ 2 + 24 * s) - 24 * s) / 720 - f3 s
        = (exp s * (s ^ 4 + 12 * s ^ 3 - 24 * s ^ 2 + 24 * s) - 24 * s) / 720 := by
      simp only [h3]; ring
    rw [i]; exact div_nonneg (by linarith) (by norm_num)
  have m2 : ∀ s, 0 ≤ s → 0 ≤ g2 s := fun s s0 =>
    nonneg_of_deriv (b := s) (by simp [k2, h2]) (fun u _ => e2 u) (fun u hu => pos u hu.1)
      ⟨s0, le_rfl⟩
  have m1 : ∀ s, 0 ≤ s → 0 ≤ g1 s := fun s s0 =>
    nonneg_of_deriv (b := s) (by simp [k1, h1]) (fun u _ => e1 u) (fun u hu => m2 u hu.1)
      ⟨s0, le_rfl⟩
  have m0 : 0 ≤ g0 t :=
    nonneg_of_deriv (b := t) (by simp [k0, h0]) (fun u _ => e0 u) (fun u hu => m1 u hu.1) x
  have E : 1 < exp t := one_lt_exp_iff.2 t0
  have E' : 0 < exp t - 1 := by linarith
  have id : R3.E3L.SmallK.h t - R3.E3L.SmallK.q t = -(f0 t / (exp t - 1)) := by
    have : exp t - 1 ≠ 0 := E'.ne'
    have := (exp_pos t).ne'
    unfold R3.E3L.SmallK.h R3.E3L.SmallK.q
    simp only [h0]
    rw [exp_neg]
    field_simp
    ring
  rw [id, abs_neg, abs_of_nonneg (div_nonneg n0 E'.le), div_le_iff₀ E']
  simp only [k0] at m0
  linarith

lemma ell_fine {k : ℝ} (h0 : 0 ≤ k) (h1 : k ≤ 1 / 2) :
    k + k ^ 3 / 12 ≤ ell k ∧ ell k ≤ k + k ^ 3 / 12 + k ^ 5 / 75 := by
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
  have x : k ∈ Icc (0 : ℝ) (1 / 2) := ⟨h0, h1⟩
  have pos : ∀ t ∈ Icc (0 : ℝ) (1 / 2), (0 : ℝ) < 4 - t ^ 2 ∧ t ^ 2 ≤ 1 / 4 := fun t ht =>
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have d3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t + t ^ 3 / 12) (1 + t ^ 2 / 4) t := by
    intro t
    refine ((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 12)).congr_deriv ?_
    push_cast; ring
  have d5 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t + t ^ 3 / 12 + t ^ 5 / 75)
      (1 + t ^ 2 / 4 + t ^ 4 / 15) t := by
    intro t
    refine ((d3 t).add ((hasDerivAt_pow 5 t).div_const 75)).congr_deriv ?_
    push_cast; ring
  constructor
  · have := nonneg_of_deriv (x := k) (f := fun t => ell t - (t + t ^ 3 / 12))
      (f' := fun t => 4 / (4 - t ^ 2) - (1 + t ^ 2 / 4)) (by simp [e0])
      (fun t ht => (dl t ht).sub (d3 t))
      (fun t ht => by
        rw [sub_nonneg, le_div_iff₀ (pos t ht).1]
        nlinarith [sq_nonneg (t ^ 2)]) x
    linarith
  · have := nonneg_of_deriv (x := k) (f := fun t => (t + t ^ 3 / 12 + t ^ 5 / 75) - ell t)
      (f' := fun t => (1 + t ^ 2 / 4 + t ^ 4 / 15) - 4 / (4 - t ^ 2)) (by simp [e0])
      (fun t ht => (d5 t).sub (dl t ht))
      (fun t ht => by
        rw [sub_nonneg, div_le_iff₀ (pos t ht).1]
        have i : (1 + t ^ 2 / 4 + t ^ 4 / 15) * (4 - t ^ 2) - 4
            = t ^ 4 * (1 / 60 - t ^ 2 / 15) := by ring
        have : 0 ≤ t ^ 4 * (1 / 60 - t ^ 2 / 15) :=
          mul_nonneg (by positivity) (by linarith [(pos t ht).2])
        linarith) x
    linarith

lemma l_ell {k : ℝ} : R3.E3L.SmallK.l k = ell k := by
  unfold R3.E3L.SmallK.l ell
  congr 1
  rw [show (2 : ℝ) + k = 2 * (1 + k / 2) by ring, show (2 : ℝ) - k = 2 * (1 - k / 2) by ring,
    mul_div_mul_left _ _ two_ne_zero]

/-- `ℓ(k) = k (1 + e)` with `u/12 ≤ e ≤ u/12 + u²/75`, `u = k²`. -/
lemma ell_e {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) : ∃ e, ell k = k * (1 + e) ∧
    k ^ 2 / 12 ≤ e ∧ e ≤ k ^ 2 / 12 + k ^ 4 / 75 ∧ e ≤ k ^ 2 * (13 / 150) ∧ e ≤ 1 / 40 := by
  obtain ⟨a, b⟩ := ell_fine k0.le k1
  refine ⟨ell k / k - 1, by field_simp; ring, ?_⟩
  have lo : k ^ 2 / 12 ≤ ell k / k - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ k0]; nlinarith
  have hi : ell k / k - 1 ≤ k ^ 2 / 12 + k ^ 4 / 75 := by
    rw [sub_le_iff_le_add, div_le_iff₀ k0]; nlinarith
  have u : k ^ 2 ≤ 1 / 4 := by nlinarith
  have u4 : k ^ 4 ≤ k ^ 2 / 4 := by nlinarith [mul_le_mul_of_nonneg_left u (sq_nonneg k)]
  exact ⟨lo, hi, by linarith, by linarith⟩

/-- **E4A-7.** `|I(k) + 1 - k²/36| ≤ k⁴/15` for Eq. (3), `0 < k ≤ 1/2`. -/
theorem eq3_rate {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    |R3.E3L.SmallK.I k + 1 - k ^ 2 / 36| ≤ k ^ 4 / 15 := by
  obtain ⟨v, lv, v1, v2, v3, v4⟩ := ell_e k0 k1
  have lk : R3.E3L.SmallK.l k = k * (1 + v) := by rw [l_ell, lv]
  have v0 : 0 ≤ v := le_trans (by positivity) v1
  set L := R3.E3L.SmallK.l k with hL
  have L0 : 0 < L := by rw [lk]; positivity
  have cbr : Continuous (R3.E3L.SmallK.br k) := by unfold R3.E3L.SmallK.br; fun_prop
  have cq : Continuous R3.E3L.SmallK.q := by unfold R3.E3L.SmallK.q; fun_prop
  have mh : Measurable R3.E3L.SmallK.h := by unfold R3.E3L.SmallK.h; fun_prop
  have L2 : 0 ≤ 2 * L := by linarith
  have brb : ∀ t ∈ Ioc 0 (2 * L), |R3.E3L.SmallK.br k t| ≤ L + k := by
    intro t ht
    have ab0 : 0 ≤ (1 - k / 2) * (1 + k / 2) := mul_nonneg (by linarith) (by linarith)
    have ab1 : (1 - k / 2) * (1 + k / 2) ≤ 1 := by nlinarith
    have m1 : (1 - k / 2) * (1 + k / 2) / 2 * (2 * L - t) ≤ 1 / 2 * (2 * L) :=
      mul_le_mul (by linarith) (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num)
    have m0 : 0 ≤ (1 - k / 2) * (1 + k / 2) / 2 * (2 * L - t) :=
      mul_nonneg (by linarith) (by linarith [ht.2])
    unfold R3.E3L.SmallK.br
    rw [← hL]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have pw : ∀ t ∈ Ioc 0 (2 * L),
      ‖(R3.E3L.SmallK.h t - R3.E3L.SmallK.q t) * R3.E3L.SmallK.br k t‖
        ≤ (L + k) / 720 * t ^ 4 := by
    intro t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul (h_q ht.1) (brb t ht) (abs_nonneg _)
      (div_nonneg (by positivity) (by norm_num))
    exact this.trans (le_of_eq (by ring))
  have gi : IntervalIntegrable (fun t : ℝ => (L + k) / 720 * t ^ 4) volume 0 (2 * L) :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
  have ei : IntervalIntegrable
      (fun t => (R3.E3L.SmallK.h t - R3.E3L.SmallK.q t) * R3.E3L.SmallK.br k t) volume 0 (2 * L) := by
    refine gi.mono_fun' ((mh.sub cq.measurable).mul cbr.measurable).aestronglyMeasurable ?_
    rw [uIoc_of_le L2]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ pw)
  have Er : |R3.E3L.SmallK.Er k| ≤ (L + k) / 720 * ((2 * L) ^ 5 / 5) := by
    have b := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) L2 (ae_of_all _ pw) gi
    rw [intervalIntegral.integral_const_mul, integral_pow] at b
    unfold R3.E3L.SmallK.Er
    rw [← hL, ← Real.norm_eq_abs]
    exact b.trans (le_of_eq (by norm_num))
  have qi : IntervalIntegrable (fun t => R3.E3L.SmallK.q t * R3.E3L.SmallK.br k t)
      volume 0 (2 * L) := (cq.mul cbr).intervalIntegrable _ _
  have split : (∫ t in (0 : ℝ)..2 * L, R3.E3L.SmallK.h t * R3.E3L.SmallK.br k t)
      = (∫ t in (0 : ℝ)..2 * L, R3.E3L.SmallK.q t * R3.E3L.SmallK.br k t)
        + R3.E3L.SmallK.Er k := by
    unfold R3.E3L.SmallK.Er
    rw [← hL, ← intervalIntegral.integral_add qi ei]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have poly : (∫ t in (0 : ℝ)..2 * L, R3.E3L.SmallK.q t * R3.E3L.SmallK.br k t)
      = (1 - k / 2) * (1 + k / 2) / 2 * (-2 * L ^ 2 - 2 / 3 * L ^ 3 - L ^ 4 / 9)
        - k * (2 * L + L ^ 2 + 2 / 9 * L ^ 3) := by
    set p := (1 - k / 2) * (1 + k / 2) / 2 with hp
    have der : ∀ t : ℝ, HasDerivAt (fun t =>
        (-p * 2 * L - k) * t + (p - (p * 2 * L + k) / 2) * t ^ 2 / 2
          + (p / 2 - (p * 2 * L + k) / 12) * t ^ 3 / 3 + p / 12 * t ^ 4 / 4)
        (R3.E3L.SmallK.q t * R3.E3L.SmallK.br k t) t := by
      intro t
      have d := ((((hasDerivAt_id t).const_mul (-p * 2 * L - k)).add
        (((hasDerivAt_pow 2 t).const_mul (p - (p * 2 * L + k) / 2)).div_const 2)).add
        (((hasDerivAt_pow 3 t).const_mul (p / 2 - (p * 2 * L + k) / 12)).div_const 3)).add
        (((hasDerivAt_pow 4 t).const_mul (p / 12)).div_const 4)
      refine d.congr_deriv ?_
      unfold R3.E3L.SmallK.q R3.E3L.SmallK.br
      rw [← hp, ← hL]
      push_cast
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => der t) qi]
    ring
  have Ie : R3.E3L.SmallK.I k = 1 / (2 * k ^ 2) * (k ^ 2 * L ^ 2 / 2 - 2 * k * L
      - 2 / 9 * k * L ^ 3 - (1 - k ^ 2 / 4) * L ^ 4 / 18 + R3.E3L.SmallK.Er k) := by
    unfold R3.E3L.SmallK.I
    rw [R3.E3L.SmallK.subst_x k0 (by linarith), ← hL, split, poly]
    ring
  set u := k ^ 2 with hu
  have u0 : 0 < u := by positivity
  have u1 : u ≤ 1 / 4 := by rw [hu]; nlinarith
  set w := (v - u / 12) / u ^ 2 with hw
  have u4 : k ^ 4 = u ^ 2 := by rw [hu]; ring
  have w0 : 0 ≤ w := div_nonneg (by linarith) (sq_nonneg _)
  have w1 : w ≤ 1 / 75 := by
    rw [hw, div_le_iff₀ (by positivity)]; linarith
  have vw : v = u / 12 + w * u ^ 2 := by rw [hw]; field_simp; ring
  set G := v / 18 - v ^ 2 / 4 - 2 / 9 * v ^ 3 - v ^ 4 / 36 - w * u + u * (1 + v) ^ 4 / 144 with hG
  have id : R3.E3L.SmallK.I k + 1 - u / 36 = u * G + R3.E3L.SmallK.Er k / (2 * u) := by
    rw [Ie, lk, hG]
    have a := k0.ne'
    have b : v = k ^ 2 / 12 + w * k ^ 4 := by rw [vw, ← hu, u4]
    rw [hu, b]
    field_simp
    ring
  have Gb : |G| ≤ u * (7 / 500) := by
    have p : (1 + v) ^ 4 ≤ 23 / 20 := by
      have := pow_le_pow_left₀ (by linarith) (show 1 + v ≤ 41 / 40 by linarith) 4
      exact this.trans (by norm_num)
    have p0 : 0 ≤ (1 + v) ^ 4 := by positivity
    have v2' : v ^ 2 ≤ v / 40 := by nlinarith
    have v3' : v ^ 3 ≤ v / 1600 := by nlinarith [mul_le_mul_of_nonneg_left v2' v0]
    have v4' : v ^ 4 ≤ v / 64000 := by nlinarith [mul_le_mul_of_nonneg_left v3' v0]
    have s2 : 0 ≤ v ^ 2 := sq_nonneg v
    have s3 : 0 ≤ v ^ 3 := by positivity
    have s4 : 0 ≤ v ^ 4 := by positivity
    have q1 := mul_le_mul_of_nonneg_left p u0.le
    have q0 := mul_nonneg u0.le p0
    have r1 := mul_le_mul_of_nonneg_right w1 u0.le
    have r0 := mul_nonneg w0 u0.le
    rw [hG, abs_le]
    constructor <;> linarith
  have Eb : |R3.E3L.SmallK.Er k / (2 * u)| ≤ u ^ 2 * (1 / 80) := by
    have l1 : L ≤ k * (41 / 40) := by rw [lk]; exact mul_le_mul_of_nonneg_left (by linarith) k0.le
    have a : (L + k) / 720 * ((2 * L) ^ 5 / 5)
        ≤ (k * (81 / 40)) / 720 * ((k * (41 / 20)) ^ 5 / 5) := by
      have : 2 * L ≤ k * (41 / 20) := by linarith
      have := pow_le_pow_left₀ L2 this 5
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have b : (k * (81 / 40)) / 720 * ((k * (41 / 20)) ^ 5 / 5) ≤ u ^ 3 * (1 / 40) := by
      have i : (k * (81 / 40)) / 720 * ((k * (41 / 20)) ^ 5 / 5)
          = u ^ 3 * (81 / 40 * (41 / 20) ^ 5 / 3600) := by rw [hu]; ring
      rw [i]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    have D : 0 < 2 * u := by linarith
    rw [abs_div, abs_of_pos D, div_le_iff₀ D]
    exact (Er.trans (a.trans b)).trans (le_of_eq (by ring))
  rw [id, u4]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos u0]
  have := mul_le_mul_of_nonneg_left Gb u0.le
  have s : 0 ≤ u ^ 2 := sq_nonneg u
  linarith

end R4.E4L.Final

#print axioms R4.E4L.Final.h_q
#print axioms R4.E4L.Final.ell_fine
#print axioms R4.E4L.Final.eq3_rate