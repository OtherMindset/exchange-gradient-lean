import LongTable.P_my9l07au_ry4z4i
import LongTable.P_my9lclgw_zgzr2j

/-!
Exchange gradient, request E5-7 and the hypothesis `first` of `R5.E5L.Red.limit_points_of_inner_first`,
part 1 of 2: the `TB` half as a double integral of an explicit function `eQ`. `TB`, `kap`, `R` come
from my9kwrr2-gbc57d and my9kugkb-f4911i. That `T = TA + TB` is the density of the many-body
integral is a paper derivation, not machine-checked.
-/

open intervalIntegral MeasureTheory Set Real
open R5.E5L.Sum R5.E5L.Eq6 R5.E5.Halves R3.E3L.SmallK

noncomputable section

set_option maxHeartbeats 800000

namespace R6.E6LA.First

/-! ### The `Q`-integral of `kap / Q` -/

/-- `∫ 2 κ / Q dQ = 2 · eQ`. -/
def eQ (k x x' : ℝ) : ℝ :=
  ((R k x + R k x' + |x - x'|) * log (R k x + R k x' + |x - x'|)
    - (R k x + R k x' - |x - x'|) * log (R k x + R k x' - |x - x'|)
    - (R k x - R k x' + |x - x'|) * log (R k x - R k x' + |x - x'|)
    - (R k x' - R k x + |x - x'|) * log (R k x' - R k x + |x - x'|)) / (2 * |x - x'|)

lemma int_min {p v : ℝ} (p0 : 0 < p) (pv : p ≤ v) :
    IntervalIntegrable (fun Q => min Q p / Q) volume 0 v ∧
      (∫ Q in (0 : ℝ)..v, min Q p / Q) = p + p * log (v / p) := by
  have e1 : ∀ᵐ Q ∂volume, Q ∈ uIoc (0 : ℝ) p → (1 : ℝ) = min Q p / Q := by
    refine ae_of_all _ fun Q hQ => ?_
    rw [uIoc_of_le p0.le] at hQ
    rw [min_eq_left hQ.2, div_self hQ.1.ne']
  have e2 : EqOn (fun Q => p * Q⁻¹) (fun Q => min Q p / Q) (uIcc p v) := by
    intro Q hQ
    rw [uIcc_of_le pv] at hQ
    simp only [min_eq_right hQ.1, div_eq_mul_inv]
  have i1 : IntervalIntegrable (fun Q => min Q p / Q) volume 0 p :=
    (intervalIntegrable_const (c := (1 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 e1)
  have i2 : IntervalIntegrable (fun Q => min Q p / Q) volume p v := by
    have c : IntervalIntegrable (fun Q : ℝ => p * Q⁻¹) volume p v := by
      refine ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_id.inv₀ fun Q hQ => ?_))
      rw [uIcc_of_le pv] at hQ
      exact (p0.trans_le hQ.1).ne'
    exact c.congr (e2.mono uIoc_subset_uIcc)
  refine ⟨i1.trans i2, ?_⟩
  rw [← integral_add_adjacent_intervals i1 i2, ← intervalIntegral.integral_congr_ae e1,
    ← intervalIntegral.integral_congr e2, intervalIntegral.integral_const_mul,
    integral_inv_of_pos p0 (p0.trans_le pv)]
  simp

/-- The overlap length is piecewise linear in `Q`. -/
lemma Q_int {r r' d B : ℝ} (d0 : 0 < d) (h1 : |r - r'| < d) (dr : d ≤ r)
    (pv : r - r' + d ≤ r + r' - d) (hv : r' - r + d ≤ r + r' - d) (pr : r - r' + d ≤ r')
    (uB : r + r' + d ≤ B) :
    (∫ Q in (0 : ℝ)..B, 2 * (max 0 (min (r + d) (r' + Q) - max (r - d) |r' - Q|) / (2 * d)) / Q)
      = ((r + r' + d) * log (r + r' + d) - (r + r' - d) * log (r + r' - d)
          - (r - r' + d) * log (r - r' + d) - (r' - r + d) * log (r' - r + d)) / d := by
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  set p := r - r' + d with hp
  set h := r' - r + d with hh
  set u := r + r' + d with hu
  set v := r + r' - d with hv'
  have p0 : 0 < p := by linarith
  have h0 : 0 < h := by linarith
  have v0 : 0 < v := p0.trans_le pv
  have vu : v ≤ u := by linarith
  have u0 : 0 < u := v0.trans_le vu
  set F := fun Q : ℝ => 2 * (max 0 (min (r + d) (r' + Q) - max (r - d) |r' - Q|) / (2 * d)) / Q
    with hF
  have low : EqOn (fun Q => d⁻¹ * (min Q p / Q + min Q h / Q)) F (uIcc 0 v) := by
    intro Q hQ
    rw [uIcc_of_le v0.le] at hQ
    have Q0 := hQ.1
    have A : min (r + d) (r' + Q) = r' + min Q p := by
      rw [← min_add_add_left, min_comm]; congr 1; linarith
    have C : max (r - d) |r' - Q| = r' - min Q h := by
      rcases le_total Q r' with c | c
      · rw [abs_of_nonneg (by linarith)]
        rcases le_total Q h with q | q
        · rw [min_eq_left q, max_eq_right (by linarith)]
        · rw [min_eq_right q, max_eq_left (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith),
          max_eq_left (by linarith [hQ.2])]
        linarith
    have n : 0 ≤ min Q p + min Q h := add_nonneg (le_min Q0 p0.le) (le_min Q0 h0.le)
    simp only [hF]
    rw [A, C, show r' + min Q p - (r' - min Q h) = min Q p + min Q h by ring, max_eq_right n]
    field_simp
  have mid : EqOn (fun Q => d⁻¹ * (u * Q⁻¹ - 1)) F (uIcc v u) := by
    intro Q hQ
    rw [uIcc_of_le vu] at hQ
    have Q0 : 0 < Q := v0.trans_le hQ.1
    have c : r' ≤ Q := by linarith [hQ.1]
    have A : min (r + d) (r' + Q) = r + d := min_eq_left (by linarith [hQ.1])
    have C : max (r - d) |r' - Q| = Q - r' := by
      rw [abs_of_nonpos (by linarith), neg_sub, max_eq_right (by linarith [hQ.1])]
    have n : 0 ≤ u - Q := by linarith [hQ.2]
    simp only [hF]
    rw [A, C, show r + d - (Q - r') = u - Q by rw [hu]; ring, max_eq_right n]
    field_simp
  have high : EqOn (fun _ => (0 : ℝ)) F (uIcc u B) := by
    intro Q hQ
    rw [uIcc_of_le uB] at hQ
    have c : r' ≤ Q := by linarith [hQ.1]
    have C : Q - r' ≤ max (r - d) |r' - Q| := by
      rw [abs_of_nonpos (by linarith), neg_sub]; exact le_max_right _ _
    have z : min (r + d) (r' + Q) - max (r - d) |r' - Q| ≤ 0 := by
      linarith [min_le_left (r + d) (r' + Q), hQ.1]
    simp only [hF]
    rw [max_eq_left z]
    simp
  have m1 := int_min p0 pv
  have m2 := int_min h0 hv
  have ic : IntervalIntegrable (fun Q : ℝ => Q⁻¹) volume v u := by
    refine ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ fun Q hQ => ?_)
    rw [uIcc_of_le vu] at hQ
    exact (v0.trans_le hQ.1).ne'
  have i1 : IntervalIntegrable F volume 0 v :=
    ((m1.1.add m2.1).const_mul d⁻¹).congr (low.mono uIoc_subset_uIcc)
  have i2 : IntervalIntegrable F volume v u :=
    (((ic.const_mul u).sub intervalIntegrable_const).const_mul d⁻¹).congr
      (mid.mono uIoc_subset_uIcc)
  have i3 : IntervalIntegrable F volume u B :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr (high.mono uIoc_subset_uIcc)
  change (∫ Q in (0 : ℝ)..B, F Q) = _
  rw [← integral_add_adjacent_intervals (i1.trans i2) i3, ← integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_congr low, ← intervalIntegral.integral_congr mid,
    ← intervalIntegral.integral_congr high, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add m1.1 m2.1, m1.2, m2.2,
    intervalIntegral.integral_sub (ic.const_mul u) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_inv_of_pos v0 u0,
    intervalIntegral.integral_const, smul_eq_mul, mul_one,
    log_div v0.ne' p0.ne', log_div v0.ne' h0.ne', log_div u0.ne' v0.ne']
  have huv : u - v = p + h := by rw [hu, hv', hp, hh]; ring
  have d0' := d0.ne'
  field_simp
  linear_combination (log v - 1) * huv

lemma kap_int {k x x' : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (hx : x ∈ Icc (-(k / 2)) (k / 2))
    (hx' : x' ∈ Icc (-(k / 2)) (k / 2)) (ne : x' ≠ x) :
    (∫ Q in (0 : ℝ)..(2 + k), 2 * kap k x x' Q / Q) = 2 * eQ k x x' := by
  obtain ⟨a, b⟩ := R_bounds k0 k1 hx.1 hx.2
  obtain ⟨a', b'⟩ := R_bounds k0 k1 hx'.1 hx'.2
  have d0 : 0 < |x - x'| := abs_pos.2 (sub_ne_zero.2 ne.symm)
  have dk : |x - x'| ≤ k := abs_le.2 ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩
  have lip : |R k x - R k x'| < |x - x'| := by
    have sq : ∀ z : ℝ, R k z ^ 2 = 1 - (k / 2) ^ 2 + z ^ 2 := fun z => by
      unfold R
      exact sq_sqrt (by nlinarith [sq_nonneg z])
    have e : (R k x - R k x') * (R k x + R k x') = (x - x') * (x + x') := by
      linear_combination sq x - sq x'
    have s : |x + x'| ≤ k := abs_le.2 ⟨by linarith [hx.1, hx'.1], by linarith [hx.2, hx'.2]⟩
    have h := congrArg abs e
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < R k x + R k x')] at h
    have h2 : |x - x'| * |x + x'| ≤ |x - x'| * k := mul_le_mul_of_nonneg_left s d0.le
    by_contra hc
    push Not at hc
    have h3 := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ R k x + R k x')
    have h4 : |x - x'| * k < |x - x'| * (R k x + R k x') :=
      mul_lt_mul_of_pos_left (by linarith) d0
    linarith
  obtain ⟨l1, l2⟩ := abs_lt.1 lip
  unfold kap
  rw [Q_int d0 lip (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)]
  unfold eQ
  have := d0.ne'
  field_simp

/-! ### Fubini: the `TB` half as a double integral of `eQ` -/

lemma kap_le_Q {k x x' Q : ℝ} (Q0 : 0 ≤ Q) : kap k x x' Q ≤ Q / |x - x'| := by
  unfold kap
  rcases eq_or_ne x x' with h | h
  · subst h; simp
  have p : 0 < |x - x'| := abs_pos.2 (sub_ne_zero.2 h)
  rw [div_le_div_iff₀ (by linarith) p]
  have : max 0 (min (R k x + |x - x'|) (R k x' + Q) - max (R k x - |x - x'|) |R k x' - Q|)
      ≤ 2 * Q := by
    refine max_le (by linarith) ?_
    have a := min_le_right (R k x + |x - x'|) (R k x' + Q)
    have b := le_max_right (R k x - |x - x'|) |R k x' - Q|
    have c := le_abs_self (R k x' - Q)
    linarith
  nlinarith

lemma F_bd {k x x' Q : ℝ} (Q0 : 0 < Q) :
    |2 * kap k x x' Q / Q| ≤ 2 * (w (x - x') * w Q) := by
  have w0 : ∀ z, 0 ≤ w z := fun z => inv_nonneg.2 (sqrt_nonneg _)
  have K0 := kap_nonneg k x x' Q
  rw [abs_of_nonneg (by positivity)]
  rcases eq_or_ne x x' with h | h
  · have : kap k x x' Q = 0 := by subst h; unfold kap; simp
    rw [this]
    simpa using mul_nonneg (w0 (x - x')) (w0 Q)
  have d0 : 0 < |x - x'| := abs_pos.2 (sub_ne_zero.2 h)
  set d := |x - x'| with hd
  have K1 := kap_le k x x' Q
  have K2 : kap k x x' Q ≤ Q / d := kap_le_Q Q0.le
  rw [le_div_iff₀ d0] at K2
  have key : kap k x x' Q ≤ √Q / √d := by
    rw [le_div_iff₀ (sqrt_pos.2 d0)]
    have : (kap k x x' Q * √d) ^ 2 ≤ √Q ^ 2 := by
      rw [mul_pow, sq_sqrt d0.le, sq_sqrt Q0.le]
      have : kap k x x' Q ^ 2 ≤ kap k x x' Q := by nlinarith
      exact (mul_le_mul_of_nonneg_right this d0.le).trans K2
    exact (abs_le_of_sq_le_sq' this (sqrt_nonneg _)).2
  have e : w (x - x') * w Q = √Q / √d / Q := by
    have q : √Q ^ 2 = Q := sq_sqrt Q0.le
    have a0 : √d ≠ 0 := (sqrt_pos.2 d0).ne'
    have b0 : √Q ≠ 0 := (sqrt_pos.2 Q0).ne'
    unfold w
    rw [← hd, abs_of_pos Q0]
    field_simp
    exact q.symm
  rw [e, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) Q0.le

lemma w_all (a b : ℝ) : IntervalIntegrable w volume a b := by
  have pos : ∀ c : ℝ, IntervalIntegrable w volume 0 c := by
    intro c
    rcases le_total 0 c with h | h
    · exact w_int h
    have n := (w_int (neg_nonneg.2 h)).comp_sub_left 0
    simp only [sub_zero, zero_sub, neg_neg] at n
    have e : (fun x => w (-x)) = w := by funext x; unfold w; rw [abs_neg]
    rwa [e] at n
  exact (pos a).symm.trans (pos b)

lemma w_move (x a b : ℝ) : IntervalIntegrable (fun x' => w (x - x')) volume a b := by
  have h := (w_all (x - a) (x - b)).comp_sub_left x
  simpa only [sub_sub_cancel] using h

lemma w_le {k x : ℝ} (k0 : 0 < k) (hx : x ∈ Icc (-(k / 2)) (k / 2)) :
    (∫ x' in (-(k / 2))..(k / 2), w (x - x')) ≤ ∫ z in (-k)..k, w z := by
  rw [intervalIntegral.integral_comp_sub_left w]
  refine intervalIntegral.integral_mono_interval (by linarith [hx.1]) (by linarith)
    (by linarith [hx.2]) (ae_of_all _ fun z => inv_nonneg.2 (sqrt_nonneg _)) (w_all _ _)

attribute [local irreducible] R5.E5L.Sum.kap

/-- The `TB` half in the variable `Q`. -/
theorem TB_Q {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    IntervalIntegrable (fun Q => 2 * TB k Q / Q) volume 0 (2 + k) ∧
      (∫ Q in (0 : ℝ)..(2 + k), 2 * TB k Q / Q)
        = -(1 / k ^ 2) * ∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), eQ k x x' := by
  have B0 : (0 : ℝ) ≤ 2 + k := by linarith
  have cc : -(k / 2) ≤ k / 2 := by linarith
  have mF : Measurable fun p : ℝ × ℝ × ℝ => 2 * kap k p.1 p.2.1 p.2.2 / p.2.2 :=
    ((kap_meas k).const_mul 2).div (measurable_snd.comp measurable_snd)
  have wi := (intervalIntegrable_iff_integrableOn_Ioc_of_le B0).1 (w_int B0)
  have one : ∀ x : ℝ, Integrable (Function.uncurry fun x' Q : ℝ => 2 * kap k x x' Q / Q)
      ((volume.restrict (Ioc (-(k / 2)) (k / 2))).prod (volume.restrict (Ioc 0 (2 + k)))) := by
    intro x
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le cc).1 (w_move x (-(k / 2)) (k / 2))
    have m : Measurable (Function.uncurry fun x' Q : ℝ => 2 * kap k x x' Q / Q) :=
      mF.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    refine ((Integrable.mul_prod h1 wi).const_mul 2).mono' m.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2
      (ae_of_all _ fun p hp => ?_)
    rw [Real.norm_eq_abs]
    exact F_bd hp.2.1
  set G := fun x Q : ℝ => ∫ x' in (-(k / 2))..(k / 2), 2 * kap k x x' Q / Q with hG
  have mG : Measurable G.uncurry := by
    have s : StronglyMeasurable fun z : ℝ × ℝ =>
        ∫ x' in Ioc (-(k / 2)) (k / 2), 2 * kap k z.1 x' z.2 / z.2 := by
      refine StronglyMeasurable.integral_prod_right
        (f := fun (z : ℝ × ℝ) x' => 2 * kap k z.1 x' z.2 / z.2) ?_
      exact (mF.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable
    have e : G.uncurry = fun z : ℝ × ℝ =>
        ∫ x' in Ioc (-(k / 2)) (k / 2), 2 * kap k z.1 x' z.2 / z.2 := by
      funext z
      simp only [hG, Function.uncurry, intervalIntegral.integral_of_le cc]
    rw [e]
    exact s.measurable
  have two : Integrable G.uncurry
      ((volume.restrict (Ioc (-(k / 2)) (k / 2))).prod (volume.restrict (Ioc 0 (2 + k)))) := by
    set C := ∫ z in (-k)..k, w z with hC
    have h1 : Integrable (fun _ : ℝ => (2 : ℝ) * C)
        (volume.restrict (Ioc (-(k / 2)) (k / 2))) := integrable_const _
    refine (Integrable.mul_prod h1 wi).mono' mG.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2
      (ae_of_all _ fun p hp => ?_)
    obtain ⟨x, Q⟩ := p
    obtain ⟨hx, hQ⟩ := hp
    simp only at hx hQ
    have w0 : 0 ≤ w Q := inv_nonneg.2 (sqrt_nonneg _)
    show ‖G x Q‖ ≤ 2 * C * w Q
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) cc
      (f := fun x' => 2 * kap k x x' Q / Q) (g := fun x' => 2 * (w (x - x') * w Q))
      (ae_of_all _ fun x' _ => by rw [Real.norm_eq_abs]; exact F_bd hQ.1)
      (((w_move x _ _).mul_const _).const_mul _)
    refine h.trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    have := mul_le_mul_of_nonneg_right (w_le k0 ⟨hx.1.le, hx.2⟩) w0
    rw [← hC] at this
    linarith
  have F2 := fub cc B0 two
  have e : (fun Q => 2 * TB k Q / Q)
      = fun Q => -(1 / (2 * k ^ 2)) * ∫ x in (-(k / 2))..(k / 2), G x Q := by
    funext Q
    have inn : ∀ x : ℝ, G x Q = 2 / Q * ∫ x' in (-(k / 2))..(k / 2), kap k x x' Q := by
      intro x
      rw [hG, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x' _ => ?_
      ring
    simp only [inn, intervalIntegral.integral_const_mul]
    unfold TB
    ring
  rw [e]
  refine ⟨F2.1.const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul, F2.2]
  have v : (∫ x in (-(k / 2))..(k / 2), ∫ Q in (0 : ℝ)..(2 + k), G x Q)
      = ∫ x in (-(k / 2))..(k / 2), 2 * ∫ x' in (-(k / 2))..(k / 2), eQ k x x' := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le cc] at hx
    show (∫ Q in (0 : ℝ)..(2 + k), G x Q) = 2 * ∫ x' in (-(k / 2))..(k / 2), eQ k x x'
    rw [(fub cc B0 (one x)).2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume x] with x' ne hx'
    rw [uIoc_of_le cc] at hx'
    exact kap_int k0 k1 hx ⟨hx'.1.le, hx'.2⟩ ne
  rw [v, intervalIntegral.integral_const_mul]
  ring

end R6.E6LA.First

#print axioms R6.E6LA.First.kap_int
#print axioms R6.E6LA.First.TB_Q