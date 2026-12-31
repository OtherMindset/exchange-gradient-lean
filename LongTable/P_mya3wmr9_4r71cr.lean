import LongTable.P_mya3s1jb_xl6jw4

/-!
Exchange gradient, the hypothesis `first` of `R5.E5L.Red.limit_points_of_inner_first`, part 3 of 3:
`∫₀^{(2+k)²} T(y)/y dy = I k` for `0 < k ≤ 1/2`, with `T = TA + TB` from my9kwrr2-gbc57d and
my9kugkb-f4911i and `I` from my98pdxl-qlkfgo. The `TA` half is my9lclgw-zgzr2j, `I = A0 + B0` is
my9kgpw3-svz8sn, the `Q`-integral of the `TB` half is part 1. That `T` is the density of the
many-body integral is a paper derivation and is not machine-checked.
-/

open intervalIntegral MeasureTheory Set Real
open R5.E5L.Sum R5.E5L.Eq6 R5.E5.Halves R3.E3L.SmallK R6.E6LA.First R6.E6LA.Second

noncomputable section

set_option maxHeartbeats 800000

namespace R6.E6LA.Third

/-! ### The diamond integral -/

def Kf (L t : ℝ) : ℝ := sinh (2 * (L - t)) + 2 * (L - t) * cosh (2 * t)

lemma Qf_cont : Continuous Qf := by
  unfold Qf
  exact (continuous_cosh.log fun s => (cosh_pos s).ne').sub
    ((continuous_id.mul continuous_sinh).div continuous_cosh fun s => (cosh_pos s).ne')

lemma Qf_even (s : ℝ) : Qf (-s) = Qf s := by
  unfold Qf; rw [cosh_neg, sinh_neg]; ring

lemma int_cosh2 (m : ℝ) : (∫ s in (0 : ℝ)..m, cosh (2 * s)) = sinh (2 * m) / 2 := by
  have d : ∀ x : ℝ, HasDerivAt (fun x => sinh (2 * x) / 2) (cosh (2 * x)) x := by
    intro x
    refine (((hasDerivAt_id x).const_mul 2).sinh.div_const 2).congr_deriv ?_
    simp only [id_eq]; ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, sinh_zero, zero_div, sub_zero]

/-- Integration over the triangle in the other order. -/
lemma tri (L : ℝ) :
    (∫ t in (0 : ℝ)..L, ∫ s in (0 : ℝ)..(L - t), Qf s * (cosh (2 * s) + cosh (2 * t)))
      = ∫ s in (0 : ℝ)..L, Qf s * Kf L s / 2 := by
  have c1 : Continuous fun s => Qf s * cosh (2 * s) := Qf_cont.mul (by fun_prop)
  set A1 := fun m : ℝ => ∫ s in (0 : ℝ)..m, Qf s * cosh (2 * s) with h1
  set A2 := fun m : ℝ => ∫ s in (0 : ℝ)..m, Qf s with h2
  have d1 : ∀ m, HasDerivAt A1 (Qf m * cosh (2 * m)) m := fun m =>
    (c1.integral_hasStrictDerivAt 0 m).hasDerivAt
  have d2 : ∀ m, HasDerivAt A2 (Qf m) m := fun m => (Qf_cont.integral_hasStrictDerivAt 0 m).hasDerivAt
  have cA1 : Continuous A1 := continuous_iff_continuousAt.2 fun m => (d1 m).continuousAt
  have cA2 : Continuous A2 := continuous_iff_continuousAt.2 fun m => (d2 m).continuousAt
  have split : ∀ t : ℝ, (∫ s in (0 : ℝ)..(L - t), Qf s * (cosh (2 * s) + cosh (2 * t)))
      = A1 (L - t) + cosh (2 * t) * A2 (L - t) := by
    intro t
    have e : (fun s => Qf s * (cosh (2 * s) + cosh (2 * t)))
        = fun s => Qf s * cosh (2 * s) + cosh (2 * t) * Qf s := by funext s; ring
    rw [e, intervalIntegral.integral_add (c1.intervalIntegrable _ _)
      ((Qf_cont.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul]
  have p1 : (∫ t in (0 : ℝ)..L, A1 (L - t))
      = ∫ s in (0 : ℝ)..L, (L - s) * (Qf s * cosh (2 * s)) := by
    rw [intervalIntegral.integral_comp_sub_left A1, sub_self, sub_zero]
    have d : ∀ m, HasDerivAt (fun m => (m - L) * A1 m)
        (A1 m - (L - m) * (Qf m * cosh (2 * m))) m := by
      intro m
      refine (((hasDerivAt_id m).sub_const L).mul (d1 m)).congr_deriv ?_
      simp only [id_eq]; ring
    have i : IntervalIntegrable (fun m => (L - m) * (Qf m * cosh (2 * m))) volume 0 L :=
      Continuous.intervalIntegrable ((continuous_const.sub continuous_id).mul c1) _ _
    have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := L) (fun m _ => d m)
      ((cA1.intervalIntegrable _ _).sub i)
    rw [intervalIntegral.integral_sub (cA1.intervalIntegrable _ _) i] at h
    have z : A1 0 = 0 := intervalIntegral.integral_same
    rw [sub_self, zero_mul, z, mul_zero, sub_zero] at h
    linarith
  have p2 : (∫ t in (0 : ℝ)..L, cosh (2 * t) * A2 (L - t))
      = ∫ s in (0 : ℝ)..L, sinh (2 * (L - s)) / 2 * Qf s := by
    have d : ∀ t, HasDerivAt (fun t => sinh (2 * t) / 2 * A2 (L - t))
        (cosh (2 * t) * A2 (L - t) - sinh (2 * t) / 2 * Qf (L - t)) t := by
      intro t
      have a : HasDerivAt (fun t => sinh (2 * t) / 2) (cosh (2 * t)) t := by
        refine (((hasDerivAt_id t).const_mul 2).sinh.div_const 2).congr_deriv ?_
        simp only [id_eq]; ring
      have b : HasDerivAt (fun t => A2 (L - t)) (-Qf (L - t)) t :=
        (d2 (L - t)).comp_const_sub L t
      refine (a.mul b).congr_deriv ?_
      ring
    have i1 : IntervalIntegrable (fun t => cosh (2 * t) * A2 (L - t)) volume 0 L :=
      Continuous.intervalIntegrable
        ((by fun_prop : Continuous fun t : ℝ => cosh (2 * t)).mul
          (cA2.comp (continuous_const.sub continuous_id))) _ _
    have i2 : IntervalIntegrable (fun t => sinh (2 * t) / 2 * Qf (L - t)) volume 0 L :=
      Continuous.intervalIntegrable
        ((by fun_prop : Continuous fun t : ℝ => sinh (2 * t) / 2).mul
          (Qf_cont.comp (continuous_const.sub continuous_id))) _ _
    have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := L) (fun t _ => d t) (i1.sub i2)
    rw [intervalIntegral.integral_sub i1 i2] at h
    have z : A2 0 = 0 := intervalIntegral.integral_same
    rw [sub_self, z, mul_zero, mul_zero, sinh_zero, zero_div, zero_mul, sub_zero,
      sub_eq_zero] at h
    rw [h]
    have c := intervalIntegral.integral_comp_sub_left (a := 0) (b := L)
      (fun s => sinh (2 * (L - s)) / 2 * Qf s) L
    simp only [sub_sub_cancel, sub_self, sub_zero] at c
    exact c
  simp only [split]
  have i1 : IntervalIntegrable (fun t => A1 (L - t)) volume 0 L :=
    Continuous.intervalIntegrable (cA1.comp (continuous_const.sub continuous_id)) _ _
  have i2 : IntervalIntegrable (fun t => cosh (2 * t) * A2 (L - t)) volume 0 L :=
    Continuous.intervalIntegrable
      ((by fun_prop : Continuous fun t : ℝ => cosh (2 * t)).mul
        (cA2.comp (continuous_const.sub continuous_id))) _ _
  have j1 : IntervalIntegrable (fun s => (L - s) * (Qf s * cosh (2 * s))) volume 0 L :=
    Continuous.intervalIntegrable ((continuous_const.sub continuous_id).mul c1) _ _
  have j2 : IntervalIntegrable (fun s => sinh (2 * (L - s)) / 2 * Qf s) volume 0 L :=
    Continuous.intervalIntegrable
      ((by fun_prop : Continuous fun s : ℝ => sinh (2 * (L - s)) / 2).mul Qf_cont) _ _
  rw [intervalIntegral.integral_add i1 i2, p1, p2, ← intervalIntegral.integral_add j1 j2]
  refine intervalIntegral.integral_congr fun s _ => ?_
  unfold Kf
  ring

lemma diamond {L : ℝ} (L0 : 0 < L) :
    (∫ t : ℝ, ∫ s : ℝ, Second.H L s t) = 2 * ∫ t in (0 : ℝ)..L, (Pf t + Qf t) * Kf L t := by
  have L0' : 0 ≤ L := L0.le
  set A := fun t : ℝ => ∫ s in (0 : ℝ)..(L - t), Qf s * (cosh (2 * s) + cosh (2 * t)) with hA
  set J := fun t : ℝ => Pf t * Kf L t + 2 * A t with hJ
  have fiber : ∀ t : ℝ, |t| ≤ L → (∫ s : ℝ, Second.H L s t) = J |t| := by
    intro t ht
    set m := L - |t| with hm
    have m0 : 0 ≤ m := by linarith
    have e : (fun s => Second.H L s t)
        = (Icc (-m) m).indicator (fun s => Second.E s |t| * (cosh (2 * s) + cosh (2 * |t|))) := by
      funext s
      have c : cosh (2 * |t|) = cosh (2 * t) := by
        rw [← cosh_abs (2 * t), abs_mul, abs_two]
      have iff_ : s ∈ Icc (-m) m ↔ |s| + |t| ≤ L := by
        rw [mem_Icc, ← abs_le, hm, le_sub_iff_add_le]
      unfold Second.H
      by_cases h : |s| + |t| ≤ L
      · rw [if_pos h, indicator_of_mem (iff_.2 h), c]
      · rw [if_neg h, indicator_of_notMem (fun c => h (iff_.1 c))]
    have cq : Continuous fun s => Qf s * (cosh (2 * s) + cosh (2 * |t|)) := Qf_cont.mul (by fun_prop)
    have half : (∫ s in (-m)..m, Qf s * (cosh (2 * s) + cosh (2 * |t|))) = 2 * A |t| := by
      have n : (∫ s in (-m)..0, Qf s * (cosh (2 * s) + cosh (2 * |t|)))
          = ∫ s in (0 : ℝ)..m, Qf s * (cosh (2 * s) + cosh (2 * |t|)) := by
        have h := intervalIntegral.integral_comp_neg (a := 0) (b := m)
          (fun s => Qf s * (cosh (2 * s) + cosh (2 * |t|)))
        simp only [neg_zero, Qf_even, mul_neg, cosh_neg] at h
        exact h.symm
      rw [← integral_add_adjacent_intervals (cq.intervalIntegrable (-m) 0)
        (cq.intervalIntegrable 0 m), n, hA]
      simp only [← hm]
      ring
    have cs : (∫ s in (-m)..m, (cosh (2 * s) + cosh (2 * |t|))) = Kf L |t| := by
      have c2 : Continuous fun s : ℝ => cosh (2 * s) := by fun_prop
      have n : (∫ s in (-m)..0, cosh (2 * s)) = sinh (2 * m) / 2 := by
        have h := intervalIntegral.integral_comp_neg (a := 0) (b := m) (fun s => cosh (2 * s))
        simp only [neg_zero, mul_neg, cosh_neg] at h
        rw [← h, int_cosh2]
      rw [intervalIntegral.integral_add (c2.intervalIntegrable _ _) intervalIntegrable_const,
        ← integral_add_adjacent_intervals (c2.intervalIntegrable (-m) 0)
          (c2.intervalIntegrable 0 m), n, int_cosh2, intervalIntegral.integral_const, smul_eq_mul]
      unfold Kf
      rw [← hm]
      ring
    have c3 : Continuous fun s => Pf |t| * (cosh (2 * s) + cosh (2 * |t|)) := by fun_prop
    have split : (fun s => Second.E s |t| * (cosh (2 * s) + cosh (2 * |t|)))
        = fun s => Qf s * (cosh (2 * s) + cosh (2 * |t|))
          + Pf |t| * (cosh (2 * s) + cosh (2 * |t|)) := by
      funext s; unfold Second.E; ring
    rw [e, MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), split,
      intervalIntegral.integral_add (cq.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      half, intervalIntegral.integral_const_mul, cs, hJ]
    ring
  have z : ∀ t : ℝ, t ∉ Icc (-L) L → (∫ s : ℝ, Second.H L s t) = 0 := by
    intro t ht
    have : ∀ s : ℝ, Second.H L s t = 0 := by
      intro s
      unfold Second.H
      rw [if_neg]
      intro c
      exact ht (mem_Icc.2 (abs_le.1 (by linarith [abs_nonneg s])))
    simp only [this, MeasureTheory.integral_zero]
  have oi : IntervalIntegrable (fun t => ∫ s : ℝ, Second.H L s t) volume (-L) L :=
    ((H_int L0).integral_prod_left).intervalIntegrable
  have whole : (∫ t : ℝ, ∫ s : ℝ, Second.H L s t) = ∫ t in (-L)..L, ∫ s : ℝ, Second.H L s t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero z]
  have right : EqOn (fun t => ∫ s : ℝ, Second.H L s t) J (uIcc 0 L) := by
    intro t ht
    rw [uIcc_of_le L0'] at ht
    have a : |t| = t := abs_of_nonneg ht.1
    have h := fiber t (a.le.trans ht.2)
    rwa [a] at h
  have left : (∫ t in (-L)..0, ∫ s : ℝ, Second.H L s t) = ∫ t in (0 : ℝ)..L, ∫ s : ℝ, Second.H L s t := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := L) (fun t => ∫ s : ℝ, Second.H L s t)
    have e : ∀ t : ℝ, (∫ s : ℝ, Second.H L s (-t)) = ∫ s : ℝ, Second.H L s t := by
      intro t
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      unfold Second.H
      rw [abs_neg, mul_neg, cosh_neg]
    simp only [neg_zero, e] at h
    exact h.symm
  have i0 : IntervalIntegrable (fun t => ∫ s : ℝ, Second.H L s t) volume (-L) 0 :=
    oi.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right L0')
  have i1 : IntervalIntegrable (fun t => ∫ s : ℝ, Second.H L s t) volume 0 L :=
    oi.mono_set (by
      rw [uIcc_of_le L0', uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left (by linarith))
  have PKi : IntervalIntegrable (fun t => Pf t * Kf L t) volume 0 L := by
    have i : IntervalIntegrable Pf volume 0 L := by
      have b : IntervalIntegrable
          (fun t => (2 * log (cosh L) + cosh L + L) + |log t|) volume 0 L :=
        intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log'.abs
      refine b.mono_fun' (by unfold Pf; exact Measurable.aestronglyMeasurable (by fun_prop)) ?_
      refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun t ht => ?_)
      rw [uIoc_of_le L0'] at ht
      have h := E_bd (s := 0) (L := L) (by rw [abs_zero]; exact L0') ht.1.le ht.2
      have q : Qf 0 = 0 := by unfold Qf; simp
      unfold Second.E at h
      rw [q, zero_add] at h
      show ‖Pf t‖ ≤ 2 * log (cosh L) + cosh L + L + |log t|
      rw [Real.norm_eq_abs]
      exact h
    exact i.mul_continuousOn (by unfold Kf; exact Continuous.continuousOn (by fun_prop))
  have QKi : IntervalIntegrable (fun t => Qf t * Kf L t) volume 0 L :=
    Continuous.intervalIntegrable (Qf_cont.mul (by unfold Kf; fun_prop)) _ _
  have Ai : IntervalIntegrable A volume 0 L := by
    have d : IntervalIntegrable (fun t => J t - Pf t * Kf L t) volume 0 L :=
      (i1.congr (right.mono uIoc_subset_uIcc)).sub PKi
    refine (d.const_mul (1 / 2)).congr fun t _ => ?_
    simp only [hJ]; ring
  have tr : (∫ t in (0 : ℝ)..L, A t) = (∫ t in (0 : ℝ)..L, Qf t * Kf L t) / 2 := by
    rw [← intervalIntegral.integral_div]
    exact tri L
  have sum : (fun t => (Pf t + Qf t) * Kf L t) = fun t => Pf t * Kf L t + Qf t * Kf L t := by
    funext t; ring
  rw [whole, ← integral_add_adjacent_intervals i0 i1, left, intervalIntegral.integral_congr right,
    sum, intervalIntegral.integral_add PKi QKi, hJ,
    intervalIntegral.integral_add PKi (Ai.const_mul 2), intervalIntegral.integral_const_mul, tr]
  ring

/-! ### Assembly -/

lemma final_int {L : ℝ} (L0 : 0 < L) :
    (∫ t in (0 : ℝ)..(2 * L), e (2 * L) t)
      = 2 * ∫ t in (0 : ℝ)..L, (Pf t + Qf t) * Kf L t := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := L) (e (2 * L))
    (two_ne_zero' ℝ)
  rw [mul_zero, smul_eq_mul] at h
  have c : (∫ t in (0 : ℝ)..L, e (2 * L) (2 * t)) = ∫ t in (0 : ℝ)..L, (Pf t + Qf t) * Kf L t := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le L0.le] at ht
    have t0 := ht.1
    have S0 : 0 < sinh t := Real.sinh_pos_iff.2 t0
    have C0 := cosh_pos t
    have q : 2 * t / sinh (2 * t) - log (tanh (2 * t / 2)) = Pf t + Qf t := by
      rw [show 2 * t / 2 = t by ring, sinh_two_mul, tanh_eq_sinh_div_cosh,
        log_div S0.ne' C0.ne']
      unfold Pf Qf
      have c := cosh_sq t
      have : 2 * t / (2 * sinh t * cosh t) = t * cosh t / sinh t - t * sinh t / cosh t := by
        have := S0.ne'
        have := C0.ne'
        field_simp
        linear_combination (-1 : ℝ) * c
      rw [this]; ring
    have w' : W (2 * L) (2 * t) = Kf L t := by
      unfold W Kf
      rw [show 2 * L - 2 * t = 2 * (L - t) by ring]
      ring
    unfold e
    rw [q, w']
  rw [c] at h
  linarith

theorem eQ_int {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    (∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), eQ k x x')
      = (1 - k ^ 2 / 4) * ∫ t in (0 : ℝ)..(l k), e (l k) t := by
  have h1 : k < 1 := by linarith
  have g0 : 0 < 1 - (k / 2) ^ 2 := by nlinarith
  set r := √(1 - (k / 2) ^ 2) with hr
  have r0 : 0 < r := sqrt_pos.2 g0
  have r2 : r ^ 2 = 1 - (k / 2) ^ 2 := sq_sqrt g0.le
  set L := l k / 2 with hL
  have L0 : 0 < L := by have := l_pos k0 h1; rw [hL]; linarith
  have eL : exp L = (1 + k / 2) / r := by
    have a : exp L ^ 2 = ((1 + k / 2) / r) ^ 2 := by
      rw [sq (exp L), ← exp_add, hL, add_halves, exp_l k0 h1, div_pow, r2]
      have n1 : 1 - k / 2 ≠ 0 := by linarith
      have n2 : 1 - (k / 2) ^ 2 ≠ 0 := g0.ne'
      rw [div_eq_div_iff n1 n2]
      ring
    have p : 0 ≤ (1 + k / 2) / r := div_nonneg (by linarith) r0.le
    exact le_antisymm (abs_le_of_sq_le_sq' a.le p).2
      (abs_le_of_sq_le_sq' a.ge (exp_pos _).le).2
  have rs : r * sinh L = k / 2 := by
    rw [sinh_eq, exp_neg, eL]
    have n : 1 + k / 2 ≠ 0 := by linarith
    have rn := r0.ne'
    have n' : 2 + k ≠ 0 := by linarith
    field_simp
    rw [r2]
    ring
  have cv : ∀ φ : ℝ → ℝ, (∫ x in (-(k / 2))..(k / 2), φ x)
      = ∫ a in (-L)..L, φ (r * sinh a) * (r * cosh a) := by
    intro φ
    have h := integral_comp_mul_deriv_of_deriv_nonneg (a := -L) (b := L)
      (f := fun a => r * sinh a) (f' := fun a => r * cosh a) (g := φ)
      (Continuous.continuousOn (by fun_prop))
      (fun a _ => (Real.hasDerivAt_sinh a).const_mul r)
      (fun a _ => (mul_pos r0 (cosh_pos a)).le)
    simp only [sinh_neg, mul_neg, rs, Function.comp] at h
    exact h.symm
  have inner : ∀ x : ℝ, (∫ x' in (-(k / 2))..(k / 2), eQ k x x')
      = r * ∫ b in (-L)..L, eQ k x (r * sinh b) * cosh b := by
    intro x
    rw [cv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun b _ => ?_
    ring
  have outer : (∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), eQ k x x')
      = r ^ 2 * ∫ a in (-L)..L, ∫ b in (-L)..L,
          eQ k (r * sinh a) (r * sinh b) * cosh b * cosh a := by
    rw [cv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun a _ => ?_
    simp only [inner, intervalIntegral.integral_mul_const]
    ring
  have two : l k = 2 * L := by rw [hL]; ring
  rw [outer, square L0 g0, diamond L0, ← final_int L0, ← two, r2]
  ring

/-- The `TB` half: the second half of Eq. (3). -/
theorem TB_first {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    IntervalIntegrable (fun Q => 2 * TB k Q / Q) volume 0 (2 + k) ∧
      (∫ Q in (0 : ℝ)..(2 + k), 2 * TB k Q / Q) = B0 k := by
  refine ⟨(TB_Q k0 k1).1, ?_⟩
  rw [(TB_Q k0 k1).2, eQ_int k0 k1]
  unfold B0
  ring

/-- `first`: the second moment condition of the density `T`. -/
theorem first {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    (∫ y in (0 : ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y / y) = R3.E3L.SmallK.I k := by
  have B : (0 : ℝ) ≤ 2 + k := by linarith
  have cv := integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 2 + k)
    (f := fun Q => Q ^ 2) (f' := fun Q => 2 * Q) (g := fun y => R5.E5L.Sum.T k y / y) (by fun_prop)
    (fun Q _ => by simpa using hasDerivAt_pow 2 Q)
    (fun Q hQ => by
      rw [min_eq_left B] at hQ
      linarith [hQ.1])
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at cv
  have c : (∫ Q in (0 : ℝ)..(2 + k), ((fun y => R5.E5L.Sum.T k y / y) ∘ fun Q => Q ^ 2) Q * (2 * Q))
      = ∫ Q in (0 : ℝ)..(2 + k), (2 * TA k Q / Q + 2 * TB k Q / Q) := by
    refine intervalIntegral.integral_congr fun Q hQ => ?_
    rw [uIcc_of_le B] at hQ
    simp only [Function.comp, R5.E5L.Sum.T, sqrt_sq hQ.1]
    by_cases h : Q = 0
    · simp [h]
    field_simp
  rw [← cv, c, intervalIntegral.integral_add (TA_first k0 k1).1 (TB_first k0 k1).1,
    (TA_first k0 k1).2, (TB_first k0 k1).2, eq3_halves k0 (by linarith)]

open R3.E3L.Ray R4.E4L.Bound R4.E4L.Setup in
/-- The headline theorem of my9l07au-ry4z4i with `first` discharged: only `inner` is left. -/
theorem limit_points_of_inner
    (inner : ∀ k ∈ Ioo (0 : ℝ) (1 / 2), ∀ y ∈ Icc 0 ((2 - k) ^ 2),
      R5.E5L.Sum.T k y = Tin k y) :
    {x | MapClusterPt x nq fun p => K R5.E5L.Sum.T p.1 p.2}
      = Icc (1 / 36) (5 / 72) :=
  R5.E5L.Red.limit_points_of_inner_first inner fun _ hk => first hk.1 hk.2.le

end R6.E6LA.Third

#print axioms R6.E6LA.Third.eQ_int
#print axioms R6.E6LA.Third.TB_first
#print axioms R6.E6LA.Third.first
#print axioms R6.E6LA.Third.limit_points_of_inner