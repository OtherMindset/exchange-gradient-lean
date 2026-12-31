import LongTable.P_my98pdxl_qlkfgo
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
Exchange gradient. The file's `I` (from my98pdxl-qlkfgo) transcribes Eq. (3) of arXiv:1506.08342v2.
Here it is split as `A0 + B0`, the values that #my9k0svd-rbq8mb finds on paper for the two halves
of `∫ T dy / y`. That `A0` and `B0` are those integrals is not in this file.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R3.E3L.SmallK

noncomputable section

namespace R5.E5.Halves

/-- `W(t) = (L-t) cosh t + sinh (L-t)`. -/
def W (L t : ℝ) : ℝ := (L - t) * cosh t + sinh (L - t)

/-- The integrand of the second half. -/
def e (L t : ℝ) : ℝ := (t / sinh t - log (tanh (t / 2))) * W L t

def A0 (k : ℝ) : ℝ :=
  (1 - k ^ 2 / 4) * l k ^ 2 / (2 * k ^ 2) + l k / k - log (k ^ 2 / (4 - k ^ 2)) / 2

def B0 (k : ℝ) : ℝ := -((1 - k ^ 2 / 4) / k ^ 2) * ∫ t in (0 : ℝ)..l k, e (l k) t

/-- `W` has the primitive `M = 2 sinh(t/2) N`, which vanishes at `0`. -/
def N (L t : ℝ) : ℝ := (L - t) * cosh (t / 2) + sinh (t / 2) + sinh (L - t / 2)

def M (L t : ℝ) : ℝ := (L - t) * sinh t + cosh t - 1 + cosh L - cosh (L - t)

lemma M_eq (L t : ℝ) : M L t = 2 * sinh (t / 2) * N L t := by
  have a : sinh t = 2 * sinh (t / 2) * cosh (t / 2) := by rw [← sinh_two_mul]; ring_nf
  have b : cosh t = cosh (t / 2) ^ 2 + sinh (t / 2) ^ 2 := by rw [← cosh_two_mul]; ring_nf
  have c : cosh (t / 2) ^ 2 = sinh (t / 2) ^ 2 + 1 := cosh_sq (t / 2)
  have d : cosh L = cosh (L - t / 2) * cosh (t / 2) + sinh (L - t / 2) * sinh (t / 2) := by
    rw [← cosh_add]; ring_nf
  have f : cosh (L - t) = cosh (L - t / 2) * cosh (t / 2) - sinh (L - t / 2) * sinh (t / 2) := by
    rw [← cosh_sub]; ring_nf
  unfold M N
  rw [d, f, a, b, c]
  ring

lemma M_deriv (L t : ℝ) : HasDerivAt (M L) (W L t) t := by
  have h1 : HasDerivAt (fun t : ℝ => L - t) (-1) t := (hasDerivAt_id t).const_sub L
  have h := ((((h1.mul (Real.hasDerivAt_sinh t)).add (Real.hasDerivAt_cosh t)).sub_const 1).add_const
    (cosh L)).sub h1.cosh
  refine h.congr_deriv ?_
  unfold W
  ring

/-- `log tanh (t/2) * M`, written so that it is continuous at `0`. -/
def J (L t : ℝ) : ℝ :=
  2 * N L t * (sinh (t / 2) * log (sinh (t / 2))) - log (cosh (t / 2)) * M L t

lemma J_cont (L : ℝ) : Continuous (J L) := by
  have c1 : Continuous (N L) := by unfold N; fun_prop
  have c2 : Continuous (M L) := by unfold M; fun_prop
  have c3 : Continuous fun t : ℝ => sinh (t / 2) * log (sinh (t / 2)) :=
    continuous_mul_log.comp (by fun_prop : Continuous fun t : ℝ => sinh (t / 2))
  have c4 : Continuous fun t : ℝ => log (cosh (t / 2)) :=
    (by fun_prop : Continuous fun t : ℝ => cosh (t / 2)).log fun t => (cosh_pos _).ne'
  unfold J
  exact ((continuous_const.mul c1).mul c3).sub (c4.mul c2)

lemma J_eq {L t : ℝ} (t0 : 0 < t) : J L t = log (tanh (t / 2)) * M L t := by
  have s : 0 < sinh (t / 2) := Real.sinh_pos_iff.2 (by linarith)
  rw [tanh_eq_sinh_div_cosh, log_div s.ne' (cosh_pos _).ne', J, M_eq]
  ring

lemma logtanh_deriv {t : ℝ} (t0 : 0 < t) :
    HasDerivAt (fun t : ℝ => log (tanh (t / 2))) (1 / sinh t) t := by
  have s : 0 < sinh (t / 2) := Real.sinh_pos_iff.2 (by linarith)
  have c := cosh_pos (t / 2)
  have h2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have h := (h2.sinh.log s.ne').sub (h2.cosh.log c.ne')
  have a : sinh t = 2 * sinh (t / 2) * cosh (t / 2) := by rw [← sinh_two_mul]; ring_nf
  have b : cosh (t / 2) ^ 2 = sinh (t / 2) ^ 2 + 1 := cosh_sq (t / 2)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds t0] with x x0
    have s : 0 < sinh (x / 2) := Real.sinh_pos_iff.2 (by linarith)
    show log (tanh (x / 2)) = log (sinh (x / 2)) - log (cosh (x / 2))
    rw [tanh_eq_sinh_div_cosh, log_div s.ne' (cosh_pos _).ne']
  · rw [a]
    field_simp
    linear_combination b

/-- A primitive, on `(0, ∞)`, of `e L t - t (1 + coth t) (L - t + sinh L)`. -/
def E (L t : ℝ) : ℝ :=
  -(L + sinh L + cosh L + 1) * t ^ 2 / 2 + t ^ 3 / 3 - J L t + (L + sinh L) * t
    + 2 * (1 - cosh L) * log (cosh (t / 2))

lemma E_cont (L : ℝ) : Continuous (E L) := by
  have c4 : Continuous fun t : ℝ => log (cosh (t / 2)) :=
    (by fun_prop : Continuous fun t : ℝ => cosh (t / 2)).log fun t => (cosh_pos _).ne'
  have := J_cont L
  unfold E
  fun_prop

lemma E_deriv {L t : ℝ} (t0 : 0 < t) :
    HasDerivAt (E L) (e L t - t * (1 + cosh t / sinh t) * (L - t + sinh L)) t := by
  have s : 0 < sinh t := Real.sinh_pos_iff.2 t0
  have c := cosh_pos (t / 2)
  have h2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have hJ : HasDerivAt (J L) (1 / sinh t * M L t + log (tanh (t / 2)) * W L t) t := by
    refine ((logtanh_deriv t0).mul (M_deriv L t)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds t0] with x x0 using J_eq x0
  have h := ((((((hasDerivAt_pow 2 t).const_mul (-(L + sinh L + cosh L + 1))).div_const 2).add
    ((hasDerivAt_pow 3 t).div_const 3)).sub hJ).add
    ((hasDerivAt_id t).const_mul (L + sinh L))).add
    ((h2.cosh.log c.ne').const_mul (2 * (1 - cosh L)))
  refine h.congr_deriv ?_
  have a : sinh t = 2 * sinh (t / 2) * cosh (t / 2) := by rw [← sinh_two_mul]; ring_nf
  have b : cosh t = cosh (t / 2) ^ 2 + sinh (t / 2) ^ 2 := by rw [← cosh_two_mul]; ring_nf
  have d : cosh (t / 2) ^ 2 = sinh (t / 2) ^ 2 + 1 := cosh_sq (t / 2)
  have hs : 0 < sinh (t / 2) := Real.sinh_pos_iff.2 (by linarith)
  have th : sinh (t / 2) / cosh (t / 2) = (cosh t - 1) / sinh t := by
    rw [a, b, d]; field_simp; ring
  have th' : sinh (t / 2) * (1 / 2) / cosh (t / 2) = (cosh t - 1) / sinh t / 2 := by
    rw [← th]; ring
  rw [th']
  unfold e W M
  rw [sinh_sub, cosh_sub]
  have pyt : cosh t ^ 2 = sinh t ^ 2 + 1 := cosh_sq t
  have := s.ne'
  norm_num
  field_simp
  ring

/-- Common majorant for the integrands on `(0, L]`. -/
lemma phi_int {L : ℝ} (L0 : 0 < L) :
    IntervalIntegrable (fun t => t / sinh t - log (tanh (t / 2))) volume 0 L := by
  have c4 : Continuous fun t : ℝ => log (cosh (t / 2)) :=
    (by fun_prop : Continuous fun t : ℝ => cosh (t / 2)).log fun t => (cosh_pos _).ne'
  have g : IntervalIntegrable (fun t : ℝ => 1 + log (cosh (t / 2)) + log 2 - log t) volume 0 L :=
    (((continuous_const.add c4).add continuous_const).intervalIntegrable 0 L).sub
      intervalIntegral.intervalIntegrable_log'
  refine g.mono_fun' ?_ ?_
  · have m : Measurable fun t : ℝ => t / sinh t - log (sinh (t / 2) / cosh (t / 2)) :=
      (measurable_id.div (by fun_prop)).sub (measurable_log.comp
        ((by fun_prop : Measurable fun t : ℝ => sinh (t / 2)).div (by fun_prop)))
    simp only [tanh_eq_sinh_div_cosh]
    exact m.aestronglyMeasurable
  · rw [uIoc_of_le L0.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
    have t0 := ht.1
    have s : 0 < sinh t := Real.sinh_pos_iff.2 t0
    have s2 : 0 < sinh (t / 2) := Real.sinh_pos_iff.2 (by linarith)
    have c := cosh_pos (t / 2)
    have le1 : t / sinh t ≤ 1 := (div_le_one s).2 (Real.self_le_sinh_iff.2 t0.le)
    have ge0 : 0 ≤ t / sinh t := by positivity
    have i : log (tanh (t / 2)) = log (sinh (t / 2)) - log (cosh (t / 2)) := by
      rw [tanh_eq_sinh_div_cosh, log_div s2.ne' c.ne']
    have lo : log t - log 2 ≤ log (sinh (t / 2)) := by
      rw [← log_div t0.ne' two_ne_zero]
      exact log_le_log (by positivity) (Real.self_le_sinh_iff.2 (by linarith))
    have up : log (sinh (t / 2)) ≤ log (cosh (t / 2)) :=
      log_le_log s2 (sinh_lt_cosh _).le
    beta_reduce
    rw [Real.norm_eq_abs, abs_of_nonneg (by rw [i]; linarith), i]
    linarith

lemma e_int {L : ℝ} (L0 : 0 < L) : IntervalIntegrable (e L) volume 0 L := by
  have c : Continuous (W L) := by unfold W; fun_prop
  exact (phi_int L0).mul_continuousOn c.continuousOn

/-- The integrand of Eq. (3) after `x = a² exp (2t)`. -/
def r (L t : ℝ) : ℝ := t * (1 + cosh t / sinh t) * (L - t + sinh L)

lemma r_int {L : ℝ} (L0 : 0 < L) : IntervalIntegrable (r L) volume 0 L := by
  have c : Continuous fun t : ℝ => L - t + sinh L := by fun_prop
  refine IntervalIntegrable.mul_continuousOn (f := fun t => t * (1 + cosh t / sinh t))
    (g := fun t => L - t + sinh L) ?_ c.continuousOn
  have g : IntervalIntegrable (fun t : ℝ => t + cosh t) volume 0 L :=
    (by fun_prop : Continuous fun t : ℝ => t + cosh t).intervalIntegrable 0 L
  refine g.mono_fun' ?_ ?_
  · have m : Measurable fun t : ℝ => t * (1 + cosh t / sinh t) :=
      measurable_id.mul (measurable_const.add
        ((by fun_prop : Measurable fun t : ℝ => cosh t).div (by fun_prop)))
    exact m.aestronglyMeasurable
  · rw [uIoc_of_le L0.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
    have t0 := ht.1
    have s : 0 < sinh t := Real.sinh_pos_iff.2 t0
    have c := cosh_pos t
    have le1 : t / sinh t ≤ 1 := (div_le_one s).2 (Real.self_le_sinh_iff.2 t0.le)
    have i : t * (1 + cosh t / sinh t) = t + t / sinh t * cosh t := by ring
    have ge0 : 0 ≤ t / sinh t := by positivity
    beta_reduce
    rw [Real.norm_eq_abs, i, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right le1 c.le]

/-- By parts: the two integrals differ by an elementary term. -/
theorem parts {L : ℝ} (L0 : 0 < L) :
    (∫ t in (0 : ℝ)..L, e L t) = (∫ t in (0 : ℝ)..L, r L t) + (E L L - E L 0) := by
  have d := integral_eq_sub_of_hasDerivAt_of_le L0.le (E_cont L).continuousOn
    (fun t ht => E_deriv (L := L) ht.1) ((e_int L0).sub (r_int L0))
  have s := intervalIntegral.integral_sub (e_int L0) (r_int L0)
  rw [← d]
  have : (∫ t in (0 : ℝ)..L, (e L t - r L t)) = ∫ t in (0 : ℝ)..L,
      (e L t - t * (1 + cosh t / sinh t) * (L - t + sinh L)) := rfl
  linarith

lemma exp_l {k : ℝ} (h0 : 0 < k) (h1 : k < 1) : exp (l k) = (1 + k / 2) / (1 - k / 2) :=
  exp_log (div_pos (by linarith) (by linarith))

lemma sinh_l {k : ℝ} (h0 : 0 < k) (h1 : k < 1) : sinh (l k) = k / (1 - k ^ 2 / 4) := by
  have a : (1 - k / 2 : ℝ) ≠ 0 := by linarith
  have b : (1 + k / 2 : ℝ) ≠ 0 := by linarith
  have c : (4 - k ^ 2 : ℝ) ≠ 0 := by nlinarith
  have a' : (2 - k : ℝ) ≠ 0 := by linarith
  have b' : (2 + k : ℝ) ≠ 0 := by linarith
  rw [sinh_eq, exp_neg, exp_l h0 h1]
  field_simp
  ring

lemma cosh_l {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    cosh (l k) = (1 + k ^ 2 / 4) / (1 - k ^ 2 / 4) := by
  have a : (1 - k / 2 : ℝ) ≠ 0 := by linarith
  have b : (1 + k / 2 : ℝ) ≠ 0 := by linarith
  have c : (4 - k ^ 2 : ℝ) ≠ 0 := by nlinarith
  have a' : (2 - k : ℝ) ≠ 0 := by linarith
  have b' : (2 + k : ℝ) ≠ 0 := by linarith
  rw [cosh_eq, exp_neg, exp_l h0 h1]
  field_simp
  ring

lemma l_pos {k : ℝ} (h0 : 0 < k) (h1 : k < 1) : 0 < l k :=
  log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)

lemma I_r {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    I k = 1 / (2 * k ^ 2) * ((1 + k / 2) * l k ^ 2 * ((1 - k / 2) * l k / 3 + (1 + k / 2))
      - 2 * (1 - k ^ 2 / 4) * ∫ t in (0 : ℝ)..l k, r (l k) t) := by
  have c : (4 - k ^ 2 : ℝ) ≠ 0 := by nlinarith
  have L0 := l_pos h0 h1
  have s : (∫ t in (0 : ℝ)..2 * l k, h t * br k t)
      = 2 * ∫ t in (0 : ℝ)..l k, h (2 * t) * br k (2 * t) := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := l k)
      (f := fun t => h t * br k t) 2
    rw [this, mul_zero]
  have s2 : (∫ t in (0 : ℝ)..l k, h (2 * t) * br k (2 * t))
      = ∫ t in (0 : ℝ)..l k, -(1 - k ^ 2 / 4) * r (l k) t := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le L0.le] at ht
    have t0 := ht.1
    have sp : 0 < sinh t := Real.sinh_pos_iff.2 t0
    have hh : h (2 * t) = t * (1 + cosh t / sinh t) := by
      have e1 : exp (-(2 * t)) = exp (-t) * exp (-t) := by rw [← exp_add]; ring_nf
      have e2 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
      have p := exp_pos (-t)
      have lt1 : exp (-t) * exp (-t) < 1 := by rw [← e1]; rw [← Real.exp_zero]; exact exp_lt_exp.2 (by linarith)
      have n1 : 1 - exp (-t) * exp (-t) ≠ 0 := by linarith
      unfold h
      rw [e1, div_eq_iff n1]
      have k1 : (1 + cosh t / sinh t) * (1 - exp (-t) * exp (-t)) = 2 := by
        have a : 1 - exp (-t) * exp (-t) = 2 * sinh t * exp (-t) := by
          rw [sinh_eq]; linear_combination -e2
        have b : (1 + cosh t / sinh t) * (2 * sinh t * exp (-t))
            = 2 * (sinh t + cosh t) * exp (-t) := by field_simp
        rw [a, b, sinh_add_cosh]
        linear_combination 2 * e2
      linear_combination -t * k1
    unfold r br
    rw [hh, sinh_l h0 h1]
    field_simp
    ring
  unfold I
  rw [subst_x h0 h1, s, s2, intervalIntegral.integral_const_mul]
  ring

/-- Eq. (3) is the sum of the two halves. -/
theorem eq3_halves {k : ℝ} (h0 : 0 < k) (h1 : k < 1) : I k = A0 k + B0 k := by
  have g0 : (0 : ℝ) < 1 - k ^ 2 / 4 := by nlinarith
  have g4 : (4 - k ^ 2 : ℝ) ≠ 0 := by nlinarith
  have L0 := l_pos h0 h1
  have sL := sinh_l h0 h1
  have cL := cosh_l h0 h1
  set L := l k with hL
  have ch : cosh (L / 2) ^ 2 = 1 / (1 - k ^ 2 / 4) := by
    have a := cosh_sq (L / 2)
    have b : cosh L = cosh (L / 2) ^ 2 + sinh (L / 2) ^ 2 := by rw [← cosh_two_mul]; ring_nf
    have c : cosh (L / 2) ^ 2 = (cosh L + 1) / 2 := by linarith
    rw [c, cL]; field_simp; ring
  have lc : log (cosh (L / 2)) = -(log (1 - k ^ 2 / 4) / 2) := by
    have a : log (cosh (L / 2) ^ 2) = 2 * log (cosh (L / 2)) := by rw [log_pow]; norm_num
    rw [ch, one_div, log_inv] at a
    linarith
  have th : tanh (L / 2) = k / 2 := by
    have s2 : 0 < sinh (L / 2) := Real.sinh_pos_iff.2 (by linarith)
    have a : sinh L = 2 * sinh (L / 2) * cosh (L / 2) := by rw [← sinh_two_mul]; ring_nf
    have c := cosh_pos (L / 2)
    have : sinh (L / 2) / cosh (L / 2) = sinh L / 2 / cosh (L / 2) ^ 2 := by
      rw [a]; field_simp
    rw [tanh_eq_sinh_div_cosh, this, ch, sL]
    field_simp
  have e0 : E L 0 = 0 := by simp [E, J, M]
  have eL : E L L = -(L + sinh L + cosh L + 1) * L ^ 2 / 2 + L ^ 3 / 3
      - log (k / 2) * (2 * (cosh L - 1)) + (L + sinh L) * L
      + 2 * (1 - cosh L) * -(log (1 - k ^ 2 / 4) / 2) := by
    unfold E
    rw [J_eq L0, th, lc]
    congr 3
    unfold M
    rw [sub_self, cosh_zero]
    ring
  have lg : log (k ^ 2 / (4 - k ^ 2)) = 2 * log (k / 2) - log (1 - k ^ 2 / 4) := by
    have : k ^ 2 / (4 - k ^ 2) = (k / 2) ^ 2 / (1 - k ^ 2 / 4) := by
      have : (4 - k ^ 2 : ℝ) ≠ 0 := by nlinarith
      field_simp
      norm_num
    rw [this, log_div (by positivity) g0.ne', log_pow]
    norm_num
  rw [I_r h0 h1]
  unfold A0 B0
  rw [← hL, parts L0, e0, eL, lg, sL, cL]
  have := h0.ne'
  have := g0.ne'
  field_simp
  ring

/-- A concrete instance, `k = 1/2`, where `l = log (5/3)`. -/
theorem eq3_halves_half : I (1 / 2) = A0 (1 / 2) + B0 (1 / 2) ∧ l (1 / 2) = log (5 / 3) :=
  ⟨eq3_halves (by norm_num) (by norm_num), by unfold l; norm_num⟩

end R5.E5.Halves

#print axioms R5.E5.Halves.eq3_halves
#print axioms R5.E5.Halves.eq3_halves_half
#print axioms R5.E5.Halves.parts