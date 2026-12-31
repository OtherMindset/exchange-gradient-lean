import LongTable.P_mya34sox_pa5rs1
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
Exchange gradient, the hypothesis `first` of `R5.E5L.Red.limit_points_of_inner_first`, part 2 of 3:
the double integral of `eQ` in coordinates. Target of part 3: `∫₀^{(2+k)²} T(y)/y dy = I k`, with `T = TA + TB` from my9kwrr2-gbc57d and
my9kugkb-f4911i and `I` from my98pdxl-qlkfgo. The `TA` half is my9lclgw-zgzr2j, `I = A0 + B0` is
my9kgpw3-svz8sn, the `Q`-integral of the `TB` half is part 1. That `T` is the density of the
many-body integral is a paper derivation and is not machine-checked.
-/

open intervalIntegral MeasureTheory Set Real
open R5.E5L.Sum R5.E5L.Eq6 R5.E5.Halves R3.E3L.SmallK R6.E6LA.First

noncomputable section

set_option maxHeartbeats 800000

namespace R6.E6LA.Second

/-! ### `eQ` in the coordinates `x = √g sinh a` -/

def Qf (s : ℝ) : ℝ := log (cosh s) - s * sinh s / cosh s
def Pf (t : ℝ) : ℝ := t * cosh t / sinh t - log (sinh t)
def E (s t : ℝ) : ℝ := Qf s + Pf t

lemma alg {m C S s t Cs Ss Ct : ℝ} (m0 : 0 < m) (C0 : 0 < C) (S0 : 0 < S)
    (e1 : exp t = Ct + S) (e2 : exp (-t) = Ct - S) (e3 : exp s = Cs + Ss)
    (e4 : exp (-s) = Cs - Ss) (hC : Cs = C) :
    (m * C * exp t * log (m * C * exp t) - m * C * exp (-t) * log (m * C * exp (-t))
      - m * S * exp s * log (m * S * exp s) - m * S * exp (-s) * log (m * S * exp (-s)))
      / (2 * (m * C * S)) = log C - s * Ss / C + (t * Ct / S - log S) := by
  have l : ∀ A u : ℝ, 0 < A → log (m * A * exp u) = log m + log A + u := fun A u A0 => by
    rw [log_mul (mul_pos m0 A0).ne' (exp_pos _).ne', log_mul m0.ne' A0.ne', log_exp]
  rw [l C t C0, l C (-t) C0, l S s S0, l S (-s) S0, e1, e2, e3, e4, hC]
  have := m0.ne'
  have := C0.ne'
  have := S0.ne'
  field_simp
  ring

lemma eQ_symm (k x x' : ℝ) : eQ k x x' = eQ k x' x := by
  unfold eQ
  rw [abs_sub_comm x' x, add_comm (R k x') (R k x)]
  ring

lemma eQ_gt {k a b : ℝ} (g0 : 0 < 1 - (k / 2) ^ 2) (ab : b < a) :
    eQ k (√(1 - (k / 2) ^ 2) * sinh a) (√(1 - (k / 2) ^ 2) * sinh b)
      = E ((a + b) / 2) ((a - b) / 2) := by
  set r := √(1 - (k / 2) ^ 2) with hr
  have r0 : 0 < r := sqrt_pos.2 g0
  have r2 : r ^ 2 = 1 - (k / 2) ^ 2 := sq_sqrt g0.le
  have Rv : ∀ z : ℝ, R k (r * sinh z) = r * cosh z := by
    intro z
    unfold R
    rw [mul_pow, r2, show 1 - (k / 2) ^ 2 + (1 - (k / 2) ^ 2) * sinh z ^ 2
      = (r * cosh z) ^ 2 by rw [mul_pow, r2, cosh_sq]; ring]
    exact sqrt_sq (mul_nonneg r0.le (cosh_pos _).le)
  obtain ⟨s, t, rfl, rfl⟩ : ∃ s t : ℝ, a = s + t ∧ b = s - t :=
    ⟨(a + b) / 2, (a - b) / 2, by ring, by ring⟩
  have t0 : 0 < t := by linarith
  rw [show (s + t + (s - t)) / 2 = s by ring, show (s + t - (s - t)) / 2 = t by ring]
  have S0 : 0 < sinh t := Real.sinh_pos_iff.2 t0
  have C0 := cosh_pos s
  have d : |r * sinh (s + t) - r * sinh (s - t)| = 2 * r * cosh s * sinh t := by
    have e : r * sinh (s + t) - r * sinh (s - t) = 2 * r * cosh s * sinh t := by
      rw [sinh_add, sinh_sub]; ring
    rw [e, abs_of_pos (by positivity)]
  have u : r * cosh (s + t) + r * cosh (s - t) + 2 * r * cosh s * sinh t
      = 2 * r * cosh s * exp t := by
    rw [← cosh_add_sinh t, cosh_add, cosh_sub]; ring
  have v : r * cosh (s + t) + r * cosh (s - t) - 2 * r * cosh s * sinh t
      = 2 * r * cosh s * exp (-t) := by
    rw [← cosh_sub_sinh t, cosh_add, cosh_sub]; ring
  have p : r * cosh (s + t) - r * cosh (s - t) + 2 * r * cosh s * sinh t
      = 2 * r * sinh t * exp s := by
    rw [← cosh_add_sinh s, cosh_add, cosh_sub]; ring
  have h : r * cosh (s - t) - r * cosh (s + t) + 2 * r * cosh s * sinh t
      = 2 * r * sinh t * exp (-s) := by
    rw [← cosh_sub_sinh s, cosh_add, cosh_sub]; ring
  unfold eQ
  rw [Rv, Rv, d, u, v, p, h]
  exact alg (m := 2 * r) (by positivity) C0 S0 (cosh_add_sinh t).symm (cosh_sub_sinh t).symm
    (cosh_add_sinh s).symm (cosh_sub_sinh s).symm rfl

lemma eQ_sinh {k a b : ℝ} (g0 : 0 < 1 - (k / 2) ^ 2) (ab : b ≠ a) :
    eQ k (√(1 - (k / 2) ^ 2) * sinh a) (√(1 - (k / 2) ^ 2) * sinh b)
      = E ((a + b) / 2) |(a - b) / 2| := by
  rcases lt_or_gt_of_ne ab with h | h
  · rw [abs_of_pos (by linarith : 0 < (a - b) / 2)]
    exact eQ_gt g0 h
  · rw [eQ_symm, eQ_gt g0 h, abs_of_neg (by linarith : (a - b) / 2 < 0), add_comm b a]
    congr 1
    ring

/-! ### Bounds and measurability -/

def H (L s t : ℝ) : ℝ :=
  if |s| + |t| ≤ L then E s |t| * (cosh (2 * s) + cosh (2 * t)) else 0

lemma sinh_le_mul {t : ℝ} (t0 : 0 ≤ t) : sinh t ≤ t * cosh t := by
  have i : (∫ x in (0 : ℝ)..t, cosh x) = sinh t := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sinh x)
      (continuous_cosh.intervalIntegrable _ _), sinh_zero, sub_zero]
  have m := intervalIntegral.integral_mono_on (μ := volume) t0
    (continuous_cosh.intervalIntegrable 0 t) (intervalIntegrable_const (c := cosh t))
    (fun x hx => cosh_le_cosh.2 (by rw [abs_of_nonneg hx.1, abs_of_nonneg t0]; exact hx.2))
  rwa [i, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at m

lemma E_bd {L s τ : ℝ} (hs : |s| ≤ L) (τ0 : 0 ≤ τ) (τL : τ ≤ L) :
    |E s τ| ≤ (2 * log (cosh L) + cosh L + L) + |log τ| := by
  have L0 : 0 ≤ L := (abs_nonneg s).trans hs
  have lc : 0 ≤ log (cosh L) := log_nonneg (one_le_cosh L)
  have cs := cosh_pos s
  have q1 : 0 ≤ log (cosh s) := log_nonneg (one_le_cosh s)
  have q2 : log (cosh s) ≤ log (cosh L) :=
    log_le_log cs (cosh_le_cosh.2 (by rwa [abs_of_nonneg L0]))
  have q3 : |s * sinh s / cosh s| ≤ L := by
    have a : |sinh s| ≤ cosh s := by
      rw [abs_le]
      constructor
      · have := exp_pos s
        rw [← cosh_add_sinh] at this; linarith
      · exact (sinh_lt_cosh s).le
    rw [abs_div, abs_mul, abs_of_pos cs, div_le_iff₀ cs]
    exact mul_le_mul hs a (abs_nonneg _) L0
  have Q : |Qf s| ≤ log (cosh L) + L := by
    unfold Qf
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg q1]
    linarith
  have P : |Pf τ| ≤ log (cosh L) + cosh L + |log τ| := by
    rcases τ0.eq_or_lt with h | h
    · subst h
      simp only [Pf, sinh_zero, div_zero, log_zero, sub_zero, abs_zero, add_zero]
      exact add_nonneg lc (cosh_pos _).le
    have S0 : 0 < sinh τ := Real.sinh_pos_iff.2 h
    have a : τ ≤ sinh τ := self_le_sinh_iff.2 τ0
    have b := sinh_le_mul τ0
    have cc : cosh τ ≤ cosh L :=
      cosh_le_cosh.2 (by rw [abs_of_nonneg τ0, abs_of_nonneg L0]; exact τL)
    have p1 : 0 ≤ τ * cosh τ / sinh τ := div_nonneg (mul_nonneg τ0 (cosh_pos _).le) S0.le
    have p2 : τ * cosh τ / sinh τ ≤ cosh L := by
      rw [div_le_iff₀ S0]
      have := mul_le_mul a cc (cosh_pos _).le S0.le
      rwa [mul_comm (sinh τ)] at this
    have r1 : 1 ≤ sinh τ / τ := (one_le_div h).2 a
    have r2 : sinh τ / τ ≤ cosh L := by
      rw [div_le_iff₀ h]
      exact b.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right cc τ0)
    have l1 : 0 ≤ log (sinh τ / τ) := log_nonneg r1
    have l2 : log (sinh τ / τ) ≤ log (cosh L) := log_le_log (by linarith) r2
    have l3 : log (sinh τ) = log (sinh τ / τ) + log τ := by
      rw [log_div S0.ne' h.ne']; ring
    unfold Pf
    rw [l3]
    have x := neg_abs_le (log τ)
    have y := le_abs_self (log τ)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  unfold E
  refine (abs_add_le _ _).trans ?_
  linarith

lemma H_int {L : ℝ} (L0 : 0 < L) :
    Integrable (fun p : ℝ × ℝ => H L p.2 p.1) (volume.prod volume) := by
  set M := 2 * log (cosh L) + cosh L + L with hM
  have M0 : 0 ≤ M := by
    have := log_nonneg (one_le_cosh L)
    have := cosh_pos L
    positivity
  set C := 2 * cosh (2 * L) with hC
  have m : Measurable fun p : ℝ × ℝ => H L p.2 p.1 := by
    unfold H E Qf Pf
    refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const
    fun_prop
  set f := (Icc (-L) L).indicator (fun t : ℝ => (M + |log t|) * C) with hf
  set g := (Icc (-L) L).indicator (fun _ : ℝ => (1 : ℝ)) with hg
  have fi : Integrable f := by
    rw [hf, integrable_indicator_iff measurableSet_Icc,
      ← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact (intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log'.abs).mul_const C
  have gi : Integrable g := by
    rw [hg, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  refine (Integrable.mul_prod fi gi).mono' m.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  obtain ⟨t, s⟩ := p
  have f0 : 0 ≤ f t := indicator_nonneg (fun x _ =>
    mul_nonneg (add_nonneg M0 (abs_nonneg _)) (by positivity)) _
  have g0 : 0 ≤ g s := indicator_nonneg (fun _ _ => zero_le_one) _
  show ‖H L s t‖ ≤ f t * g s
  rw [Real.norm_eq_abs]
  unfold H
  split
  · rename_i h
    have s0 := abs_nonneg s
    have t0 := abs_nonneg t
    have sL : |s| ≤ L := by linarith
    have tL : |t| ≤ L := by linarith
    have eb := E_bd sL t0 tL
    rw [log_abs, ← hM] at eb
    have cb : |cosh (2 * s) + cosh (2 * t)| ≤ C := by
      have c : ∀ z : ℝ, |z| ≤ L → cosh (2 * z) ≤ cosh (2 * L) := fun z hz =>
        cosh_le_cosh.2 (by
          rw [abs_mul, abs_mul, abs_of_pos L0]
          exact mul_le_mul_of_nonneg_left hz (abs_nonneg _))
      rw [abs_of_pos (add_pos (cosh_pos _) (cosh_pos _)), hC]
      linarith [c s sL, c t tL]
    rw [hf, hg, indicator_of_mem (mem_Icc.2 (abs_le.1 tL)),
      indicator_of_mem (mem_Icc.2 (abs_le.1 sL)), mul_one, abs_mul]
    exact mul_le_mul eb cb (abs_nonneg _) (add_nonneg M0 (abs_nonneg _))
  · rw [abs_zero]
    exact mul_nonneg f0 g0

lemma cosh_prod (X Y : ℝ) :
    cosh (X - Y) * cosh (X + Y) = (cosh (2 * X) + cosh (2 * Y)) / 2 := by
  rw [cosh_sub, cosh_add, cosh_two_mul, cosh_two_mul]
  linear_combination (cosh Y ^ 2 - 1 / 2) * cosh_sq X + (sinh X ^ 2 + 1 / 2) * cosh_sq Y

/-! ### From the square in `(a, b)` to the diamond in `(s, t)` -/

lemma square {L k : ℝ} (L0 : 0 < L) (g0 : 0 < 1 - (k / 2) ^ 2) :
    (∫ a in (-L)..L, ∫ b in (-L)..L,
        eQ k (√(1 - (k / 2) ^ 2) * sinh a) (√(1 - (k / 2) ^ 2) * sinh b) * cosh b * cosh a)
      = ∫ t : ℝ, ∫ s : ℝ, H L s t := by
  have LL : -L ≤ L := by linarith
  set r := √(1 - (k / 2) ^ 2) with hr
  have inner : ∀ a : ℝ, a ∈ Icc (-L) L →
      (∫ b in (-L)..L, eQ k (r * sinh a) (r * sinh b) * cosh b * cosh a)
        = ∫ t : ℝ, H L (a - t) t := by
    intro a ha
    set K := (Icc (-L) L).indicator
      (fun b => eQ k (r * sinh a) (r * sinh b) * cosh b * cosh a) with hK
    have e1 : (∫ b in (-L)..L, eQ k (r * sinh a) (r * sinh b) * cosh b * cosh a)
        = ∫ b : ℝ, K b := by
      rw [intervalIntegral.integral_of_le LL, ← integral_Icc_eq_integral_Ioc, hK,
        MeasureTheory.integral_indicator measurableSet_Icc]
    have e2 : (∫ t : ℝ, K (a - 2 * t)) = |(2 : ℝ)⁻¹| • ∫ b : ℝ, K b := by
      have h := Measure.integral_comp_mul_left (fun z => K (a + z)) (-2)
      rw [MeasureTheory.integral_add_left_eq_self K a] at h
      rw [show |(2 : ℝ)⁻¹| = |(-2 : ℝ)⁻¹| by rw [inv_neg, abs_neg], ← h]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      show K (a - 2 * t) = K (a + -2 * t)
      congr 1
      ring
    have e3 : (∫ t : ℝ, K (a - 2 * t)) = ∫ t : ℝ, H L (a - t) t * (1 / 2) := by
      refine integral_congr_ae ?_
      filter_upwards [MeasureTheory.Measure.ae_ne volume (0 : ℝ)] with t t0
      have iff_ : a - 2 * t ∈ Icc (-L) L ↔ |a - t| + |t| ≤ L := by
        obtain ⟨h1, h2⟩ := ha
        rw [mem_Icc]
        rcases abs_cases (a - t) with ⟨u, _⟩ | ⟨u, _⟩ <;>
          rcases abs_cases t with ⟨v, _⟩ | ⟨v, _⟩ <;> rw [u, v] <;>
          constructor <;> intro h <;> (try obtain ⟨h3, h4⟩ := h) <;>
          (try constructor) <;> linarith
      by_cases h : a - 2 * t ∈ Icc (-L) L
      · have ne : a - 2 * t ≠ a := by
          intro c; apply t0; linarith
        rw [hK, indicator_of_mem h]
        unfold H
        rw [if_pos (iff_.1 h), eQ_sinh g0 ne,
          show (a + (a - 2 * t)) / 2 = a - t by ring, show (a - (a - 2 * t)) / 2 = t by ring]
        have c : cosh (a - 2 * t) * cosh a = (cosh (2 * (a - t)) + cosh (2 * t)) / 2 := by
          have h := cosh_prod (a - t) t
          rwa [show a - t - t = a - 2 * t by ring, show a - t + t = a by ring] at h
        rw [mul_assoc, c]
        ring
      · rw [hK, indicator_of_notMem h]
        unfold H
        rw [if_neg (fun c => h (iff_.2 c)), zero_mul]
    rw [e1]
    rw [e2, MeasureTheory.integral_mul_const, smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)] at e3
    linarith
  have outer : (∫ a in (-L)..L, ∫ b in (-L)..L,
        eQ k (r * sinh a) (r * sinh b) * cosh b * cosh a)
      = ∫ a : ℝ, ∫ t : ℝ, H L (a - t) t := by
    have z : ∀ a : ℝ, a ∉ Icc (-L) L → (∫ t : ℝ, H L (a - t) t) = 0 := by
      intro a ha
      have : ∀ t : ℝ, H L (a - t) t = 0 := by
        intro t
        unfold H
        rw [if_neg]
        intro c
        apply ha
        have := abs_add_le (a - t) t
        rw [sub_add_cancel] at this
        exact mem_Icc.2 (abs_le.1 (this.trans c))
      simp only [this, MeasureTheory.integral_zero]
    rw [intervalIntegral.integral_of_le LL, ← integral_Icc_eq_integral_Ioc,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero z]
    exact setIntegral_congr_fun measurableSet_Icc inner
  have shear : Integrable (Function.uncurry fun a t : ℝ => H L (a - t) t)
      (volume.prod volume) :=
    ((measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (H_int L0)).swap
  rw [outer, integral_integral_swap shear]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  exact MeasureTheory.integral_sub_right_eq_self (fun s => H L s t) t

end R6.E6LA.Second

#print axioms R6.E6LA.Second.eQ_sinh
#print axioms R6.E6LA.Second.H_int
#print axioms R6.E6LA.Second.square