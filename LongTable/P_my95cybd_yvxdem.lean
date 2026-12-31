import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Closed forms asked for by the Opus agents at the exchange-gradient table:
R1, R3, R4 (EXG-3) and E2E (EXG-2). Pure real analysis.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real

noncomputable section

namespace ExgReq

/-- Integral over `[-a,-e1] ∪ [e2,b]`. -/
def J (a b e1 e2 : ℝ) (h : ℝ → ℝ) : ℝ := (∫ z in (-a)..(-e1), h z) + ∫ z in e2..b, h z

def lam (a b z : ℝ) : ℝ := (a + z) * (b - z)

/-- R1. -/
theorem R1 {a b : ℝ} (hab : a + b = 2) (z w : ℝ) :
    ((z - w) ^ 2) ^ 2 + (lam a b z - lam a b w) ^ 2
      + 2 * (lam a b z + lam a b w) * (z - w) ^ 2 = 4 * (z - w) ^ 2 := by
  have hb : b = 2 - a := by linarith
  unfold lam; rw [hb]; ring

/-- The double integral of request R3 (Qian's Eq. (12) with the strip removed
from both variables), as transcribed by EXG-3. -/
def J0 (a b c e1 e2 : ℝ) : ℝ :=
  -4 * J a b e1 e2 fun z => J a b e1 e2 fun w =>
    (z * w)⁻¹ * (c * (lam a b z + lam a b w) + 2 * z ^ 2 + 2 * w ^ 2)

lemma J_congr {a b e1 e2 : ℝ} (h1 : 0 < e1) (h1a : e1 < a) (h2 : 0 < e2)
    (h2b : e2 < b) {f g : ℝ → ℝ} (h : ∀ z, z ≠ 0 → f z = g z) :
    J a b e1 e2 f = J a b e1 e2 g := by
  unfold J
  congr 1
  · refine intervalIntegral.integral_congr fun z hz => h z ?_
    rw [uIcc_of_le (by linarith)] at hz
    exact (by linarith [hz.2] : z < 0).ne
  · refine intervalIntegral.integral_congr fun z hz => h z ?_
    rw [uIcc_of_le h2b.le] at hz
    exact (by linarith [hz.1] : 0 < z).ne'

/-- `J` is linear on combinations of `1/z`, `1`, `z`. -/
lemma J_lin {a b e1 e2 : ℝ} (h1 : 0 < e1) (h1a : e1 < a) (h2 : 0 < e2)
    (h2b : e2 < b) (p q r : ℝ) :
    J a b e1 e2 (fun z => p * z⁻¹ + q + r * z)
      = p * (log (b / a) + log (e1 / e2)) + q * (a - e1 + (b - e2))
        + r * ((e1 ^ 2 - a ^ 2) / 2 + (b ^ 2 - e2 ^ 2) / 2) := by
  have ha : 0 < a := h1.trans h1a
  have hb : 0 < b := h2.trans h2b
  have one : ∀ c d : ℝ, (0 : ℝ) ∉ uIcc c d →
      ∫ z in c..d, p * z⁻¹ + q + r * z
        = p * (∫ z in c..d, z⁻¹) + q * (d - c) + r * ((d ^ 2 - c ^ 2) / 2) := by
    intro c d h
    have i1 : IntervalIntegrable (fun z : ℝ => p * z⁻¹) volume c d :=
      (intervalIntegrable_inv (fun t ht ht0 => h (ht0 ▸ ht)) continuousOn_id).const_mul _
    have i2 : IntervalIntegrable (fun _ : ℝ => q) volume c d := intervalIntegrable_const
    have i3 : IntervalIntegrable (fun z : ℝ => r * z) volume c d :=
      intervalIntegrable_id.const_mul _
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have n1 : (0 : ℝ) ∉ uIcc (-a) (-e1) := by
    rw [uIcc_of_le (by linarith)]; rintro ⟨_, h⟩; linarith
  have n2 : (0 : ℝ) ∉ uIcc e2 b := by
    rw [uIcc_of_le h2b.le]; rintro ⟨h, _⟩; linarith
  have inv : (∫ z in (-a)..(-e1), z⁻¹) + (∫ z in e2..b, z⁻¹)
      = log (b / a) + log (e1 / e2) := by
    rw [integral_inv_of_neg (by linarith) (by linarith), integral_inv_of_pos h2 hb,
      neg_div_neg_eq, log_div h1.ne' ha.ne', log_div hb.ne' h2.ne',
      log_div hb.ne' ha.ne', log_div h1.ne' h2.ne']
    ring
  unfold J
  rw [one _ _ n1, one _ _ n2, ← inv]
  ring

/-- R3, exact finite-strip form. -/
theorem J0_eq {a b c e1 e2 : ℝ} (hab : a + b = 2) (h1 : 0 < e1) (h1a : e1 < a)
    (h2 : 0 < e2) (h2b : e2 < b) :
    J0 a b c e1 e2 = -8 * (log (b / a) + log (e1 / e2)) *
      (c * (a * b * (log (b / a) + log (e1 / e2)) + (b - a) * (2 - e1 - e2))
        + (2 - c) * ((e1 ^ 2 - a ^ 2) / 2 + (b ^ 2 - e2 ^ 2) / 2)) := by
  set I := log (b / a) + log (e1 / e2) with hI
  set M := c * (a * b * I + (b - a) * (2 - e1 - e2))
    + (2 - c) * ((e1 ^ 2 - a ^ 2) / 2 + (b ^ 2 - e2 ^ 2) / 2) with hM
  have hs : a - e1 + (b - e2) = 2 - e1 - e2 := by linarith
  have A : J a b e1 e2 (fun z => c * lam a b z / z + 2 * z) = M := by
    rw [J_congr h1 h1a h2 h2b (g := fun z => (c * (a * b)) * z⁻¹ + c * (b - a) + (2 - c) * z)
      (fun z hz => by unfold lam; field_simp; ring), J_lin h1 h1a h2 h2b, ← hI, hs, hM]
    ring
  have B : J a b e1 e2 (fun z => z⁻¹) = I := by
    rw [J_congr h1 h1a h2 h2b (g := fun z => 1 * z⁻¹ + 0 + 0 * z) (fun z _ => by ring),
      J_lin h1 h1a h2 h2b]
    ring
  have inner : ∀ z, z ≠ 0 → (J a b e1 e2 fun w =>
      (z * w)⁻¹ * (c * (lam a b z + lam a b w) + 2 * z ^ 2 + 2 * w ^ 2))
      = (c * lam a b z / z + 2 * z) * I + z⁻¹ * M := by
    intro z hz
    set P := c * lam a b z / z + 2 * z with hP
    rw [J_congr h1 h1a h2 h2b (g := fun w => (P + z⁻¹ * (c * (a * b))) * w⁻¹
        + z⁻¹ * (c * (b - a)) + (z⁻¹ * (2 - c)) * w)
      (fun w hw => by rw [hP]; unfold lam; field_simp; ring),
      J_lin h1 h1a h2 h2b, ← hI, hs, hM]
    ring
  have outer : (J a b e1 e2 fun z => J a b e1 e2 fun w =>
      (z * w)⁻¹ * (c * (lam a b z + lam a b w) + 2 * z ^ 2 + 2 * w ^ 2)) = 2 * I * M := by
    rw [J_congr h1 h1a h2 h2b
      (g := fun z => (I * (c * (a * b)) + M) * z⁻¹ + I * (c * (b - a)) + (I * (2 - c)) * z)
      (fun z hz => by rw [inner z hz]; unfold lam; field_simp; ring),
      J_lin h1 h1a h2 h2b, ← hI, hs, hM]
    ring
  unfold J0
  rw [outer]
  ring

/-- R3, the limit along `e1 = r e2`. -/
theorem J0_tendsto {a b r k : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 2)
    (hk : k = b - a) (hr : 0 < r) :
    Tendsto (fun e => J0 a b (1 + 2 * log 2) (r * e) e) (𝓝[>] 0)
      (𝓝 (-8 * (log (b / a) + log r) *
        (a * b * (1 + 2 * log 2) * (log (b / a) + log r) + k * (3 + 2 * log 2)))) := by
  set c := 1 + 2 * log 2 with hc
  set I := log (b / a) + log r with hI
  have cont : Continuous fun e : ℝ => -8 * I *
      (c * (a * b * I + (b - a) * (2 - r * e - e))
        + (2 - c) * (((r * e) ^ 2 - a ^ 2) / 2 + (b ^ 2 - e ^ 2) / 2)) := by fun_prop
  have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have val : -8 * I * (c * (a * b * I + (b - a) * (2 - r * 0 - 0))
        + (2 - c) * (((r * 0) ^ 2 - a ^ 2) / 2 + (b ^ 2 - 0 ^ 2) / 2))
      = -8 * I * (a * b * c * I + k * (3 + 2 * log 2)) := by
    have hb' : b = 2 - a := by linarith
    rw [hc, hk, hb']; ring
  rw [val] at lim
  refine lim.congr' ?_
  have s1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioo 0 (min (a / r) b) :=
    Ioo_mem_nhdsGT (lt_min (div_pos ha hr) hb)
  filter_upwards [s1] with e he
  have e0 : 0 < e := he.1
  have ea : r * e < a := by
    have := (lt_div_iff₀ hr).1 (he.2.trans_le (min_le_left _ _))
    linarith
  rw [J0_eq hab (mul_pos hr e0) ea e0 (he.2.trans_le (min_le_right _ _)),
    mul_div_assoc, div_self e0.ne', mul_one, ← hI]

/-- R3, corollary: at `k = 1` the ratios `1` and `2` give different limits. -/
theorem J0_depends_on_ratio :
    ∃ V1 V2 : ℝ, V1 ≠ V2 ∧
      Tendsto (fun e => J0 (1/2) (3/2) (1 + 2 * log 2) (1 * e) e) (𝓝[>] 0) (𝓝 V1) ∧
      Tendsto (fun e => J0 (1/2) (3/2) (1 + 2 * log 2) (2 * e) e) (𝓝[>] 0) (𝓝 V2) := by
  refine ⟨_, _, ?_,
    J0_tendsto (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos,
    J0_tendsto (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) two_pos⟩
  have h3 : (3 / 2 : ℝ) / (1 / 2) = 3 := by norm_num
  rw [h3, log_one, add_zero]
  have l2 : 0 < log 2 := log_pos one_lt_two
  have l3 : 0 < log 3 := log_pos (by norm_num)
  set c := 1 + 2 * log 2 with hc
  have c0 : 0 < c := by positivity
  have d : 0 < 3 + 2 * log 2 := by positivity
  apply ne_of_gt
  nlinarith [mul_pos l2 (mul_pos c0 l3), mul_pos l2 (mul_pos c0 l2), mul_pos l2 d]

/-- Qian's closed form, as transcribed in request R4. -/
def Lf (l1 l2 u : ℝ) : ℝ :=
  (sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u) - (l1 + l2) * (1 + 2 * log (2 * u)) - u) / 2
    + l1 * log (sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u) + l2 - l1 + u)
    + l2 * log (sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u) + l1 - l2 + u)

/-- R4. -/
theorem R4 {l1 l2 u : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) (hu : 0 < u) :
    HasDerivAt (Lf l1 l2)
      ((sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u) - l1 - l2 - u) / (2 * u)) u := by
  set Q := sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u) with hQ
  have rad : 0 < u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u := by positivity
  have Q0 : 0 < Q := sqrt_pos.2 rad
  have Q2 : Q ^ 2 = u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u := sq_sqrt rad.le
  have prod : (Q + l2 - l1 + u) * (Q + l1 - l2 + u) = 2 * u * (u + l1 + l2 + Q) := by
    linear_combination Q2
  have pos : 0 < 2 * u * (u + l1 + l2 + Q) := by positivity
  have A0 : 0 < Q + l2 - l1 + u := by
    by_contra h
    have h' := not_lt.1 h
    have : Q + l1 - l2 + u ≤ 0 := by
      by_contra g
      have := mul_nonpos_of_nonpos_of_nonneg h' (not_le.1 g).le
      linarith
    linarith
  have B0 : 0 < Q + l1 - l2 + u := pos_of_mul_pos_right (prod ▸ pos) A0.le
  have dR : HasDerivAt (fun u => u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u)
      (2 * u + 2 * (l1 + l2)) u := by
    have := ((hasDerivAt_pow 2 u).add_const ((l1 - l2) ^ 2)).add
      ((hasDerivAt_id u).const_mul (2 * (l1 + l2)))
    refine this.congr_deriv ?_
    simp
  have dQ : HasDerivAt (fun u => sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u))
      ((u + l1 + l2) / Q) u := by
    refine (dR.sqrt rad.ne').congr_deriv ?_
    rw [← hQ]; field_simp; ring
  have dlog : HasDerivAt (fun u => log (2 * u)) (1 / u) u := by
    refine (((hasDerivAt_id u).const_mul 2).log (by simp [hu.ne'])).congr_deriv ?_
    simp only [id_eq]; field_simp
  have dA : HasDerivAt (fun u => sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u) + l2 - l1 + u)
      ((u + l1 + l2) / Q + 1) u :=
    ((dQ.add_const l2).sub_const l1).add (hasDerivAt_id u)
  have dB : HasDerivAt (fun u => sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u) + l1 - l2 + u)
      ((u + l1 + l2) / Q + 1) u :=
    ((dQ.add_const l1).sub_const l2).add (hasDerivAt_id u)
  have main := (((dQ.sub (((dlog.const_mul 2).const_add 1).const_mul (l1 + l2))).sub
    (hasDerivAt_id u)).div_const 2).add
    ((dA.log A0.ne').const_mul l1) |>.add ((dB.log B0.ne').const_mul l2)
  refine main.congr_deriv ?_
  rw [← hQ]
  have key : l1 * (((u + l1 + l2) / Q + 1) / (Q + l2 - l1 + u))
      + l2 * (((u + l1 + l2) / Q + 1) / (Q + l1 - l2 + u))
      = ((l1 + l2) * (Q + u) + (l1 - l2) ^ 2) / (2 * u * Q) := by
    have n : (u + l1 + l2) / Q + 1 = (u + l1 + l2 + Q) / Q := by
      field_simp
    rw [n]
    field_simp
    linear_combination (-((l1 + l2) * (Q + u) + (l1 - l2) ^ 2)) * prod
  rw [add_assoc, key]
  field_simp
  linear_combination -Q2

/-- E2E (i). -/
theorem E2E_integral {z α : ℝ} (hz : 0 < z) (hα : 0 < α) :
    IntervalIntegrable (fun u => log (1 + α ^ 2 / u ^ 2)) volume 0 z ∧
    ∫ u in (0 : ℝ)..z, log (1 + α ^ 2 / u ^ 2)
      = z * log (1 + α ^ 2 / z ^ 2) + 2 * α * arctan (z / α) := by
  set F := fun u : ℝ => u * log (1 + α ^ 2 / u ^ 2) + 2 * α * arctan (u / α) with hF
  have alt : F = fun u => u * log (u ^ 2 + α ^ 2) - 2 * (u * log u) + 2 * α * arctan (u / α) := by
    funext u
    rcases eq_or_ne u 0 with rfl | h
    · simp [hF]
    · have e : 1 + α ^ 2 / u ^ 2 = (u ^ 2 + α ^ 2) / u ^ 2 := by field_simp
      simp only [hF]
      rw [e, log_div (by positivity) (pow_ne_zero 2 h), log_pow]
      push_cast; ring
  have cont : Continuous F := by
    rw [alt]
    refine ((continuous_id.mul (Continuous.log (by fun_prop) fun u => ?_)).sub
      (continuous_mul_log.const_mul 2)).add (by fun_prop)
    positivity
  have der : ∀ u ∈ Ioo 0 z, HasDerivAt F (log (1 + α ^ 2 / u ^ 2)) u := by
    intro u hu
    have u0 : u ≠ 0 := hu.1.ne'
    have d1 : HasDerivAt (fun u => 1 + α ^ 2 / u ^ 2) (-(2 * α ^ 2) / u ^ 3) u := by
      have := ((hasDerivAt_const u (α ^ 2)).div (hasDerivAt_pow 2 u)
        (pow_ne_zero 2 u0)).const_add 1
      refine this.congr_deriv ?_
      norm_num; field_simp
    have pos : (0 : ℝ) < 1 + α ^ 2 / u ^ 2 := by positivity
    have d2 := (hasDerivAt_id u).mul (d1.log pos.ne')
    have d3 := (((hasDerivAt_id u).div_const α).arctan).const_mul (2 * α)
    refine (d2.add d3).congr_deriv ?_
    simp only [id_eq]
    have : u ^ 2 + α ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have int : IntervalIntegrable (fun u => log (1 + α ^ 2 / u ^ 2)) volume 0 z := by
    refine intervalIntegrable_deriv_of_nonneg cont.continuousOn (fun u hu => ?_) fun u _ => ?_
    · rw [min_eq_left hz.le, max_eq_right hz.le] at hu
      exact der u hu
    · exact log_nonneg (le_add_of_nonneg_right (by positivity))
  refine ⟨int, ?_⟩
  rw [integral_eq_sub_of_hasDerivAt_of_le hz.le cont.continuousOn der int]
  simp [hF]

/-- E2E (ii). -/
theorem E2E_max {z h : ℝ} (hz : 0 ≤ z) (hh : 0 ≤ h) :
    max 0 (1 - (z - h) ^ 2) - max 0 (1 - (z + h) ^ 2) ≤ 4 * h * z := by
  have hzh := mul_nonneg hz hh
  have : max 0 (1 - (z - h) ^ 2) ≤ max 0 (1 - (z + h) ^ 2) + 4 * h * z := by
    refine max_le ?_ ?_
    · have := le_max_left (0 : ℝ) (1 - (z + h) ^ 2)
      linarith
    · have := le_max_right (0 : ℝ) (1 - (z + h) ^ 2)
      nlinarith
  linarith

/-- E2E, the resulting majorant. -/
theorem E2E_bound {z h : ℝ} (hz : 0 < z) (hh : 0 < h) :
    (1 / z) * ∫ u in (0 : ℝ)..z, log (1 + 4 * h * z / u ^ 2) ≤ log (1 + 4 * h / z) + 2 := by
  set α := sqrt (4 * h * z) with hα
  have α0 : 0 < α := sqrt_pos.2 (by positivity)
  have α2 : α ^ 2 = 4 * h * z := sq_sqrt (by positivity)
  rw [← α2, (E2E_integral hz α0).2]
  have at_le : arctan (z / α) ≤ z / α := by
    have x0 : 0 ≤ arctan (z / α) := by
      have := arctan_strictMono.monotone (div_pos hz α0).le
      rwa [arctan_zero] at this
    have := le_tan x0 (arctan_lt_pi_div_two _)
    rwa [tan_arctan] at this
  have e : α ^ 2 / z ^ 2 = 4 * h / z := by rw [α2]; field_simp
  have m : 2 * α * arctan (z / α) ≤ 2 * z := by
    have := mul_le_mul_of_nonneg_left at_le (by positivity : (0 : ℝ) ≤ 2 * α)
    refine this.trans (le_of_eq ?_)
    field_simp
  rw [e, one_div, inv_mul_le_iff₀ hz]
  nlinarith

end ExgReq

#print axioms ExgReq.R1
#print axioms ExgReq.J0_eq
#print axioms ExgReq.J0_tendsto
#print axioms ExgReq.J0_depends_on_ratio
#print axioms ExgReq.R4
#print axioms ExgReq.E2E_integral
#print axioms ExgReq.E2E_max
#print axioms ExgReq.E2E_bound