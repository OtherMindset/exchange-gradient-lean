import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The Fock self-energy with a screened interaction, and its derivative in the chemical potential.

Units `e = m = 1`. The formulas are this file's transcription of arXiv:2602.00237v1, manuscript.tex:
`V` of lines 339-342, `SigF` of lines 1155-1157, `Lam2` of lines 1172-1174, `Del2` of lines 1227-1229,
and the relation of lines 1222-1225, each after the frequency integral, which turns the free propagator
into (minus) the occupation `Theta(mu_0 - p^2/2)`. A momentum is `((x, y), z)`; the outer momentum has
length `p > 0` and lies on the third axis. -/

noncomputable section
open MeasureTheory Set Filter Topology Real

namespace R16.Y16B.Fock

abbrev Mom := (ℝ × ℝ) × ℝ
def nsq (q : Mom) : ℝ := q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2
/-- the screened interaction `4π/(q² + λ²)` -/
def V (lam : ℝ) (q : Mom) : ℝ := 4 * π / (nsq q + lam ^ 2)
/-- `Σ_F(p) = -∫_{|q|<K} V(q - p) d³q/(2π)³`, `K` the Fermi wave number -/
def SigF (K lam p : ℝ) : ℝ := -(1 / (2 * π) ^ 3) * ∫ q in {q : Mom | nsq q < K ^ 2}, V lam (q - ((0, 0), p))
/-- `Δ₂(p) = -∫_{|q|<K} V(q - p)² d³q/(2π)³` -/
def Del2 (K lam p : ℝ) : ℝ := -(1 / (2 * π) ^ 3) * ∫ q in {q : Mom | nsq q < K ^ 2}, V lam (q - ((0, 0), p)) ^ 2
/-- `Λ₂(p)`: minus the derivative of `Σ_F(p)` in the chemical potential `K²/2`, the screening held fixed -/
def Lam2 (K lam p : ℝ) : ℝ := -deriv (fun μ => SigF (√(2 * μ)) lam p) (K ^ 2 / 2)

/-! ### The integrals -/

lemma disc {R : ℝ} (R0 : 0 ≤ R) (G Γ : ℝ → ℝ) (hc : ContinuousOn G (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivAt Γ (G t) t) :
    ∫ x : ℝ × ℝ, (if x.1 ^ 2 + x.2 ^ 2 < R then G (x.1 ^ 2 + x.2 ^ 2) else 0) = π * (Γ R - Γ 0) := by
  rw [← integral_comp_polarCoord_symm]
  have e : ∀ x : ℝ × ℝ, x.1 • (fun x : ℝ × ℝ => if x.1 ^ 2 + x.2 ^ 2 < R then G (x.1 ^ 2 + x.2 ^ 2) else 0)
      (polarCoord.symm x) = (x.1 * if x.1 ^ 2 < R then G (x.1 ^ 2) else 0) * (fun _ => (1:ℝ)) x.2 := by
    intro x
    have h : (x.1 * cos x.2) ^ 2 + (x.1 * sin x.2) ^ 2 = x.1 ^ 2 := by
      linear_combination x.1 ^ 2 * sin_sq_add_cos_sq x.2
    simp only [polarCoord_symm_apply, h, smul_eq_mul, mul_one]
  simp_rw [e]
  rw [polarCoord_target, Measure.volume_eq_prod, setIntegral_prod_mul
    (fun r : ℝ => r * if r ^ 2 < R then G (r ^ 2) else 0) (fun _ => (1:ℝ))]
  have s0 := sqrt_nonneg R
  have h1 : ∫ r in Ioi (0:ℝ), (r * if r ^ 2 < R then G (r ^ 2) else 0) = (Γ R - Γ 0) / 2 := by
    have a : ∫ r in Ioi (0:ℝ), (r * if r ^ 2 < R then G (r ^ 2) else 0)
        = ∫ r in Ioo (0:ℝ) (√R), r * G (r ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      congr 1; funext r
      by_cases h0 : 0 < r
      · by_cases h : r ^ 2 < R
        · have : r < √R := lt_sqrt_of_sq_lt h
          simp [indicator, h0, h, this]
        · have : ¬ r < √R := fun h' => h ((lt_sqrt h0.le).1 h')
          simp [indicator, h0, h, this]
      · simp [indicator, h0]
    rw [a, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le s0]
    have d : ∀ r ∈ uIcc 0 (√R), HasDerivAt (fun r => Γ (r ^ 2) / 2) (r * G (r ^ 2)) r := by
      intro r _
      have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      have := (HasDerivAt.comp (h₂ := Γ) (h := fun r : ℝ => r ^ 2) r (hd (r ^ 2) (sq_nonneg r)) h2).div_const 2
      refine this.congr_deriv ?_
      ring
    have c : Continuous fun r : ℝ => r * G (r ^ 2) :=
      continuous_id.mul (hc.comp_continuous (continuous_pow 2) fun r => sq_nonneg r)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _), sq_sqrt R0]
    simp; ring
  rw [h1]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, smul_eq_mul, mul_one]
  rw [Measure.real, volume_Ioo, ENNReal.toReal_ofReal (by linarith [pi_pos])]
  ring

lemma ball {K : ℝ} (K0 : 0 < K) (H Γ : ℝ → ℝ → ℝ) (h : Continuous fun q : Mom => H q.2 (q.1.1 ^ 2 + q.1.2 ^ 2))
    (hc : ∀ z, ContinuousOn (H z) (Ici 0)) (hd : ∀ z t, 0 ≤ t → HasDerivAt (Γ z) (H z t) t) :
    ∫ q in {q : Mom | nsq q < K ^ 2}, H q.2 (q.1.1 ^ 2 + q.1.2 ^ 2)
      = ∫ z in (-K)..K, π * (Γ z (K ^ 2 - z ^ 2) - Γ z 0) := by
  have ms : MeasurableSet {q : Mom | nsq q < K ^ 2} := by
    unfold nsq; exact measurableSet_lt (by fun_prop) measurable_const
  have io : IntegrableOn (fun q : Mom => H q.2 (q.1.1 ^ 2 + q.1.2 ^ 2)) {q : Mom | nsq q < K ^ 2} := by
    refine (h.continuousOn.integrableOn_compact (K := (Icc (-K) K ×ˢ Icc (-K) K) ×ˢ Icc (-K) K)
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)).mono_set fun q hq => ?_
    have hq : q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2 < K ^ 2 := hq
    have t : ∀ a : ℝ, a ^ 2 ≤ K ^ 2 → a ∈ Icc (-K) K := fun a ha => abs_le.1 (abs_le_of_sq_le_sq ha K0.le)
    exact ⟨⟨t _ (by nlinarith [sq_nonneg q.1.2, sq_nonneg q.2]), t _ (by nlinarith [sq_nonneg q.1.1, sq_nonneg q.2])⟩,
      t _ (by nlinarith [sq_nonneg q.1.1, sq_nonneg q.1.2])⟩
  rw [← integral_indicator ms, Measure.volume_eq_prod, integral_prod_symm _ ((integrable_indicator_iff ms).2 io)]
  have inn : ∀ z : ℝ, ∫ x : ℝ × ℝ, {q : Mom | nsq q < K ^ 2}.indicator (fun q : Mom => H q.2 (q.1.1 ^ 2 + q.1.2 ^ 2)) (x, z)
      = (Ioc (-K) K).indicator (fun z => π * (Γ z (K ^ 2 - z ^ 2) - Γ z 0)) z := by
    intro z
    have e : ∀ x : ℝ × ℝ, {q : Mom | nsq q < K ^ 2}.indicator (fun q : Mom => H q.2 (q.1.1 ^ 2 + q.1.2 ^ 2)) (x, z)
        = if x.1 ^ 2 + x.2 ^ 2 < K ^ 2 - z ^ 2 then H z (x.1 ^ 2 + x.2 ^ 2) else 0 := by
      intro x
      simp only [indicator, mem_ofPred_eq, nsq, lt_sub_iff_add_lt]
      by_cases h : x.1 ^ 2 + x.2 ^ 2 + z ^ 2 < K ^ 2 <;> simp [h]
    simp_rw [e]
    by_cases hz : z ^ 2 ≤ K ^ 2
    · rw [disc (sub_nonneg.2 hz) _ _ (hc z) (hd z)]
      have a := abs_le.1 (abs_le_of_sq_le_sq hz K0.le)
      by_cases hz' : z = -K
      · subst hz'; simp [indicator]
      · rw [indicator_of_mem (show z ∈ Ioc (-K) K from ⟨lt_of_le_of_ne a.1 (Ne.symm hz'), a.2⟩)]
    · rw [indicator_of_notMem (fun h => hz (sq_le_sq' h.1.le h.2))]
      have : ∀ x : ℝ × ℝ, ¬ x.1 ^ 2 + x.2 ^ 2 < K ^ 2 - z ^ 2 := fun x hx => by
        nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      simp [this]
  simp_rw [inn]
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by linarith)]

/-- the logarithm and the two arctangents of the closed forms -/
def Lg (K lam p : ℝ) : ℝ := log ((K + p) ^ 2 + lam ^ 2) - log ((K - p) ^ 2 + lam ^ 2)
def At (K lam p : ℝ) : ℝ := arctan ((K + p) / lam) + arctan ((K - p) / lam)

section closed
variable {K lam p : ℝ}

lemma lin_pos (l0 : 0 < lam) {z : ℝ} (hz : z ∈ uIcc (-K) K) (K0 : 0 < K) :
    0 < K ^ 2 - z ^ 2 + (z - p) ^ 2 + lam ^ 2 := by
  rw [uIcc_of_le (by linarith)] at hz
  have : 0 ≤ K ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
  positivity

lemma dlin (z : ℝ) : HasDerivAt (fun z => K ^ 2 - z ^ 2 + (z - p) ^ 2 + lam ^ 2) (-(2 * p)) z := by
  have := (((hasDerivAt_pow 2 z).const_sub (K ^ 2)).add (((hasDerivAt_id z).sub_const p).pow 2)).add_const (lam ^ 2)
  refine this.congr_deriv ?_
  simp; ring

lemma dquad (z : ℝ) : HasDerivAt (fun z => (z - p) ^ 2 + lam ^ 2) (2 * (z - p)) z := by
  have := (((hasDerivAt_id z).sub_const p).pow 2).add_const (lam ^ 2)
  refine this.congr_deriv ?_
  simp

lemma dat (l0 : 0 < lam) (z : ℝ) :
    HasDerivAt (fun z => arctan ((z - p) / lam)) (lam / ((z - p) ^ 2 + lam ^ 2)) z := by
  have h := (((hasDerivAt_id z).sub_const p).div_const lam).arctan
  refine h.congr_deriv ?_
  have : 0 < (z - p) ^ 2 + lam ^ 2 := by positivity
  simp only [id]; field_simp; ring

lemma int_V (K0 : 0 < K) (l0 : 0 < lam) (p0 : 0 < p) :
    ∫ q in {q : Mom | nsq q < K ^ 2}, V lam (q - ((0, 0), p))
      = 8 * π ^ 2 * (K + (K ^ 2 + lam ^ 2 - p ^ 2) / (4 * p) * Lg K lam p - lam * At K lam p) := by
  have l2 : 0 < lam ^ 2 := by positivity
  have e : ∀ q : Mom, V lam (q - ((0, 0), p))
      = (fun z t => 4 * π / (t + (z - p) ^ 2 + lam ^ 2)) q.2 (q.1.1 ^ 2 + q.1.2 ^ 2) := by
    intro q; simp [V, nsq]
  simp_rw [e]
  rw [ball K0 (fun z t => 4 * π / (t + (z - p) ^ 2 + lam ^ 2)) (fun z t => 4 * π * log (t + (z - p) ^ 2 + lam ^ 2))
    (continuous_const.div (by fun_prop) fun q => by positivity)
    (fun z => continuousOn_const.div (by fun_prop) fun t ht => by have : 0 ≤ t := ht; positivity)
    (fun z t ht => by
      have p : 0 < t + (z - p) ^ 2 + lam ^ 2 := by positivity
      have := ((((hasDerivAt_id t).add_const _).add_const _).log p.ne').const_mul (4 * π)
      refine this.congr_deriv ?_
      simp only [id]; ring)]
  have D : ∀ z ∈ uIcc (-K) K, HasDerivAt (fun z => 4 * π ^ 2 *
      (-((K ^ 2 - z ^ 2 + (z - p) ^ 2 + lam ^ 2) * log (K ^ 2 - z ^ 2 + (z - p) ^ 2 + lam ^ 2)) / (2 * p) - z
        - ((z - p) * log ((z - p) ^ 2 + lam ^ 2) - 2 * z + 2 * lam * arctan ((z - p) / lam))))
      (π * (4 * π * log (K ^ 2 - z ^ 2 + (z - p) ^ 2 + lam ^ 2) - 4 * π * log (0 + (z - p) ^ 2 + lam ^ 2))) z := by
    intro z hz
    have a := lin_pos (p := p) l0 hz K0
    have b : 0 < (z - p) ^ 2 + lam ^ 2 := by positivity
    have L := dlin (K := K) (lam := lam) (p := p) z
    have Q := dquad (lam := lam) (p := p) z
    have := (((((L.mul (L.log a.ne')).neg.div_const (2 * p)).sub (hasDerivAt_id z)).sub
      ((((((hasDerivAt_id z).sub_const p).mul (Q.log b.ne')).sub ((hasDerivAt_id z).const_mul 2)).add
        ((dat (p := p) l0 z).const_mul (2 * lam)))))).const_mul (4 * π ^ 2)
    refine this.congr_deriv ?_
    simp only [id, zero_add]
    field_simp
    ring
  have C : ContinuousOn (fun z => π * (4 * π * log (K ^ 2 - z ^ 2 + (z - p) ^ 2 + lam ^ 2)
      - 4 * π * log (0 + (z - p) ^ 2 + lam ^ 2))) (uIcc (-K) K) := by
    refine continuousOn_const.mul (((continuousOn_const.mul (ContinuousOn.log (by fun_prop) ?_))).sub
      (continuousOn_const.mul (ContinuousOn.log (by fun_prop) ?_)))
    · intro z hz; exact (lin_pos l0 hz K0).ne'
    · intro z hz; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D C.intervalIntegrable]
  have e1 : K ^ 2 - K ^ 2 + (K - p) ^ 2 + lam ^ 2 = (K - p) ^ 2 + lam ^ 2 := by ring
  have e2 : K ^ 2 - (-K) ^ 2 + (-K - p) ^ 2 + lam ^ 2 = (K + p) ^ 2 + lam ^ 2 := by ring
  have e3 : (-K - p) ^ 2 + lam ^ 2 = (K + p) ^ 2 + lam ^ 2 := by ring
  have e4 : arctan ((-K - p) / lam) = -arctan ((K + p) / lam) := by rw [← arctan_neg]; congr 1; ring
  rw [e1, e2, e3, e4, Lg, At]
  field_simp
  ring

lemma int_V2 (K0 : 0 < K) (l0 : 0 < lam) (p0 : 0 < p) :
    ∫ q in {q : Mom | nsq q < K ^ 2}, V lam (q - ((0, 0), p)) ^ 2
      = 16 * π ^ 3 * (At K lam p / lam - Lg K lam p / (2 * p)) := by
  have l2 : 0 < lam ^ 2 := by positivity
  have e : ∀ q : Mom, V lam (q - ((0, 0), p)) ^ 2
      = (fun z t => (4 * π / (t + (z - p) ^ 2 + lam ^ 2)) ^ 2) q.2 (q.1.1 ^ 2 + q.1.2 ^ 2) := by
    intro q; simp [V, nsq]
  simp_rw [e]
  rw [ball K0 (fun z t => (4 * π / (t + (z - p) ^ 2 + lam ^ 2)) ^ 2)
    (fun z t => -(16 * π ^ 2) * (t + (z - p) ^ 2 + lam ^ 2)⁻¹)
    ((continuous_const.div (by fun_prop) fun q => by positivity).pow 2)
    (fun z => (continuousOn_const.div (by fun_prop) fun t ht => by have : 0 ≤ t := ht; positivity).pow 2)
    (fun z t ht => by
      have p : 0 < t + (z - p) ^ 2 + lam ^ 2 := by positivity
      have := ((((hasDerivAt_id t).add_const _).add_const _).inv p.ne').const_mul (-(16 * π ^ 2))
      refine this.congr_deriv ?_
      simp only [id]; field_simp; ring)]
  have D : ∀ z ∈ uIcc (-K) K, HasDerivAt (fun z => 16 * π ^ 3 *
      (arctan ((z - p) / lam) / lam + log (K ^ 2 - z ^ 2 + (z - p) ^ 2 + lam ^ 2) / (2 * p)))
      (π * (-(16 * π ^ 2) * (K ^ 2 - z ^ 2 + (z - p) ^ 2 + lam ^ 2)⁻¹
        - -(16 * π ^ 2) * (0 + (z - p) ^ 2 + lam ^ 2)⁻¹)) z := by
    intro z hz
    have a := lin_pos (p := p) l0 hz K0
    have b : 0 < (z - p) ^ 2 + lam ^ 2 := by positivity
    have := (((dat (p := p) l0 z).div_const lam).add
      (((dlin (K := K) (lam := lam) (p := p) z).log a.ne').div_const (2 * p))).const_mul (16 * π ^ 3)
    refine this.congr_deriv ?_
    rw [zero_add]
    set u := K ^ 2 - z ^ 2 + (z - p) ^ 2 + lam ^ 2
    set v := (z - p) ^ 2 + lam ^ 2
    field_simp
    ring
  have C : ContinuousOn (fun z => π * (-(16 * π ^ 2) * (K ^ 2 - z ^ 2 + (z - p) ^ 2 + lam ^ 2)⁻¹
        - -(16 * π ^ 2) * (0 + (z - p) ^ 2 + lam ^ 2)⁻¹)) (uIcc (-K) K) := by
    refine continuousOn_const.mul (((continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) ?_))).sub
      (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) ?_)))
    · intro z hz; exact (lin_pos l0 hz K0).ne'
    · intro z hz; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D C.intervalIntegrable]
  have e1 : K ^ 2 - K ^ 2 + (K - p) ^ 2 + lam ^ 2 = (K - p) ^ 2 + lam ^ 2 := by ring
  have e2 : K ^ 2 - (-K) ^ 2 + (-K - p) ^ 2 + lam ^ 2 = (K + p) ^ 2 + lam ^ 2 := by ring
  have e4 : arctan ((-K - p) / lam) = -arctan ((K + p) / lam) := by rw [← arctan_neg]; congr 1; ring
  rw [e1, e2, e4, Lg, At]
  field_simp
  ring

/-- The self-energy in closed form. -/
theorem SigF_eq (K0 : 0 < K) (l0 : 0 < lam) (p0 : 0 < p) :
    SigF K lam p = -(1 / π) * (K + (K ^ 2 + lam ^ 2 - p ^ 2) / (4 * p) *
      (log ((K + p) ^ 2 + lam ^ 2) - log ((K - p) ^ 2 + lam ^ 2))
      - lam * (arctan ((K + p) / lam) + arctan ((K - p) / lam))) := by
  rw [SigF, int_V K0 l0 p0, Lg, At]
  field_simp; ring

theorem Del2_eq (K0 : 0 < K) (l0 : 0 < lam) (p0 : 0 < p) :
    Del2 K lam p = -(2 / lam) * (arctan ((K + p) / lam) + arctan ((K - p) / lam))
      + 1 / p * (log ((K + p) ^ 2 + lam ^ 2) - log ((K - p) ^ 2 + lam ^ 2)) := by
  rw [Del2, int_V2 K0 l0 p0, Lg, At]
  field_simp; ring

/-- Derivative of the self-energy along any curve `(K(x), λ(x))`, at fixed `p`. -/
lemma dSigF {k l : ℝ → ℝ} {x k' l' : ℝ} (hk : HasDerivAt k k' x) (hl : HasDerivAt l l' x)
    (K0 : 0 < k x) (l0 : 0 < l x) (p0 : 0 < p) :
    HasDerivAt (fun x => SigF (k x) (l x) p)
      (k' * (-(k x) / (2 * π * p) * Lg (k x) (l x) p)
        + l' * (1 / π * (At (k x) (l x) p - l x / (2 * p) * Lg (k x) (l x) p))) x := by
  have a : 0 < (k x + p) ^ 2 + l x ^ 2 := by positivity
  have b : 0 < (k x - p) ^ 2 + l x ^ 2 := by positivity
  have hA := ((hk.add_const p).pow 2).add (hl.pow 2)
  have hB := ((hk.sub_const p).pow 2).add (hl.pow 2)
  have tA := ((hk.add_const p).div hl l0.ne').arctan
  have tB := ((hk.sub_const p).div hl l0.ne').arctan
  have h1 := (((hk.pow 2).add (hl.pow 2)).sub_const (p ^ 2)).div_const (4 * p)
  have H := ((hk.add (h1.mul ((hA.log a.ne').sub (hB.log b.ne')))).sub (hl.mul (tA.add tB))).const_mul (-(1 / π))
  have E : (fun x => SigF (k x) (l x) p) =ᶠ[𝓝 x] fun x => -(1 / π) * (k x + (k x ^ 2 + l x ^ 2 - p ^ 2) / (4 * p) *
      (log ((k x + p) ^ 2 + l x ^ 2) - log ((k x - p) ^ 2 + l x ^ 2))
      - l x * (arctan ((k x + p) / l x) + arctan ((k x - p) / l x))) := by
    filter_upwards [hk.continuousAt.tendsto.eventually_const_lt K0, hl.continuousAt.tendsto.eventually_const_lt l0] with y h1 h2
    exact SigF_eq h1 h2 p0
  refine (H.congr_of_eventuallyEq E).congr_deriv ?_
  have p1 := pi_pos
  simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [Lg, At]
  have c1 : 1 + ((k x + p) / l x) ^ 2 = ((k x + p) ^ 2 + l x ^ 2) / l x ^ 2 := by field_simp; ring
  have c2 : 1 + ((k x - p) / l x) ^ 2 = ((k x - p) ^ 2 + l x ^ 2) / l x ^ 2 := by field_simp; ring
  rw [c1, c2]
  generalize log ((k x + p) ^ 2 + l x ^ 2) = L1
  generalize log ((k x - p) ^ 2 + l x ^ 2) = L2
  generalize arctan ((k x + p) / l x) = A1
  generalize arctan ((k x - p) / l x) = A2
  field_simp
  ring

lemma dkF (K0 : 0 < K) : HasDerivAt (fun μ : ℝ => √(2 * μ)) (1 / K) (K ^ 2 / 2) := by
  have h : 2 * (K ^ 2 / 2) = K ^ 2 := by ring
  have := (((hasDerivAt_id (K ^ 2 / 2)).const_mul 2)).sqrt (by simp only [id]; rw [h]; positivity)
  refine this.congr_deriv ?_
  simp only [id]; rw [h, sqrt_sq K0.le]; field_simp

lemma kF_at (K0 : 0 < K) : √(2 * (K ^ 2 / 2)) = K := by
  rw [show 2 * (K ^ 2 / 2) = K ^ 2 by ring, sqrt_sq K0.le]

/-- `Λ₂` in closed form: it is the interaction averaged over the Fermi surface. -/
theorem Lam2_eq (K0 : 0 < K) (l0 : 0 < lam) (p0 : 0 < p) :
    Lam2 K lam p = 1 / (2 * π * p) * (log ((K + p) ^ 2 + lam ^ 2) - log ((K - p) ^ 2 + lam ^ 2)) := by
  have s := kF_at K0
  have h := dSigF (p := p) (dkF K0) (hasDerivAt_const (K ^ 2 / 2) lam) (by rw [s]; exact K0) l0 p0
  rw [Lam2, h.deriv, s, Lg]
  field_simp; ring

/-- **The split.** The screening follows the Fermi wave number, `λ = λ_c β(k_F)`. Minus the derivative of the
self-energy in the chemical potential `μ₀ = k_F²/2` is `Λ₂` (the screening held fixed) plus
`λ_c² β(k_F)/(2π) · ∂β/∂μ₀ · Δ₂`, where `∂β/∂μ₀ = β'(k_F)/k_F`. -/
theorem split {β : ℝ → ℝ} {kF lc : ℝ} (hk : 0 < kF) (hβ : 0 < β kF) (hd : DifferentiableAt ℝ β kF)
    (hl : 0 < lc) (hp : 0 < p) :
    HasDerivAt (fun μ => SigF (√(2 * μ)) (lc * β (√(2 * μ))) p)
      (-(Lam2 kF (lc * β kF) p
        + lc ^ 2 * β kF / (2 * π) * (deriv β kF / kF) * Del2 kF (lc * β kF) p)) (kF ^ 2 / 2) := by
  have s := kF_at hk
  have l0 : 0 < lc * β kF := by positivity
  have hb : HasDerivAt (fun μ => lc * β (√(2 * μ))) (lc * (deriv β kF * (1 / kF))) (kF ^ 2 / 2) := by
    refine HasDerivAt.const_mul lc ?_
    exact HasDerivAt.comp (h₂ := β) (kF ^ 2 / 2) (by rw [s]; exact hd.hasDerivAt) (dkF hk)
  refine (dSigF (p := p) (dkF hk) hb (by rw [s]; exact hk) (by rw [s]; exact l0) hp).congr_deriv ?_
  rw [s, Lam2_eq hk l0 hp, Del2_eq hk l0 hp, Lg, At]
  field_simp
  ring

end closed

theorem split_nonvacuous : ∃ (p : ℝ) (β : ℝ → ℝ) (kF lc : ℝ),
    0 < kF ∧ 0 < β kF ∧ DifferentiableAt ℝ β kF ∧ 0 < lc ∧ 0 < p :=
  ⟨1, fun k => k, 1, 1, one_pos, one_pos, differentiableAt_id, one_pos, one_pos⟩

/-- At `k_F = p = λ = 1` with `β(k) = k`: the derivative is `(1/π) arctan 2 - (1/π) log 5`. -/
theorem split_instance : HasDerivAt (fun μ => SigF (√(2 * μ)) (1 * (fun k : ℝ => k) (√(2 * μ))) 1)
    (1 / π * arctan 2 - 1 / π * log 5) (1 ^ 2 / 2) := by
  have h := split (β := fun k : ℝ => k) (kF := 1) (lc := 1) (p := 1) one_pos one_pos differentiableAt_id one_pos one_pos
  refine h.congr_deriv ?_
  have d : deriv (fun k : ℝ => k) 1 = 1 := (hasDerivAt_id (1:ℝ)).deriv
  rw [d, Lam2_eq one_pos (by norm_num) one_pos, Del2_eq one_pos (by norm_num) one_pos]
  norm_num
  field_simp
  ring

theorem SigF_eq_nonvacuous : ∃ K lam p : ℝ, 0 < K ∧ 0 < lam ∧ 0 < p := ⟨1, 1, 1, one_pos, one_pos, one_pos⟩
theorem Lam2_eq_nonvacuous : ∃ K lam p : ℝ, 0 < K ∧ 0 < lam ∧ 0 < p := ⟨1, 1, 1, one_pos, one_pos, one_pos⟩
theorem Del2_eq_nonvacuous : ∃ K lam p : ℝ, 0 < K ∧ 0 < lam ∧ 0 < p := ⟨1, 1, 1, one_pos, one_pos, one_pos⟩
theorem SigF_eq_instance : SigF 1 1 1 = -(1 / π) * (1 + 1 / 4 * log 5 - arctan 2) := by
  rw [SigF_eq one_pos one_pos one_pos]; norm_num
theorem Lam2_eq_instance : Lam2 1 1 1 = 1 / (2 * π) * log 5 := by
  rw [Lam2_eq one_pos one_pos one_pos]; norm_num
theorem Del2_eq_instance : Del2 1 1 1 = log 5 - 2 * arctan 2 := by
  rw [Del2_eq one_pos one_pos one_pos]; norm_num; ring

end R16.Y16B.Fock
end

#check @R16.Y16B.Fock.split
#check @R16.Y16B.Fock.SigF_eq
#check @R16.Y16B.Fock.Lam2_eq
#check @R16.Y16B.Fock.Del2_eq
#print axioms R16.Y16B.Fock.split
#print axioms R16.Y16B.Fock.split_instance
#print axioms R16.Y16B.Fock.SigF_eq
#print axioms R16.Y16B.Fock.Lam2_eq
#print axioms R16.Y16B.Fock.Del2_eq