import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exchange gradient, general interaction, file 1 of 4 (supporting): a finite signed measure on `[0,∞)` is
fixed by its integrals against `y/(y+t)`, `t > 0` (the Yukawa interactions). The result is in file 4. -/

open MeasureTheory Set Filter Topology

noncomputable section
namespace R15.X15E.Uniq

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {Y H : X → ℝ}

lemma bdd (Hi : Integrable H μ) {c : X → ℝ} (cm : Measurable c) {B : ℝ} (cB : ∀ x, |c x| ≤ B) :
    Integrable (fun x => H x * c x) μ :=
  Hi.mul_bdd (c := B) cm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact cB x)

/-- The integral of `H` is `0`. -/
lemma total (Ym : Measurable Y) (Y0 : ∀ x, 0 ≤ Y x) (Hi : Integrable H μ) (H0 : ∀ x, Y x = 0 → H x = 0)
    (h : ∀ t > (0 : ℝ), ∫ x, H x * (Y x / (Y x + t)) ∂μ = 0) : ∫ x, H x ∂μ = 0 := by
  have l : Tendsto (fun t : ℝ => ∫ x, H x * (Y x / (Y x + t)) ∂μ) (𝓝[>] 0) (𝓝 (∫ x, H x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖H x‖)
      (Eventually.of_forall fun t => ?_) ?_ Hi.norm (ae_of_all _ fun x => ?_)
    · exact Hi.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      refine ae_of_all _ fun x => ?_
      have := Y0 x
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
    · by_cases z : Y x = 0
      · simp [H0 x z]
      · have a : Tendsto (fun t : ℝ => H x * (Y x / (Y x + t))) (𝓝 0) (𝓝 (H x * (Y x / (Y x + 0)))) :=
          (tendsto_const_nhds.div (tendsto_id.const_add _) (by simpa using z)).const_mul _
        rw [add_zero, div_self z, mul_one] at a
        exact a.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique l (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h t ht).symm

omit [MeasurableSpace X] in
lemma inv_b (Y0 : ∀ x, 0 ≤ Y x) {t : ℝ} (t0 : 0 < t) (x : X) :
    0 ≤ 1 / (Y x + t) ∧ 1 / (Y x + t) ≤ 1 / t :=
  ⟨by have := Y0 x; positivity, one_div_le_one_div_of_le t0 (by linarith [Y0 x])⟩

/-- All products of a resolvent with a power of a resolvent integrate to `0`. -/
lemma step (Ym : Measurable Y) (Y0 : ∀ x, 0 ≤ Y x) (Hi : Integrable H μ) (H0 : ∀ x, Y x = 0 → H x = 0)
    (h : ∀ t > (0 : ℝ), ∫ x, H x * (Y x / (Y x + t)) ∂μ = 0) (n : ℕ) :
    ∀ s > (0 : ℝ), ∀ t > (0 : ℝ),
      ∫ x, H x * (1 / (Y x + s) * (1 / (Y x + t)) ^ n) ∂μ = 0 := by
  have int : ∀ n : ℕ, ∀ s > (0 : ℝ), ∀ t > (0 : ℝ),
      Integrable (fun x => H x * (1 / (Y x + s) * (1 / (Y x + t)) ^ n)) μ := by
    intro n s s0 t t0
    refine bdd Hi (B := 1 / s * (1 / t) ^ n) (by fun_prop) fun x => ?_
    have a := inv_b Y0 s0 x
    have b := inv_b Y0 t0 x
    rw [abs_of_nonneg (mul_nonneg a.1 (pow_nonneg b.1 _))]
    exact mul_le_mul a.2 (pow_le_pow_left₀ b.1 b.2 _) (pow_nonneg b.1 _) (by positivity)
  induction n with
  | zero =>
    intro s s0 t t0
    have e : ∀ x, H x * (1 / (Y x + s) * (1 / (Y x + t)) ^ 0)
        = 1 / s * (H x - H x * (Y x / (Y x + s))) := by
      intro x
      have : Y x + s ≠ 0 := by have := Y0 x; positivity
      field_simp; ring
    simp_rw [e]
    rw [integral_const_mul, integral_sub Hi, total Ym Y0 Hi H0 h, h s s0]
    · simp
    · refine bdd Hi (B := 1) (by fun_prop) fun x => ?_
      have := Y0 x
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
  | succ n ih =>
    have ne : ∀ s > (0 : ℝ), ∀ t > (0 : ℝ), s ≠ t →
        ∫ x, H x * (1 / (Y x + s) * (1 / (Y x + t)) ^ (n + 1)) ∂μ = 0 := by
      intro s s0 t t0 st
      have d : t - s ≠ 0 := sub_ne_zero.2 st.symm
      have e : ∀ x, H x * (1 / (Y x + s) * (1 / (Y x + t)) ^ (n + 1))
          = 1 / (t - s) * (H x * (1 / (Y x + s) * (1 / (Y x + t)) ^ n)
            - H x * (1 / (Y x + t) * (1 / (Y x + t)) ^ n)) := by
        intro x
        have a : Y x + s ≠ 0 := by have := Y0 x; positivity
        have b : Y x + t ≠ 0 := by have := Y0 x; positivity
        rw [pow_succ]
        generalize (1 / (Y x + t)) ^ n = q
        field_simp; ring
      simp_rw [e]
      rw [integral_const_mul, integral_sub (int n s s0 t t0) (int n t t0 t t0), ih s s0 t t0,
        ih t t0 t t0]
      simp
    intro s s0 t t0
    by_cases st : s = t
    · subst st
      have l : Tendsto (fun r : ℝ => ∫ x, H x * (1 / (Y x + r) * (1 / (Y x + s)) ^ (n + 1)) ∂μ)
          (𝓝[>] s) (𝓝 (∫ x, H x * (1 / (Y x + s) * (1 / (Y x + s)) ^ (n + 1)) ∂μ)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x => ‖H x‖ * (1 / s * (1 / s) ^ (n + 1))) ?_ ?_ (Hi.norm.mul_const _)
          (ae_of_all _ fun x => ?_)
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact (int _ r (s0.trans hr) s s0).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with r hr
          have hr : s < r := hr
          refine ae_of_all _ fun x => ?_
          have a := inv_b Y0 (s0.trans hr) x
          have b := inv_b Y0 s0 x
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg a.1 (pow_nonneg b.1 _))]
          exact mul_le_mul (a.2.trans (one_div_le_one_div_of_le s0 hr.le))
            (pow_le_pow_left₀ b.1 b.2 _) (pow_nonneg b.1 _) (by positivity)
        · have : Y x + s ≠ 0 := by have := Y0 x; positivity
          have c : ContinuousAt (fun r : ℝ => H x * (1 / (Y x + r) * (1 / (Y x + s)) ^ (n + 1))) s := by
            fun_prop (disch := assumption)
          exact c.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique l (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (ne r (s0.trans hr) s s0 (ne_of_gt hr)).symm
    · exact ne s s0 t t0 st

/-- **Uniqueness.** An integrable `H` that vanishes where `Y` (`Y ≥ 0`) vanishes and is orthogonal to `Y/(Y+t)`
for every `t > 0` is orthogonal to every bounded measurable function of `Y`. -/
theorem uniq (Ym : Measurable Y) (Y0 : ∀ x, 0 ≤ Y x) (Hi : Integrable H μ)
    (H0 : ∀ x, Y x = 0 → H x = 0) (h : ∀ t > (0 : ℝ), ∫ x, H x * (Y x / (Y x + t)) ∂μ = 0)
    {c : ℝ → ℝ} (cm : Measurable c) : ∫ x, H x * c (Y x) ∂μ = 0 := by
  set r : X → ℝ := fun x => 1 / (Y x + 1) with hr
  have rm : Measurable r := by fun_prop
  have r01 : ∀ x, r x ∈ Icc (0 : ℝ) 1 := fun x => by
    have := inv_b Y0 one_pos x; rw [div_one] at this; exact this
  have pw : ∀ n : ℕ, ∫ x, H x * r x ^ n ∂μ = 0 := by
    intro n
    cases n with
    | zero => simpa using total Ym Y0 Hi H0 h
    | succ n =>
      have := step Ym Y0 Hi H0 h n 1 one_pos 1 one_pos
      simp_rw [← pow_succ'] at this
      exact this
  have pint : ∀ p : Polynomial ℝ, Integrable (fun x => H x * p.eval (r x)) μ := by
    intro p
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      p.continuous.continuousOn
    exact bdd Hi (p.continuous.measurable.comp rm) fun x => hC _ (r01 x)
  have pol : ∀ p : Polynomial ℝ, ∫ x, H x * p.eval (r x) ∂μ = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add, mul_add]
      rw [integral_add (pint p) (pint q), hp, hq, add_zero]
    | monomial n a =>
      simp_rw [Polynomial.eval_monomial]
      have : ∀ x, H x * (a * r x ^ n) = a * (H x * r x ^ n) := fun x => by ring
      simp_rw [this]
      rw [integral_const_mul, pw, mul_zero]
  have con : ∀ φ : BoundedContinuousFunction ℝ ℝ, ∫ x, H x * φ (r x) ∂μ = 0 := by
    intro φ
    have fi : Integrable (fun x => H x * φ (r x)) μ :=
      bdd Hi (φ.continuous.measurable.comp rm) fun x => φ.norm_coe_le_norm _
    by_contra hne
    have p0 : 0 < |∫ x, H x * φ (r x) ∂μ| := abs_pos.2 hne
    set A := ∫ x, ‖H x‖ ∂μ
    have A0 : 0 ≤ A := integral_nonneg fun x => norm_nonneg _
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ φ.continuous.continuousOn
      (|∫ x, H x * φ (r x) ∂μ| / (A + 1)) (by positivity)
    have b : |∫ x, H x * φ (r x) ∂μ| ≤ A * (|∫ x, H x * φ (r x) ∂μ| / (A + 1)) := by
      calc _ = ‖∫ x, (H x * p.eval (r x) - H x * φ (r x)) ∂μ‖ := by
            rw [integral_sub (pint p) fi, pol, zero_sub, norm_neg, Real.norm_eq_abs]
        _ ≤ ∫ x, ‖H x‖ * (|∫ x, H x * φ (r x) ∂μ| / (A + 1)) ∂μ := by
            refine norm_integral_le_of_norm_le (Hi.norm.mul_const _) (ae_of_all _ fun x => ?_)
            rw [← mul_sub, norm_mul]
            exact mul_le_mul_of_nonneg_left (hp _ (r01 x)).le (norm_nonneg _)
        _ = _ := integral_mul_const _ _
    have : A * (|∫ x, H x * φ (r x) ∂μ| / (A + 1)) < |∫ x, H x * φ (r x) ∂μ| := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  -- the two parts of `H`, pushed forward by `r`
  obtain ⟨H', Hm', hH'⟩ := Hi.aestronglyMeasurable
  have Hm : Measurable H' := Hm'.measurable
  have Hi' : Integrable H' μ := Hi.congr hH'
  have key : ∀ G : ℝ → ℝ, Measurable G → ∀ H'' : X → ℝ, Measurable H'' →
      ∫ y, G y ∂(Measure.map r (μ.withDensity fun x => ENNReal.ofReal (H'' x)))
        = ∫ x, max (H'' x) 0 * G (r x) ∂μ := by
    intro G Gm H'' hm
    rw [integral_map rm.aemeasurable Gm.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (ENNReal.ofReal (H'' x)).toReal * _ = _
    rw [ENNReal.toReal_ofReal']
  have fin : ∀ H'' : X → ℝ, Integrable H'' μ →
      IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (H'' x)) := fun H'' i =>
    isFiniteMeasure_withDensity_ofReal i.2
  have := fin _ Hi'
  have := fin _ Hi'.neg
  have eq : Measure.map r (μ.withDensity fun x => ENNReal.ofReal (H' x))
      = Measure.map r (μ.withDensity fun x => ENNReal.ofReal ((-H') x)) := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    rw [key φ φ.continuous.measurable _ Hm, key φ φ.continuous.measurable _ Hm.neg]
    have b : ∀ H'' : X → ℝ, Measurable H'' → Integrable H'' μ →
        Integrable (fun x => max (H'' x) 0 * φ (r x)) μ := fun H'' _ i =>
      bdd i.pos_part (φ.continuous.measurable.comp rm) fun x => φ.norm_coe_le_norm _
    rw [← sub_eq_zero, ← integral_sub (b _ Hm Hi') (b _ Hm.neg Hi'.neg)]
    refine Eq.trans ?_ (con φ)
    refine integral_congr_ae ?_
    filter_upwards [hH'] with x hx
    rw [hx, ← sub_mul, Pi.neg_apply]
    congr 1
    rcases le_total (H' x) 0 with s | s
    · rw [max_eq_right s, max_eq_left (by linarith)]; ring
    · rw [max_eq_left s, max_eq_right (by linarith)]; ring
  have cr : ∀ x, c (Y x) = c (1 / r x - 1) := fun x => by
    simp only [hr, one_div_one_div]; congr 1; ring
  have Gm : Measurable fun y : ℝ => c (1 / y - 1) := cm.comp (by fun_prop)
  by_cases ci : Integrable (fun x => H x * c (Y x)) μ
  · have ci' : Integrable (fun x => H' x * c (Y x)) μ := ci.congr (by
      filter_upwards [hH'] with x hx; rw [hx])
    have p1 : ∀ s : ℝ, |s| = 1 → Integrable (fun x => max (s * H' x) 0 * c (Y x)) μ := by
      intro s hs
      refine ci'.mono ((((Hm.const_mul s).max measurable_const).mul
        (cm.comp Ym)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ((le_abs_self _).trans ?_) (abs_nonneg _)
      rw [abs_mul, hs, one_mul]
    have a := p1 1 (by simp)
    have b := p1 (-1) (by simp)
    have q := congrArg (fun ρ : Measure ℝ => ∫ y, c (1 / y - 1) ∂ρ) eq
    rw [key _ Gm _ Hm, key _ Gm _ Hm.neg] at q
    simp_rw [← cr] at q
    simp only [one_mul] at a
    simp only [neg_one_mul] at b
    simp only [Pi.neg_apply] at q
    rw [← sub_eq_zero, ← integral_sub a b] at q
    rw [← q]
    refine integral_congr_ae ?_
    filter_upwards [hH'] with x hx
    rw [hx, ← sub_mul]
    congr 1
    rcases le_total (H' x) 0 with s | s
    · rw [max_eq_right s, max_eq_left (by linarith)]; ring
    · rw [max_eq_left s, max_eq_right (by linarith)]; ring
  · exact integral_undef ci

/-- The same for two spaces: equal integrals against `y/(y+t)`, `t > 0`, give equal integrals against
every bounded measurable function. -/
theorem uniq₂ {X' : Type*} [MeasurableSpace X'] {ν : Measure X'} {Z S : X' → ℝ}
    (Ym : Measurable Y) (Y0 : ∀ x, 0 ≤ Y x) (Hi : Integrable H μ) (H0 : ∀ x, Y x = 0 → H x = 0)
    (Zm : Measurable Z) (Z0 : ∀ x, 0 ≤ Z x) (Si : Integrable S ν) (S0 : ∀ x, Z x = 0 → S x = 0)
    (h : ∀ t > (0 : ℝ), ∫ x, H x * (Y x / (Y x + t)) ∂μ = ∫ x, S x * (Z x / (Z x + t)) ∂ν)
    {c : ℝ → ℝ} (cm : Measurable c) {B : ℝ} (cB : ∀ y, 0 ≤ y → |c y| ≤ B) :
    ∫ x, H x * c (Y x) ∂μ = ∫ x, S x * c (Z x) ∂ν := by
  have eL : MeasurableEmbedding (Sum.inl : X → X ⊕ X') :=
    ⟨Sum.inl_injective, measurable_inl, fun _ hs => measurableSet_inl_image.2 hs⟩
  have eR : MeasurableEmbedding (Sum.inr : X' → X ⊕ X') :=
    ⟨Sum.inr_injective, measurable_inr, fun _ hs => measurableSet_inr_image.2 hs⟩
  set ρ : Measure (X ⊕ X') := Measure.map Sum.inl μ + Measure.map Sum.inr ν
  have mi : ∀ {f : X ⊕ X' → ℝ}, Integrable (fun x => f (Sum.inl x)) μ →
      Integrable (fun x => f (Sum.inr x)) ν → Integrable f ρ ∧
        ∫ x, f x ∂ρ = ∫ x, f (Sum.inl x) ∂μ + ∫ x, f (Sum.inr x) ∂ν := by
    intro f a b
    have a' := (eL.integrable_map_iff (μ := μ) (g := f)).2 (show Integrable (f ∘ Sum.inl) μ from a)
    have b' := (eR.integrable_map_iff (μ := ν) (g := f)).2 (show Integrable (f ∘ Sum.inr) ν from b)
    refine ⟨a'.add_measure b', ?_⟩
    rw [integral_add_measure a' b', eL.integral_map,
      eR.integral_map]
  have fr : ∀ {y t : ℝ}, 0 ≤ y → 0 < t → |y / (y + t)| ≤ 1 := fun y0 t0 => by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
  have u := uniq (μ := ρ) (Y := Sum.elim Y Z) (H := Sum.elim H fun x => -S x) (Ym.sumElim Zm)
    (by rintro (x | x); exacts [Y0 x, Z0 x]) (mi (f := Sum.elim H fun x => -S x) Hi Si.neg).1
    (by rintro (x | x) hx; exacts [H0 x hx, neg_eq_zero.2 (S0 x hx)]) ?_ cm
  · have m := (mi (f := fun x => Sum.elim H (fun x => -S x) x * c (Sum.elim Y Z x))
      (bdd Hi (cm.comp Ym) fun x => cB _ (Y0 x)) (bdd Si.neg (cm.comp Zm) fun x => cB _ (Z0 x))).2
    rw [u] at m
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, integral_neg] at m
    linarith
  · intro t t0
    have m := (mi (f := fun x => Sum.elim H (fun x => -S x) x
        * (Sum.elim Y Z x / (Sum.elim Y Z x + t)))
      (bdd Hi (by fun_prop) fun x => fr (Y0 x) t0) (bdd Si.neg (by fun_prop) fun x => fr (Z0 x) t0)).2
    rw [m]
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, integral_neg]
    rw [h t t0]; ring

end R15.X15E.Uniq
end
#print axioms R15.X15E.Uniq.uniq₂