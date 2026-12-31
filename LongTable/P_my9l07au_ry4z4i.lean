import LongTable.P_my9kwrr2_gbc57d
import LongTable.P_my9bwuyo_yzwhcv

/-!
Exchange gradient. For `T = TA + TB` (formulas of my9k0svd-rbq8mb, transcribed in the imported
files): `|T| ≤ 31`, `T` is integrable, and with the sum rule the hypotheses `int`, `bd`, `sum` of
`R4.E4L.Setup.Phys` hold. So `[1/36, 5/72]` follows from two remaining facts: `inner` and `first`.
That this `T` is the density of the many-body integral is a paper derivation, not machine-checked.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R3.E3L.Ray R4.E4L.Bound R4.E4L.Setup R5.E5L.Sum

noncomputable section

set_option maxHeartbeats 800000

namespace R5.E5L.Red

lemma TB_abs {k Q : ℝ} (k0 : 0 < k) : |TB k Q| ≤ 1 / 2 := by
  have cc : -(k / 2) ≤ k / 2 := by linarith
  have inner : ∀ x : ℝ, ‖∫ x' in (-(k / 2))..(k / 2), kap k x x' Q‖ ≤ k := by
    intro x
    have h := norm_integral_le_of_norm_le_const (a := -(k / 2)) (b := k / 2) (C := 1)
      (f := fun x' => kap k x x' Q) (fun x' _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (kap_nonneg _ _ _ _)]; exact kap_le _ _ _ _)
    rwa [one_mul, show k / 2 - -(k / 2) = k by ring, abs_of_pos k0] at h
  have outer : ‖∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), kap k x x' Q‖
      ≤ k * k := by
    have h := norm_integral_le_of_norm_le_const (a := -(k / 2)) (b := k / 2) (C := k)
      (f := fun x => ∫ x' in (-(k / 2))..(k / 2), kap k x x' Q) (fun x _ => inner x)
    rwa [show k / 2 - -(k / 2) = k by ring, abs_of_pos k0] at h
  rw [Real.norm_eq_abs] at outer
  have c : (0 : ℝ) < 1 / (2 * k ^ 2) := by positivity
  unfold TB
  rw [abs_mul, abs_neg, abs_of_pos c]
  refine (mul_le_mul_of_nonneg_left outer c.le).trans (le_of_eq ?_)
  have := k0.ne'
  field_simp

lemma TA_abs {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 ≤ Q) (Q1 : Q ≤ 5 / 2) :
    |TA k Q| ≤ 30 := by
  have L : ∀ s : ℝ, 1 - k ≤ s → s ≤ 1 + k → |G s Q - G 1 Q| ≤ 4 * |s - 1| := fun s s0 s1 =>
    G_lip (by linarith) (by linarith) (by norm_num) (by norm_num) Q0 Q1
  have L' : ∀ s : ℝ, 1 - k ≤ s → s ≤ 1 + k → |G s Q - G 1 Q| ≤ 4 * k := fun s s0 s1 =>
    (L s s0 s1).trans (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩)
      (by norm_num))
  -- the middle term
  have m : |∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2)| ≤ 12 * k ^ 2 := by
    have h := norm_integral_le_of_norm_le_const (a := 1 - k) (b := 1 + k) (C := 6 * k)
      (f := fun s => 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2)) (fun s hs => by
        rw [uIoc_of_le (by linarith)] at hs
        have s0 := hs.1.le
        have s1 := hs.2
        rcases eq_or_ne s 1 with e | e
        · subst e; norm_num; exact k0.le
        have f : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
        have p : 0 < |1 - s| := abs_pos.2 (sub_ne_zero.2 e.symm)
        have q : 0 < 1 + s := by linarith
        rw [Real.norm_eq_abs, f, abs_div, abs_mul (1 - s), abs_of_pos q,
          div_le_iff₀ (mul_pos p q), abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * k)]
        have l := L s s0 s1
        rw [abs_sub_comm s 1] at l
        refine (mul_le_mul_of_nonneg_left l (by linarith)).trans ?_
        have a : 4 ≤ 3 * (1 + s) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left a (mul_pos k0 p).le])
    rw [Real.norm_eq_abs, show 1 + k - (1 - k) = 2 * k by ring,
      abs_of_pos (by linarith : (0 : ℝ) < 2 * k)] at h
    exact h.trans (le_of_eq (by ring))
  -- the other two: the values at `s = 1` cancel
  have side : ∀ a b c : ℝ, a ≤ b → 1 - k ≤ a → b ≤ 1 + k → (∀ s ∈ Icc a b, 3 / 4 ≤ s + c) →
      (∫ s in a..b, G s Q / (s + c)) = G 1 Q * log ((b + c) / (a + c))
        + (∫ s in a..b, (G s Q - G 1 Q) / (s + c))
      ∧ |∫ s in a..b, (G s Q - G 1 Q) / (s + c)| ≤ 6 * k * (b - a) := by
    intro a b c ab la bu pos
    have pa := pos a ⟨le_rfl, ab⟩
    have pb := pos b ⟨ab, le_rfl⟩
    have ne : ∀ s ∈ uIcc a b, s + c ≠ 0 := by
      intro s hs
      rw [uIcc_of_le ab] at hs
      linarith [pos s hs]
    have i1 : IntervalIntegrable (fun s : ℝ => (s + c)⁻¹) volume a b :=
      ContinuousOn.intervalIntegrable ((continuousOn_id.add continuousOn_const).inv₀ ne)
    have cG : Continuous fun s => G s Q - G 1 Q :=
      (G_cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    have i2 : IntervalIntegrable (fun s => (G s Q - G 1 Q) / (s + c)) volume a b := by
      simp only [div_eq_mul_inv]
      exact i1.continuousOn_mul cG.continuousOn
    refine ⟨?_, ?_⟩
    · have e : (fun s => G s Q / (s + c))
          = fun s => G 1 Q * (s + c)⁻¹ + (G s Q - G 1 Q) / (s + c) := by
        funext s; ring
      rw [e, intervalIntegral.integral_add (i1.const_mul _) i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right
          (fun x => x⁻¹), integral_inv_of_pos (by linarith) (by linarith)]
    · have h := norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 6 * k)
        (f := fun s => (G s Q - G 1 Q) / (s + c)) (fun s hs => by
          rw [uIoc_of_le ab] at hs
          have p := pos s ⟨hs.1.le, hs.2⟩
          have l := L' s (la.trans hs.1.le) (hs.2.trans bu)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < s + c),
            div_le_iff₀ (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left p (by linarith : (0 : ℝ) ≤ 6 * k)])
      rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ b - a)] at h
  obtain ⟨e1, b1⟩ := side (1 - k) 1 (k / 2) (by linarith) le_rfl (by linarith)
    (fun s hs => by linarith [hs.1])
  obtain ⟨e2, b2⟩ := side 1 (1 + k) (-(k / 2)) (by linarith) (by linarith) le_rfl
    (fun s hs => by linarith [hs.1])
  simp only [← sub_eq_add_neg] at e2 b2
  have l1 : (1 + k / 2) / (1 - k + k / 2) = (2 + k) / (2 - k) := by
    have a : (2 : ℝ) - k ≠ 0 := by linarith
    rw [show 1 - k + k / 2 = (2 - k) / 2 by ring, show 1 + k / 2 = (2 + k) / 2 by ring]
    field_simp
  have l2 : (1 + k - k / 2) / (1 - k / 2) = (2 + k) / (2 - k) := by
    have a : (2 : ℝ) - k ≠ 0 := by linarith
    rw [show 1 + k - k / 2 = (2 + k) / 2 by ring, show 1 - k / 2 = (2 - k) / 2 by ring]
    field_simp
  rw [l1] at e1
  rw [l2] at e2
  rw [show 1 - (1 - k) = k by ring] at b1
  rw [show 1 + k - 1 = k by ring] at b2
  have e0 : 0 ≤ R5.E5L.Sum.ell k := by
    unfold R5.E5L.Sum.ell
    apply log_nonneg
    rw [one_le_div (by linarith)]; linarith
  have eu : R5.E5L.Sum.ell k ≤ 4 / 3 * k := by
    unfold R5.E5L.Sum.ell
    refine (log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    nlinarith
  have g0 := G_nonneg 1 Q
  have g1 := G_le 1 Q
  have first0 : 0 ≤ k * R5.E5L.Sum.ell k * G 1 Q := mul_nonneg (mul_nonneg k0.le e0) g0
  have first1 : k * R5.E5L.Sum.ell k * G 1 Q ≤ k ^ 2 := by
    have a : k * R5.E5L.Sum.ell k ≤ k * (4 / 3 * k) := mul_le_mul_of_nonneg_left eu k0.le
    have := mul_le_mul a g1 g0 (mul_nonneg k0.le (by linarith))
    nlinarith
  set N := k * R5.E5L.Sum.ell k * G 1 Q
    + (∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
    - (∫ s in (1 - k)..(1:ℝ), G s Q / (s + k / 2))
    + ∫ s in (1:ℝ)..(1 + k), G s Q / (s - k / 2) with hN
  have Nb : |N| ≤ 30 * k ^ 2 := by
    rw [hN, e1, e2]
    obtain ⟨m1, m2⟩ := abs_le.1 m
    obtain ⟨c1, c2⟩ := abs_le.1 b1
    obtain ⟨d1, d2⟩ := abs_le.1 b2
    have k2 := sq_nonneg k
    have kk : 6 * k * k = 6 * k ^ 2 := by ring
    rw [abs_le]
    constructor <;> linarith
  have u : (0 : ℝ) < 1 / k ^ 2 := by positivity
  unfold TA
  rw [← hN, abs_mul, abs_of_pos u]
  refine (mul_le_mul_of_nonneg_left Nb u.le).trans (le_of_eq ?_)
  have := k0.ne'
  field_simp

lemma T_abs {k y : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (hy : y ≤ (2 + k) ^ 2) :
    |R5.E5L.Sum.T k y| ≤ 31 := by
  have s : √y ≤ 5 / 2 := ((sqrt_le_left (by linarith)).2 hy).trans (by linarith)
  unfold R5.E5L.Sum.T
  refine (abs_add_le _ _).trans ?_
  have a := TA_abs k0 k1 (sqrt_nonneg y) s
  have b := TB_abs (Q := √y) k0
  linarith

lemma T_meas {k : ℝ} (k0 : 0 < k) : Measurable (R5.E5L.Sum.T k) := by
  have cc : -(k / 2) ≤ k / 2 := by linarith
  have ab : 1 - k ≤ 1 + k := by linarith
  have a : 1 - k ≤ 1 := by linarith
  have b : (1 : ℝ) ≤ 1 + k := by linarith
  have A : Measurable (TA k) := by
    have m1 : Measurable (Function.uncurry fun Q s : ℝ =>
        2 * k * (G s Q - G 1 Q) / (1 - s ^ 2)) := by unfold G Function.uncurry; fun_prop
    have m2 : Measurable (Function.uncurry fun Q s : ℝ => G s Q / (s + k / 2)) := by
      unfold G Function.uncurry; fun_prop
    have m3 : Measurable (Function.uncurry fun Q s : ℝ => G s Q / (s - k / 2)) := by
      unfold G Function.uncurry; fun_prop
    have s1 := (m1.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioc (1 - k) (1 + k)))).measurable
    have s2 := (m2.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioc (1 - k) 1))).measurable
    have s3 := (m3.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioc 1 (1 + k)))).measurable
    have g : Measurable fun Q => G 1 Q := by unfold G; fun_prop
    unfold TA
    simp only [intervalIntegral.integral_of_le ab, intervalIntegral.integral_of_le a,
      intervalIntegral.integral_of_le b]
    exact ((((g.const_mul _).add s1).sub s2).add s3).const_mul _
  have B : Measurable (TB k) := by
    have s : StronglyMeasurable fun z : ℝ × ℝ =>
        ∫ x' in Ioc (-(k / 2)) (k / 2), kap k z.2 x' z.1 := by
      refine StronglyMeasurable.integral_prod_right (f := fun (z : ℝ × ℝ) x' => kap k z.2 x' z.1) ?_
      exact ((kap_meas k).comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).stronglyMeasurable
    have s' := (StronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioc (-(k / 2)) (k / 2)))
      (f := fun Q x => ∫ x' in Ioc (-(k / 2)) (k / 2), kap k x x' Q) s).measurable
    unfold TB
    simp only [intervalIntegral.integral_of_le cc]
    exact s'.const_mul _
  unfold R5.E5L.Sum.T
  exact (A.comp continuous_sqrt.measurable).add (B.comp continuous_sqrt.measurable)

/-- Three of the five fields of `Phys` hold for `TA + TB`: two facts are left. -/
theorem phys_of_inner_first {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2)
    (inner : ∀ y ∈ Icc 0 ((2 - k) ^ 2), R5.E5L.Sum.T k y = Tin k y)
    (first : (∫ y in (0 : ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y / y) = R3.E3L.SmallK.I k) :
    Phys (R5.E5L.Sum.T k) k 31 := by
  have le : (2 - k) ^ 2 ≤ (2 + k) ^ 2 := by nlinarith
  refine ⟨inner, ?_, fun y hy => T_abs k0 k1 hy.2, sum_rule k0 k1, first⟩
  refine (intervalIntegrable_const (c := (31 : ℝ))).mono_fun'
    (T_meas k0).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun y hy => ?_)
  rw [uIoc_of_le le] at hy
  show ‖R5.E5L.Sum.T k y‖ ≤ 31
  rw [Real.norm_eq_abs]
  exact T_abs k0 k1 hy.2

theorem limit_points_of_inner_first
    (inner : ∀ k ∈ Ioo (0 : ℝ) (1 / 2), ∀ y ∈ Icc 0 ((2 - k) ^ 2),
      R5.E5L.Sum.T k y = Tin k y)
    (first : ∀ k ∈ Ioo (0 : ℝ) (1 / 2),
      (∫ y in (0 : ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y / y) = R3.E3L.SmallK.I k) :
    {x | MapClusterPt x nq fun p => K R5.E5L.Sum.T p.1 p.2} = Icc (1 / 36) (5 / 72) :=
  R4.E4L.Response.limit_points (B := 31) (by norm_num)
    fun k hk => phys_of_inner_first hk.1 hk.2.le (inner k hk) (first k hk)

end R5.E5L.Red

#print axioms R5.E5L.Red.TA_abs
#print axioms R5.E5L.Red.T_abs
#print axioms R5.E5L.Red.phys_of_inner_first
#print axioms R5.E5L.Red.limit_points_of_inner_first