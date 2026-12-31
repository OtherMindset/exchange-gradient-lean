import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Exchange-gradient table, item two-limits. The function
`F c = 1/36 + (1/6) ∫₀¹ (1-t)³/(1+c²t²) dt` of post my9829bl-a0nd49 and requests
E3A-0 to E3A-6. Lean certifies the analysis of `F` and of the stated one-variable
expressions. The reduction of the screened many-body integral to them (the density
of post my980c68-cvzcb9) is a paper derivation and is not machine-checked.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real

noncomputable section

namespace R3.E3L.Ray

def F (c : ℝ) : ℝ := 1 / 36 + 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 / (1 + c ^ 2 * t ^ 2)

lemma den (c t : ℝ) : (0 : ℝ) < 1 + c ^ 2 * t ^ 2 := by positivity

lemma cont2 : Continuous (Function.uncurry fun c t : ℝ => (1 - t) ^ 3 / (1 + c ^ 2 * t ^ 2)) := by
  have n : Continuous fun p : ℝ × ℝ => (1 - p.2) ^ 3 := by fun_prop
  have d : Continuous fun p : ℝ × ℝ => 1 + p.1 ^ 2 * p.2 ^ 2 := by fun_prop
  exact n.div d fun p => (den _ _).ne'

lemma ii (c x y : ℝ) :
    IntervalIntegrable (fun t : ℝ => (1 - t) ^ 3 / (1 + c ^ 2 * t ^ 2)) volume x y :=
  (cont2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable x y

theorem F_continuous : Continuous F :=
  continuous_const.add (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      cont2 0 1))

lemma cube : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3) = 1 / 4 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 3), integral_pow]
  norm_num

theorem F_zero : F 0 = 5 / 72 := by
  unfold F
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, div_one]
  rw [cube]; norm_num

/-- The form of request E3A-1. -/
theorem F_alt (c : ℝ) : F c
    = 5 / 72 - 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (c ^ 2 * t ^ 2 / (1 + c ^ 2 * t ^ 2)) := by
  have e : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (c ^ 2 * t ^ 2 / (1 + c ^ 2 * t ^ 2)))
      = (∫ t in (0 : ℝ)..1, (1 - t) ^ 3)
        - ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 / (1 + c ^ 2 * t ^ 2) := by
    have i1 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ 3) volume 0 1 := by
      exact (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ 3).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub i1 (ii c 0 1)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have := (den c t).ne'
    field_simp
    ring
  unfold F
  rw [e, cube]; ring

theorem F_strictAnti : StrictAntiOn F (Ici 0) := by
  intro x hx y _ hxy
  have x0 : (0 : ℝ) ≤ x := hx
  have lt : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 / (1 + y ^ 2 * t ^ 2))
      < ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 / (1 + x ^ 2 * t ^ 2) := by
    have sq : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy x0 two_ne_zero
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos
      (cont2.comp (continuous_const.prodMk continuous_id)).continuousOn
      (cont2.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t ht => ?_) ⟨1 / 2, by norm_num, ?_⟩
    · have : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith [ht.2]) 3
      exact div_le_div_of_nonneg_left this (den _ _)
        (by nlinarith [mul_le_mul_of_nonneg_right sq.le (sq_nonneg t)])
    · exact div_lt_div_of_pos_left (by norm_num) (den _ _) (by nlinarith)
  unfold F
  linarith

theorem F_tendsto_atTop : Tendsto F atTop (𝓝 (1 / 36)) := by
  have h : Tendsto (fun c : ℝ => ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 / (1 + c ^ 2 * t ^ 2))
      atTop (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun c => (ii c 0 1).def'.aestronglyMeasurable)
      (Eventually.of_forall fun c => ae_of_all _ fun t ht => ?_)
      intervalIntegrable_const (ae_of_all _ fun t ht => ?_)
    · rw [uIoc_of_le zero_le_one] at ht
      have h0 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith [ht.2]) 3
      have h1 : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (den _ _).le), div_le_one (den _ _)]
      nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg t)]
    · rw [uIoc_of_le zero_le_one] at ht
      refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ ?_)
      exact (tendsto_pow_atTop two_ne_zero).atTop_mul_const (pow_pos ht.1 2)
  rw [intervalIntegral.integral_zero] at h
  have := (h.const_mul (1 / 6)).const_add (1 / 36)
  rw [mul_zero, add_zero] at this
  exact this

theorem F_bounds {c : ℝ} (hc : 0 ≤ c) : 1 / 36 < F c ∧ F c ≤ 5 / 72 := by
  have h1 : F (c + 1) < F c :=
    F_strictAnti hc (show (0 : ℝ) ≤ c + 1 by linarith) (lt_add_one c)
  have h2 : 1 / 36 ≤ F (c + 1) := by
    have : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 / (1 + (c + 1) ^ 2 * t ^ 2) :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht =>
        div_nonneg (pow_nonneg (by linarith [ht.2]) 3) (den _ _).le
    unfold F; linarith
  refine ⟨h2.trans_lt h1, ?_⟩
  rcases hc.lt_or_eq with h | h
  · exact F_zero ▸ (F_strictAnti self_mem_Ici hc h).le
  · rw [← h, F_zero]

/-- `F` maps `[0,∞)` onto `(1/36, 5/72]`. -/
theorem F_image : F '' Ici 0 = Ioc (1 / 36) (5 / 72) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact F_bounds hc
  · obtain ⟨d, hd, d0⟩ := ((F_tendsto_atTop.eventually_lt_const hy.1).and
      (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨c, hc, e⟩ := intermediate_value_Icc' d0 F_continuous.continuousOn
      ⟨hd.le, F_zero.symm ▸ hy.2⟩
    exact ⟨c, hc.1, e⟩

/-- E3A-2, the closed form. -/
theorem F_closed {c : ℝ} (hc : 0 < c) : F c = 1 / 36 + 1 / 6 *
    ((1 / c - 3 / c ^ 3) * arctan c + (1 / (2 * c ^ 4) - 3 / (2 * c ^ 2)) * log (1 + c ^ 2)
      + 5 / (2 * c ^ 2)) := by
  set H := fun t : ℝ => (1 / c - 3 / c ^ 3) * arctan (c * t)
    + (1 / (2 * c ^ 4) - 3 / (2 * c ^ 2)) * log (1 + c ^ 2 * t ^ 2)
    + (3 / c ^ 2 * t - 1 / (2 * c ^ 2) * t ^ 2) with hH
  have der : ∀ t : ℝ, HasDerivAt H ((1 - t) ^ 3 / (1 + c ^ 2 * t ^ 2)) t := by
    intro t
    have a : HasDerivAt (fun t : ℝ => arctan (c * t)) (1 / (1 + (c * t) ^ 2) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).arctan
    have p : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have l := ((p.const_mul (c ^ 2)).const_add 1).log (den c t).ne'
    have q := ((hasDerivAt_id t).const_mul (3 / c ^ 2)).sub (p.const_mul (1 / (2 * c ^ 2)))
    refine (((a.const_mul _).add (l.const_mul _)).add q).congr_deriv ?_
    have := (den c t).ne'
    have : 1 + (c * t) ^ 2 ≠ 0 := by rw [mul_pow]; exact this
    rw [mul_pow]
    field_simp
    ring
  have v := integral_eq_sub_of_hasDerivAt (fun t _ => der t) (ii c 0 1)
  unfold F
  rw [v, hH]
  simp only [mul_one, mul_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, arctan_zero, log_one, sub_zero]
  field_simp
  ring

/-- E3A-5, the scaling step. At `Q = 0` Lean's `x/0 = 0` changes a null set only. -/
theorem scaling {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    -m ^ 2 * (∫ Q in (0 : ℝ)..k,
        (-(k ^ 2 / 12) * (Q / k) * (1 - Q / k) ^ 3) * (2 * Q) / (Q ^ 2 * (Q ^ 2 + m ^ 2)))
      = k ^ 2 * (F (k / m) - 1 / 36) := by
  have e : (∫ Q in (0 : ℝ)..k,
        (-(k ^ 2 / 12) * (Q / k) * (1 - Q / k) ^ 3) * (2 * Q) / (Q ^ 2 * (Q ^ 2 + m ^ 2)))
      = ∫ Q in (0 : ℝ)..k, -(k / (6 * m ^ 2))
          * ((1 - Q / k) ^ 3 / (1 + (k / m) ^ 2 * (Q / k) ^ 2)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume (0 : ℝ)] with Q hQ _
    have : Q ^ 2 + m ^ 2 ≠ 0 := by positivity
    have : m ^ 2 + Q ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t => (1 - t) ^ 3 / (1 + (k / m) ^ 2 * t ^ 2)) hk.ne',
    zero_div, div_self hk.ne', smul_eq_mul]
  unfold F
  field_simp
  ring

/-! ### E3A-4: the set of limit points -/

/-- The open quadrant near the origin. -/
def nq : Filter (ℝ × ℝ) := 𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)

/-- The hypothesis of request E3A-4. -/
def Close (K : ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ k ∈ Ioo (0 : ℝ) 1, ∀ m ∈ Ioo (0 : ℝ) 1, k ^ 2 + m ^ 2 < 1 →
    |K k m - F (k / m)| ≤ C * ((k ^ 2 + m ^ 2) * (1 + log (1 / (k ^ 2 + m ^ 2))))

lemma diff_tendsto {K : ℝ → ℝ → ℝ} {C : ℝ} (h : Close K C) :
    Tendsto (fun p : ℝ × ℝ => K p.1 p.2 - F (p.1 / p.2)) nq (𝓝 0) := by
  have g : Continuous fun r : ℝ => C * (r - r * log r) :=
    continuous_const.mul (continuous_id.sub continuous_mul_log)
  have r : Tendsto (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) nq (𝓝 0) := by
    have c : Continuous fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by fun_prop
    have := c.tendsto (0, 0)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lim := (g.tendsto 0).comp r
  simp only [zero_mul, sub_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  have q : ∀ᶠ p : ℝ × ℝ in nq, p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
  have near : ∀ᶠ p : ℝ × ℝ in nq, p.1 < 1 ∧ p.2 < 1 := by
    have : Iio (1 : ℝ) ×ˢ Iio (1 : ℝ) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      prod_mem_nhds (Iio_mem_nhds one_pos) (Iio_mem_nhds one_pos)
    exact nhdsWithin_le_nhds this
  filter_upwards [q, near, r.eventually_lt_const one_pos] with p hp hn hr
  have := h p.1 ⟨hp.1, hn.1⟩ p.2 ⟨hp.2, hn.2⟩ hr
  rw [one_div, log_inv] at this
  rw [Real.norm_eq_abs, Function.comp_apply]
  refine this.trans (le_of_eq ?_)
  ring

/-- Along any path with `k/m → c`, `K → F c`. -/
theorem path_limit {K : ℝ → ℝ → ℝ} {C : ℝ} (h : Close K C) {ι : Type*} {l : Filter ι}
    {k m : ι → ℝ} (p : Tendsto (fun i => (k i, m i)) l nq) {c : ℝ}
    (r : Tendsto (fun i => k i / m i) l (𝓝 c)) :
    Tendsto (fun i => K (k i) (m i)) l (𝓝 (F c)) := by
  have := ((diff_tendsto h).comp p).add ((F_continuous.tendsto c).comp r)
  rw [zero_add] at this
  exact this.congr fun i => by simp

/-- Along any path with `k/m → ∞`, `K → 1/36`. -/
theorem path_limit_top {K : ℝ → ℝ → ℝ} {C : ℝ} (h : Close K C) {ι : Type*} {l : Filter ι}
    {k m : ι → ℝ} (p : Tendsto (fun i => (k i, m i)) l nq)
    (r : Tendsto (fun i => k i / m i) l atTop) :
    Tendsto (fun i => K (k i) (m i)) l (𝓝 (1 / 36)) := by
  have := ((diff_tendsto h).comp p).add (F_tendsto_atTop.comp r)
  rw [zero_add] at this
  exact this.congr fun i => by simp

/-- The ray `k = c m`. -/
theorem ray_limit {K : ℝ → ℝ → ℝ} {C : ℝ} (h : Close K C) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m => K (c * m) m) (𝓝[>] 0) (𝓝 (F c)) := by
  refine path_limit h ?_ ?_
  · have t : Tendsto (fun m : ℝ => (c * m, m)) (𝓝 0) (𝓝 (0, 0)) := by
      have x : Continuous fun m : ℝ => (c * m, m) := by fun_prop
      simpa using x.tendsto 0
    refine tendsto_nhdsWithin_iff.2 ⟨t.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with m hm
    exact ⟨mul_pos hc hm, hm⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with m hm
    exact (mul_div_cancel_right₀ c (ne_of_gt hm)).symm

/-- **The set of limit points at the origin is exactly `[1/36, 5/72]`.** -/
theorem limit_points {K : ℝ → ℝ → ℝ} {C : ℝ} (h : Close K C) :
    {x | MapClusterPt x nq fun p => K p.1 p.2} = Icc (1 / 36) (5 / 72) := by
  have closed : IsClosed {x | MapClusterPt x nq fun p => K p.1 p.2} := isClosed_setOfPred_clusterPt
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hx' : MapClusterPt x nq fun p => K p.1 p.2 := hx
    obtain ⟨U, hU, t⟩ := mapClusterPt_iff_ultrafilter.1 hx'
    have d := (diff_tendsto h).mono_left hU
    have t2 := t.sub d
    rw [sub_zero] at t2
    refine isClosed_Icc.mem_of_tendsto t2 ?_
    have q : ∀ᶠ p : ℝ × ℝ in nq, p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
    filter_upwards [hU q] with p hp
    have b := F_bounds (div_pos hp.1 hp.2).le
    rw [sub_sub_cancel]
    exact ⟨b.1.le, b.2⟩
  · have sub : Ioc (1 / 36 : ℝ) (5 / 72) ⊆ {x | MapClusterPt x nq fun p => K p.1 p.2} := by
      rw [← F_image]
      rintro _ ⟨c, hc, rfl⟩
      have path : ∀ (k : ℝ → ℝ), Continuous k → k 0 = 0 → (∀ m, 0 < m → 0 < k m) →
          Tendsto (fun m => k m / m) (𝓝[>] 0) (𝓝 c) →
          MapClusterPt (F c) nq fun p => K p.1 p.2 := by
        intro k ck k0 kp r
        have t : Tendsto (fun m : ℝ => (k m, m)) (𝓝[>] 0) nq := by
          have x : Continuous fun m : ℝ => (k m, m) := ck.prodMk continuous_id
          have y := x.tendsto 0
          rw [k0] at y
          refine tendsto_nhdsWithin_iff.2 ⟨y.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [eventually_mem_nhdsWithin] with m hm
          exact ⟨kp m hm, hm⟩
        have lim := path_limit h t r
        exact MapClusterPt.of_comp t lim.mapClusterPt
      rcases (show (0 : ℝ) ≤ c from hc).lt_or_eq with c0 | c0
      · refine path (fun m => c * m) (by fun_prop) (mul_zero c) (fun m hm => mul_pos c0 hm) ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin] with m hm
        exact (mul_div_cancel_right₀ c (ne_of_gt hm)).symm
      · subst c0
        refine path (fun m => m ^ 2) (by fun_prop) (by simp) (fun m hm => pow_pos hm 2) ?_
        have i : Tendsto (fun m : ℝ => m) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        refine i.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin] with m hm
        have : m ≠ 0 := ne_of_gt hm
        field_simp
    have := closure_minimal sub closed
    rwa [closure_Ioc (by norm_num : (1 / 36 : ℝ) ≠ 5 / 72)] at this

theorem no_limit {K : ℝ → ℝ → ℝ} {C : ℝ} (h : Close K C) :
    ¬ ∃ L, Tendsto (fun p : ℝ × ℝ => K p.1 p.2) nq (𝓝 L) := by
  rintro ⟨L, hL⟩
  have one : ∀ x ∈ Icc (1 / 36 : ℝ) (5 / 72), x = L := by
    intro x hx
    rw [← limit_points h] at hx
    have hx' : MapClusterPt x nq fun p => K p.1 p.2 := hx
    exact eq_of_nhds_neBot (ClusterPt.mono hx' hL)
  have a := one (1 / 36) (by norm_num)
  have b := one (5 / 72) (by norm_num)
  linarith

/-- Non-vacuity: `K(k,m) = F(k/m)` satisfies the hypothesis with `C = 0`. -/
theorem close_example : Close (fun k m => F (k / m)) 0 := by
  intro k _ m _ _
  simp

/-! ### E3A-3 and E3A-6: a class of regulators -/

def FW (W : ℝ → ℝ) (c : ℝ) : ℝ := 5 / 72 - 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * W (c * t)

lemma FW_tendsto {W : ℝ → ℝ} (hW : Measurable W) {B : ℝ} (hB : ∀ x, 0 ≤ x → |W x| ≤ B)
    {l : Filter ℝ} [l.IsCountablyGenerated] (pos : ∀ᶠ c in l, 0 < c) {w : ℝ}
    (lim : ∀ t : ℝ, 0 < t → Tendsto (fun c => W (c * t)) l (𝓝 w)) :
    Tendsto (FW W) l (𝓝 (5 / 72 - w / 24)) := by
  have h : Tendsto (fun c : ℝ => ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * W (c * t)) l
      (𝓝 (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * w)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun c => ?_) ?_ intervalIntegrable_const
      (ae_of_all _ fun t ht => ?_)
    · exact (((measurable_const.sub measurable_id).pow_const 3).mul
        (hW.comp (measurable_id.const_mul c))).aestronglyMeasurable
    · filter_upwards [pos] with c hc
      refine ae_of_all _ fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have h0 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith [ht.2]) 3
      have h1 : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hB _ (mul_pos hc ht.1).le)
    · rw [uIoc_of_le zero_le_one] at ht
      exact (lim t ht.1).const_mul _
  rw [intervalIntegral.integral_mul_const, cube] at h
  have := (h.const_mul (1 / 6)).const_sub (5 / 72)
  have e : 5 / 72 - 1 / 6 * (1 / 4 * w) = 5 / 72 - w / 24 := by ring
  rw [e] at this
  exact this

/-- E3A-3: any bounded measurable regulator with limits `w0` at `0+` and `1` at `∞`. -/
theorem FW_limits {W : ℝ → ℝ} (hW : Measurable W) {B : ℝ} (hB : ∀ x, 0 ≤ x → |W x| ≤ B)
    {w0 : ℝ} (h1 : Tendsto W atTop (𝓝 1)) (h0 : Tendsto W (𝓝[>] 0) (𝓝 w0)) :
    Tendsto (FW W) atTop (𝓝 (1 / 36)) ∧
      Tendsto (FW W) (𝓝[>] 0) (𝓝 (5 / 72 - w0 / 24)) := by
  constructor
  · have := FW_tendsto hW hB (eventually_gt_atTop 0) (w := 1)
      fun t ht => h1.comp (tendsto_id.atTop_mul_const ht)
    have e : (5 : ℝ) / 72 - 1 / 24 = 1 / 36 := by norm_num
    rwa [e] at this
  · refine FW_tendsto (l := 𝓝[>] (0 : ℝ)) hW hB eventually_mem_nhdsWithin fun t ht => h0.comp ?_
    have i : Tendsto (fun c : ℝ => c * t) (𝓝 0) (𝓝 (0 * t)) := tendsto_id.mul_const t
    rw [zero_mul] at i
    refine tendsto_nhdsWithin_iff.2 ⟨i.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with c hc
    exact mul_pos hc ht

/-- The affine map to the coefficient ratio. -/
theorem ratio (w : ℝ) : (12 - 72 * (1 / 36 : ℝ)) / 7 = 10 / 7 ∧ (12 - 72 * (5 / 72 : ℝ)) / 7 = 1
    ∧ (12 - 72 * (5 / 72 - w / 24)) / 7 = 1 + 3 * w / 7 := by
  refine ⟨by norm_num, by norm_num, by ring⟩

/-- E3A-6: every real number is the `c → 0+` limit for some admissible `W`. -/
theorem every_value (v : ℝ) : ∃ W : ℝ → ℝ, Measurable W ∧ (∃ B, ∀ x, 0 ≤ x → |W x| ≤ B) ∧
    Tendsto (FW W) atTop (𝓝 (1 / 36)) ∧ Tendsto (FW W) (𝓝[>] 0) (𝓝 v) := by
  set n := 24 * v - 2 / 3 with hn
  set W := fun x : ℝ => 1 - n * (1 / (x ^ 2 + 1)) with hW
  have m : Measurable W := by rw [hW]; fun_prop
  have bd : ∀ x : ℝ, 0 ≤ x → |W x| ≤ 1 + |n| := by
    intro x _
    have p : 0 < x ^ 2 + 1 := by positivity
    have q : 1 / (x ^ 2 + 1) ≤ 1 := (div_le_one p).2 (by nlinarith)
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg (one_div_pos.2 p).le]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) q)
  have top : Tendsto W atTop (𝓝 1) := by
    have : Tendsto (fun x : ℝ => 1 / (x ^ 2 + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero))
    have := (this.const_mul n).const_sub 1
    rwa [mul_zero, sub_zero] at this
  have zero : Tendsto W (𝓝[>] 0) (𝓝 (1 - n)) := by
    have c : Continuous W := by
      have : Continuous fun x : ℝ => 1 / (x ^ 2 + 1) :=
        continuous_const.div (by fun_prop) fun x => by positivity
      exact continuous_const.sub (continuous_const.mul this)
    have e : W 0 = 1 - n := by simp [hW]
    exact e ▸ (c.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨a, b⟩ := FW_limits m bd top zero
  have e : 5 / 72 - (1 - n) / 24 = v := by rw [hn]; ring
  exact ⟨W, m, ⟨_, bd⟩, a, e ▸ b⟩

end R3.E3L.Ray

#print axioms R3.E3L.Ray.F_strictAnti
#print axioms R3.E3L.Ray.F_image
#print axioms R3.E3L.Ray.F_closed
#print axioms R3.E3L.Ray.scaling
#print axioms R3.E3L.Ray.limit_points
#print axioms R3.E3L.Ray.no_limit
#print axioms R3.E3L.Ray.FW_limits
#print axioms R3.E3L.Ray.every_value