import LongTable.P_my98dc5i_pe575x

/-!
Exchange-gradient table. An abstract lemma: expansion bounds on a density `D` give the error
bound `Close K (6A)` assumed by `R3.E3L.Ray.limit_points`. Lean does not show here that the
density of post my980c68-cvzcb9 satisfies the four bounds, and the reduction of the
many-body integral to that density is a paper derivation, not machine-checked.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R3.E3L.Ray

noncomputable section

namespace R4.E4L.Bound

/-- The leading small-`y` profile, `y = k² t²`. -/
def M (k y : ℝ) : ℝ := -(k ^ 2 / 12) * (√y / k) * (1 - √y / k) ^ 3

/-- The substitution `y = Q²` turns the model integral into `F`. -/
lemma model {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    -m ^ 2 * (∫ y in (0 : ℝ)..k ^ 2, M k y / (y * (y + m ^ 2)))
      = k ^ 2 * (F (k / m) - 1 / 36) := by
  have v := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun Q : ℝ => Q ^ 2) (f' := fun Q => 2 * Q) (g := fun y => M k y / (y * (y + m ^ 2)))
    (a := 0) (b := k)
    (Continuous.continuousOn (by fun_prop))
    (fun Q _ => by simpa using hasDerivAt_pow 2 Q)
    (fun Q hQ => by
      rw [min_eq_left hk.le, max_eq_right hk.le] at hQ
      exact mul_nonneg zero_le_two hQ.1.le)
  rw [zero_pow two_ne_zero] at v
  rw [← v, ← scaling hk hm]
  congr 1
  refine intervalIntegral.integral_congr fun Q hQ => ?_
  rw [uIcc_of_le hk.le] at hQ
  simp only [Function.comp_apply, M, sqrt_sq hQ.1]
  ring

lemma M_cont (k : ℝ) : Continuous (M k) := by unfold M; fun_prop

lemma M_div_int {k : ℝ} (hk : 0 < k) :
    IntervalIntegrable (fun y => M k y / y) volume 0 (k ^ 2) := by
  have g : IntervalIntegrable (fun y : ℝ => y ^ (-(1 / 2) : ℝ)
      * (-(k ^ 2 / 12) / k * (1 - √y / k) ^ 3)) volume 0 (k ^ 2) :=
    (intervalIntegrable_rpow' (by norm_num)).mul_continuousOn
      (Continuous.continuousOn (by fun_prop))
  refine g.congr fun y hy => ?_
  rw [uIoc_of_le (sq_nonneg k)] at hy
  have s : 0 < √y := sqrt_pos.2 hy.1
  have e : y ^ (-(1 / 2) : ℝ) = (√y)⁻¹ := by
    rw [rpow_neg hy.1.le, ← sqrt_eq_rpow]
  have q : √y * √y = y := mul_self_sqrt hy.1.le
  simp only [M, e]
  generalize √y = u at s q ⊢
  subst q
  have := s.ne'
  have := hk.ne'
  field_simp

lemma log_mono {k r : ℝ} (hk : 0 < k) (h : k ≤ r) (h1 : r < 1) :
    k * (1 + log (1 / k)) ≤ r * (1 + log (1 / r)) := by
  have r0 : 0 < r := hk.trans_le h
  have a := log_le_sub_one_of_pos (div_pos r0 hk)
  rw [log_div r0.ne' hk.ne'] at a
  have b : k * (log r - log k) ≤ r - k := by
    have := mul_le_mul_of_nonneg_left a hk.le
    rwa [mul_sub k (r / k), mul_one, mul_div_cancel₀ _ hk.ne'] at this
  have c : log r ≤ 0 := log_nonpos r0.le h1.le
  have d : 0 ≤ (r - k) * (-log r) := mul_nonneg (by linarith) (by linarith)
  rw [one_div, one_div, log_inv, log_inv]
  nlinarith

/-- The estimate for one pair `(k, m)`. -/
theorem bound {k m A Y : ℝ} {D : ℝ → ℝ} (k0 : 0 < k) (k1 : k < 1) (m0 : 0 < m)
    (r1 : k ^ 2 + m ^ 2 < 1) (A0 : 0 ≤ A) (Y1 : 1 ≤ Y)
    (hint : IntervalIntegrable (fun y => D y / y) volume 0 Y)
    (ha : ∀ y ∈ Ioo 0 (k ^ 2), |D y - M k y| ≤ A * k ^ 4 * (√y / k))
    (hb : ∀ y ∈ Icc (k ^ 2) 1, |D y| ≤ A * k ^ 2 * (k ^ 2 + y))
    (hc : |∫ y in (1 : ℝ)..Y, D y / (y * (y + m ^ 2))| ≤ A * k ^ 2)
    (hd : |(∫ y in (0 : ℝ)..Y, D y / y) - k ^ 2 / 36|
        ≤ A * k ^ 4 * (1 + log (1 / k ^ 2))) :
    |(∫ y in (0 : ℝ)..Y, D y / (y + m ^ 2)) / k ^ 2 - F (k / m)|
      ≤ 6 * A * ((k ^ 2 + m ^ 2) * (1 + log (1 / (k ^ 2 + m ^ 2)))) := by
  set w := m ^ 2 with hw
  set r := k ^ 2 + w with hr
  set L := 1 + log (1 / r) with hL
  have w0 : 0 < w := by positivity
  have k20 : 0 < k ^ 2 := by positivity
  have k21 : k ^ 2 < 1 := pow_lt_one₀ k0.le k1 two_ne_zero
  have r0 : 0 < r := by positivity
  have L1 : 1 ≤ L := by
    have : 0 ≤ log (1 / r) := log_nonneg (by rw [le_div_iff₀ r0]; linarith)
    rw [hL]; linarith
  have sub : ∀ a b : ℝ, a ∈ Icc 0 Y → b ∈ Icc 0 Y →
      IntervalIntegrable (fun y => D y / y) volume a b := by
    intro a b x z
    refine hint.mono_set (uIcc_subset_uIcc ?_ ?_) <;> rw [uIcc_of_le (by linarith)] <;> assumption
  have z0 : (0 : ℝ) ∈ Icc 0 Y := ⟨le_rfl, by linarith⟩
  have z1 : k ^ 2 ∈ Icc 0 Y := ⟨k20.le, by linarith⟩
  have z2 : (1 : ℝ) ∈ Icc 0 Y := ⟨zero_le_one, Y1⟩
  have z3 : Y ∈ Icc 0 Y := ⟨by linarith, le_rfl⟩
  -- the three integrals in the screened part
  set E := fun y => D y / (y * (y + w)) with hE
  have Ei : ∀ a b : ℝ, a ∈ Icc 0 Y → b ∈ Icc 0 Y → IntervalIntegrable E volume a b := by
    intro a b x z
    have h := (sub a b x z).mul_continuousOn (g := fun y => (y + w)⁻¹)
      ((continuousOn_id.add continuousOn_const).inv₀ fun y hy => by
        have : min a b ≤ y := hy.1
        have : 0 ≤ y := (le_min x.1 z.1).trans this
        exact (show 0 < y + w by positivity).ne')
    refine h.congr fun y _ => ?_
    show D y / y * (y + w)⁻¹ = D y / (y * (y + w))
    rw [← div_eq_mul_inv, div_div]
  have split : (∫ y in (0 : ℝ)..Y, D y / (y + w))
      = (∫ y in (0 : ℝ)..Y, D y / y) - w * ∫ y in (0 : ℝ)..Y, E y := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint ((Ei 0 Y z0 z3).const_mul w)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume (0 : ℝ)] with y y0 hy
    rw [uIoc_of_le (by linarith)] at hy
    have yp : 0 < y := hy.1
    have : y + w ≠ 0 := by positivity
    simp only [hE]
    field_simp
    ring
  have three : (∫ y in (0 : ℝ)..Y, E y)
      = (∫ y in (0 : ℝ)..k ^ 2, E y) + (∫ y in (k ^ 2)..1, E y) + ∫ y in (1 : ℝ)..Y, E y := by
    rw [integral_add_adjacent_intervals (Ei _ _ z0 z1) (Ei _ _ z1 z2),
      integral_add_adjacent_intervals (Ei _ _ z0 z2) (Ei _ _ z2 z3)]
  -- part (a)
  have Mi : IntervalIntegrable (fun y => M k y / (y * (y + w))) volume 0 (k ^ 2) := by
    have h := (M_div_int k0).mul_continuousOn (g := fun y => (y + w)⁻¹)
      ((continuousOn_id.add continuousOn_const).inv₀ fun y hy => by
        rw [uIcc_of_le k20.le] at hy
        have : 0 ≤ y := hy.1
        exact (show 0 < y + w by positivity).ne')
    refine h.congr fun y _ => ?_
    show M k y / y * (y + w)⁻¹ = M k y / (y * (y + w))
    rw [← div_eq_mul_inv, div_div]
  have Pa : |w * (∫ y in (0 : ℝ)..k ^ 2, E y) + k ^ 2 * (F (k / m) - 1 / 36)|
      ≤ 2 * A * k ^ 4 := by
    have md := model k0 m0
    rw [← hw] at md
    have e : w * (∫ y in (0 : ℝ)..k ^ 2, E y) + k ^ 2 * (F (k / m) - 1 / 36)
        = ∫ y in (0 : ℝ)..k ^ 2, w * (E y - M k y / (y * (y + w))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (Ei _ _ z0 z1) Mi,
        ← md]
      ring
    have gi : IntervalIntegrable (fun y : ℝ => A * k ^ 3 * y ^ (-(1 / 2) : ℝ)) volume 0 (k ^ 2) :=
      (intervalIntegrable_rpow' (by norm_num)).const_mul _
    have b := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) k20.le
      (f := fun y => w * (E y - M k y / (y * (y + w)))) ?_ gi
    · rw [Real.norm_eq_abs, ← e] at b
      refine b.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
      norm_num
      rw [← sqrt_eq_rpow, sqrt_sq k0.le]
      ring
    · filter_upwards [MeasureTheory.Measure.ae_ne volume (k ^ 2)] with y yk hy
      have y0 : 0 < y := hy.1
      have s : 0 < √y := sqrt_pos.2 y0
      have ya := ha y ⟨y0, lt_of_le_of_ne hy.2 yk⟩
      have yw : 0 < y + w := by positivity
      have e2 : w * (E y - M k y / (y * (y + w))) = w / (y + w) * ((D y - M k y) / y) := by
        simp only [hE]; field_simp
      have e3 : A * k ^ 3 * y ^ (-(1 / 2) : ℝ) = A * k ^ 4 * (√y / k) / y := by
        have q : √y * √y = y := mul_self_sqrt y0.le
        rw [rpow_neg y0.le, ← sqrt_eq_rpow]
        generalize √y = u at s q ⊢
        subst q
        have := s.ne'
        have := k0.ne'
        field_simp
      rw [e2, e3, Real.norm_eq_abs, abs_mul, abs_div (D y - M k y), abs_of_pos y0,
        abs_of_pos (div_pos w0 yw)]
      refine (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) y0.le)
        ((div_le_one yw).2 (by linarith))).trans ?_
      exact div_le_div_of_nonneg_right ya y0.le
  -- part (b)
  have Pb : |w * ∫ y in (k ^ 2)..1, E y| ≤ 2 * A * k ^ 2 * (r * L) := by
    have ne : ∀ y ∈ uIcc (k ^ 2) 1, 0 < y ∧ 0 < y + w := by
      intro y hy
      rw [uIcc_of_le k21.le] at hy
      have : 0 < y := k20.trans_le hy.1
      exact ⟨this, by positivity⟩
    have der : ∀ y ∈ uIcc (k ^ 2) 1, HasDerivAt
        (fun y => A * k ^ 2 * (k ^ 2 * (log y - log (y + w)) + w * log (y + w)))
        (w * (A * k ^ 2 * (k ^ 2 + y) / (y * (y + w)))) y := by
      intro y hy
      obtain ⟨p, q⟩ := ne y hy
      have d1 := hasDerivAt_log p.ne'
      have d2 := ((hasDerivAt_id y).add_const w).log q.ne'
      refine (((d1.sub d2).const_mul (k ^ 2)).add (d2.const_mul w)).const_mul (A * k ^ 2)
        |>.congr_deriv ?_
      have := p.ne'
      have := q.ne'
      simp only [id_eq]
      field_simp
      ring
    have gi : IntervalIntegrable (fun y => w * (A * k ^ 2 * (k ^ 2 + y) / (y * (y + w))))
        volume (k ^ 2) 1 := by
      refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_))
      obtain ⟨p, q⟩ := ne y hy
      exact (mul_pos p q).ne'
    have b := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) k21.le
      (f := fun y => w * E y) (ae_of_all _ fun y hy => ?_) gi
    · rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at b
      refine b.trans ?_
      rw [integral_eq_sub_of_hasDerivAt der gi]
      have l1 : log (1 : ℝ) = 0 := log_one
      have k2w : k ^ 2 + w = r := hr.symm
      have u : k ^ 2 * (log r - log (k ^ 2) - log (1 + w)) ≤ w := by
        have a := log_le_sub_one_of_pos (div_pos r0 k20)
        rw [log_div r0.ne' k20.ne'] at a
        have c : 0 ≤ log (1 + w) := log_nonneg (by linarith)
        have := mul_le_mul_of_nonneg_left a k20.le
        rw [mul_sub (k ^ 2) (r / k ^ 2), mul_one, mul_div_cancel₀ _ k20.ne'] at this
        nlinarith [mul_nonneg k20.le c]
      have v : log (1 + w) - log r ≤ L := by
        have c : log (1 + w) ≤ w := by
          have := log_le_sub_one_of_pos (show 0 < 1 + w by linarith)
          linarith
        rw [hL, one_div, log_inv]
        linarith
      have v' := mul_le_mul_of_nonneg_left v w0.le
      have wL : w ≤ w * L := le_mul_of_one_le_right w0.le L1
      have wr : w * L ≤ r * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have main : k ^ 2 * (log 1 - log (1 + w)) + w * log (1 + w)
          - (k ^ 2 * (log (k ^ 2) - log (k ^ 2 + w)) + w * log (k ^ 2 + w)) ≤ 2 * (r * L) := by
        rw [l1, k2w]
        linarith
      have := mul_le_mul_of_nonneg_left main (show 0 ≤ A * k ^ 2 by positivity)
      rw [mul_sub] at this
      exact this.trans (le_of_eq (by ring))
    · have y0 : 0 < y := k20.trans hy.1
      have yw : 0 < y + w := by positivity
      have yy : 0 < y * (y + w) := mul_pos y0 yw
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos w0]
      refine mul_le_mul_of_nonneg_left ?_ w0.le
      simp only [hE]
      rw [abs_div, abs_of_pos yy]
      exact div_le_div_of_nonneg_right (hb y ⟨hy.1.le, hy.2⟩) yy.le
  -- part (c)
  have Pc : |w * ∫ y in (1 : ℝ)..Y, E y| ≤ w * (A * k ^ 2) := by
    rw [abs_mul, abs_of_pos w0]
    exact mul_le_mul_of_nonneg_left hc w0.le
  -- assembly
  have Pd : |(∫ y in (0 : ℝ)..Y, D y / y) - k ^ 2 / 36| ≤ A * k ^ 2 * (r * L) := by
    have lm := log_mono k20 (show k ^ 2 ≤ r by linarith) r1
    have := mul_le_mul_of_nonneg_left lm (show 0 ≤ A * k ^ 2 by positivity)
    exact hd.trans (le_of_eq_of_le (by ring) this)
  have rL : r ≤ r * L := le_mul_of_one_le_right r0.le L1
  have Pa' : 2 * A * k ^ 4 ≤ 2 * A * k ^ 2 * (r * L) := by
    have := mul_le_mul_of_nonneg_left (show k ^ 2 ≤ r * L by linarith)
      (show 0 ≤ 2 * A * k ^ 2 by positivity)
    exact le_of_eq_of_le (by ring) this
  have Pc' : w * (A * k ^ 2) ≤ A * k ^ 2 * (r * L) := by
    have := mul_le_mul_of_nonneg_left (show w ≤ r * L by linarith)
      (show 0 ≤ A * k ^ 2 by positivity)
    exact le_of_eq_of_le (by ring) this
  have key : |(∫ y in (0 : ℝ)..Y, D y / (y + w)) - k ^ 2 * F (k / m)| ≤ 6 * A * k ^ 2 * (r * L) := by
    have e : (∫ y in (0 : ℝ)..Y, D y / (y + w)) - k ^ 2 * F (k / m)
        = ((∫ y in (0 : ℝ)..Y, D y / y) - k ^ 2 / 36)
          - (w * (∫ y in (0 : ℝ)..k ^ 2, E y) + k ^ 2 * (F (k / m) - 1 / 36))
          - w * (∫ y in (k ^ 2)..1, E y) - w * ∫ y in (1 : ℝ)..Y, E y := by
      rw [split, three]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
    linarith
  have e : (∫ y in (0 : ℝ)..Y, D y / (y + w)) / k ^ 2 - F (k / m)
      = ((∫ y in (0 : ℝ)..Y, D y / (y + w)) - k ^ 2 * F (k / m)) / k ^ 2 := by
    field_simp
  rw [e, abs_div, abs_of_pos k20, div_le_iff₀ k20]
  exact key.trans (le_of_eq (by ring))

/-! ### The set of limit points -/

/-- The bounds asked of one family `D`, for `k ∈ (0, k0)`. -/
structure Data (D : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (A k0 : ℝ) : Prop where
  A0 : 0 ≤ A
  Y1 : ∀ k ∈ Ioo 0 k0, 1 ≤ Y k
  int : ∀ k ∈ Ioo 0 k0, IntervalIntegrable (fun y => D k y / y) volume 0 (Y k)
  low : ∀ k ∈ Ioo 0 k0, ∀ y ∈ Ioo 0 (k ^ 2), |D k y - M k y| ≤ A * k ^ 4 * (√y / k)
  mid : ∀ k ∈ Ioo 0 k0, ∀ y ∈ Icc (k ^ 2) 1, |D k y| ≤ A * k ^ 2 * (k ^ 2 + y)
  high : ∀ k ∈ Ioo 0 k0, ∀ m : ℝ, 0 < m → k ^ 2 + m ^ 2 < 1 →
    |∫ y in (1 : ℝ)..Y k, D k y / (y * (y + m ^ 2))| ≤ A * k ^ 2
  zero : ∀ k ∈ Ioo 0 k0, |(∫ y in (0 : ℝ)..Y k, D k y / y) - k ^ 2 / 36|
    ≤ A * k ^ 4 * (1 + log (1 / k ^ 2))

/-- The normalised response built from `D`. -/
def Kof (D : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (k m : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..Y k, D k y / (y + m ^ 2)) / k ^ 2

theorem error_bound {D Y A k0} (h : Data D Y A k0) (k01 : k0 ≤ 1) {k m : ℝ}
    (hk : k ∈ Ioo 0 k0) (hm : 0 < m) (r1 : k ^ 2 + m ^ 2 < 1) :
    |Kof D Y k m - F (k / m)|
      ≤ 6 * A * ((k ^ 2 + m ^ 2) * (1 + log (1 / (k ^ 2 + m ^ 2)))) :=
  bound hk.1 (hk.2.trans_le k01) hm r1 h.A0 (h.Y1 k hk) (h.int k hk) (h.low k hk)
    (h.mid k hk) (h.high k hk m hm r1) (h.zero k hk)

/-- With `k0 = 1` this is exactly the hypothesis of `R3.E3L.Ray.limit_points`. -/
theorem close {D Y A} (h : Data D Y A 1) : Close (Kof D Y) (6 * A) :=
  fun _ hk _ hm r1 => error_bound h le_rfl hk hm.1 r1

theorem limit_points {D Y A k0} (h : Data D Y A k0) (k00 : 0 < k0) (k01 : k0 ≤ 1) :
    {x | MapClusterPt x nq fun p => Kof D Y p.1 p.2} = Icc (1 / 36) (5 / 72) := by
  set G : ℝ → ℝ → ℝ := fun k m => if k < k0 then Kof D Y k m else F (k / m) with hG
  have cG : Close G (6 * A) := by
    intro k hk m hm r1
    simp only [hG]
    split_ifs with c
    · exact error_bound h k01 ⟨hk.1, c⟩ hm.1 r1
    · rw [sub_self, abs_zero]
      have r0 : 0 < k ^ 2 + m ^ 2 := by have := pow_pos hk.1 2; positivity
      have : 0 ≤ log (1 / (k ^ 2 + m ^ 2)) := log_nonneg (by rw [le_div_iff₀ r0]; linarith)
      have := h.A0
      positivity
  have eq : (fun p : ℝ × ℝ => G p.1 p.2) =ᶠ[nq] fun p => Kof D Y p.1 p.2 := by
    have : ∀ᶠ p : ℝ × ℝ in nq, p.1 < k0 := by
      have : Iio k0 ×ˢ (univ : Set ℝ) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
        prod_mem_nhds (Iio_mem_nhds k00) univ_mem
      exact (show ∀ᶠ p : ℝ × ℝ in nq, p ∈ Iio k0 ×ˢ (univ : Set ℝ) from
        nhdsWithin_le_nhds this).mono fun p hp => hp.1
    exact this.mono fun p hp => by simp only [hG, ite_eq_left hp]
  rw [← R3.E3L.Ray.limit_points cG]
  ext x
  simp only [mem_ofPred_eq, MapClusterPt, ClusterPt, Filter.map_congr eq]

/-! ### Non-vacuity -/

def Dex (k y : ℝ) : ℝ := if y ≤ k ^ 2 then M k y else 5 / 72 * k ^ 2 * (y - k ^ 2)

/-- An explicit family satisfies all the bounds, with `Y = 1`, `A = 1`, `k0 = 1`. -/
theorem nonvacuous : Data Dex (fun _ => 1) 1 1 := by
  have hi : ∀ k ∈ Ioo (0 : ℝ) 1, 0 < k ^ 2 ∧ k ^ 2 < 1 := fun k hk =>
    ⟨pow_pos hk.1 2, pow_lt_one₀ hk.1.le hk.2 two_ne_zero⟩
  have parts : ∀ k ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun y => Dex k y / y) volume 0 1 ∧
      (∫ y in (0 : ℝ)..1, Dex k y / y)
        = k ^ 2 / 36 - 5 / 72 * k ^ 4 * (1 + log (1 / k ^ 2)) := by
    intro k hk
    obtain ⟨p, q⟩ := hi k hk
    have e1 : EqOn (fun y => M k y / y) (fun y => Dex k y / y) (uIoc 0 (k ^ 2)) := by
      intro y hy
      rw [uIoc_of_le p.le] at hy
      simp only [Dex, ite_eq_left hy.2]
    have e2 : EqOn (fun y => 5 / 72 * k ^ 2 * (1 - k ^ 2 * y⁻¹)) (fun y => Dex k y / y)
        (uIoc (k ^ 2) 1) := by
      intro y hy
      rw [uIoc_of_le q.le] at hy
      have : y ≠ 0 := (p.trans hy.1).ne'
      simp only [Dex, ite_eq_right (not_le.2 hy.1)]
      field_simp
    have i1 := (M_div_int hk.1).congr e1
    have nz : (0 : ℝ) ∉ uIcc (k ^ 2) 1 := by
      rw [uIcc_of_le q.le]; exact fun h => absurd h.1 (not_le.2 p)
    have iv : IntervalIntegrable (fun y : ℝ => y⁻¹) volume (k ^ 2) 1 :=
      intervalIntegral.intervalIntegrable_inv
        (fun y hy h => nz (h ▸ hy)) continuousOn_id
    have i2 := ((intervalIntegrable_const (c := (1 : ℝ))).sub (iv.const_mul (k ^ 2))).const_mul
      (5 / 72 * k ^ 2)
    have j2 := i2.congr e2
    refine ⟨i1.trans j2, ?_⟩
    have v1 : (∫ y in (0 : ℝ)..k ^ 2, M k y / y) = -(k ^ 2 / 24) := by
      have v := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (f := fun Q : ℝ => Q ^ 2) (f' := fun Q => 2 * Q) (g := fun y => M k y / y)
        (a := 0) (b := k)
        (Continuous.continuousOn (by fun_prop))
        (fun Q _ => by simpa using hasDerivAt_pow 2 Q)
        (fun Q hQ => by
          rw [min_eq_left hk.1.le, max_eq_right hk.1.le] at hQ
          exact mul_nonneg zero_le_two hQ.1.le)
      rw [zero_pow two_ne_zero] at v
      rw [← v]
      have e : (∫ Q in (0 : ℝ)..k, ((fun y => M k y / y) ∘ fun Q => Q ^ 2) Q * (2 * Q))
          = ∫ Q in (0 : ℝ)..k, -(k / 6) * (1 - Q / k) ^ 3 := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [MeasureTheory.Measure.ae_ne volume (0 : ℝ)] with Q Q0 hQ
        rw [uIoc_of_le hk.1.le] at hQ
        have := hk.1.ne'
        simp only [Function.comp_apply, M, sqrt_sq hQ.1.le]
        field_simp
        ring
      rw [e, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (fun t => (1 - t) ^ 3) hk.1.ne',
        zero_div, div_self hk.1.ne', cube, smul_eq_mul]
      ring
    have v2 : (∫ y in (k ^ 2)..1, 5 / 72 * k ^ 2 * (1 - k ^ 2 * y⁻¹))
        = 5 / 72 * k ^ 2 * ((1 - k ^ 2) - k ^ 2 * log (1 / k ^ 2)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const (iv.const_mul (k ^ 2)),
        intervalIntegral.integral_const_mul, integral_inv nz,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [← integral_add_adjacent_intervals i1 j2,
      ← intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => e1 hy),
      ← intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => e2 hy), v1, v2]
    ring
  refine ⟨zero_le_one, fun _ _ => le_rfl, fun k hk => (parts k hk).1, ?_, ?_, ?_, ?_⟩
  · intro k hk y hy
    simp only [Dex, ite_eq_left hy.2.le, sub_self, abs_zero]
    have := hk.1
    positivity
  · intro k hk y hy
    obtain ⟨p, q⟩ := hi k hk
    unfold Dex
    split_ifs with c
    · have : y = k ^ 2 := le_antisymm c hy.1
      have Mz : M k y = 0 := by
        unfold M; rw [this, sqrt_sq hk.1.le, div_self hk.1.ne']; ring
      rw [Mz, abs_zero, this]; positivity
    · have d : 0 ≤ y - k ^ 2 := by linarith [hy.1]
      rw [abs_of_nonneg (by positivity)]
      have a : 5 / 72 * k ^ 2 * (y - k ^ 2) ≤ 1 * k ^ 2 * (k ^ 2 + y) :=
        mul_le_mul (by nlinarith) (by linarith) d (by positivity)
      exact a
  · intro k _ m _ _
    rw [intervalIntegral.integral_same, abs_zero]
    positivity
  · intro k hk
    obtain ⟨p, q⟩ := hi k hk
    rw [(parts k hk).2, sub_sub_cancel_left, abs_neg, one_mul]
    have l0 : 0 ≤ log (1 / k ^ 2) := log_nonneg (by rw [le_div_iff₀ p]; linarith)
    have nn : 0 ≤ k ^ 4 * (1 + log (1 / k ^ 2)) := by positivity
    rw [abs_of_nonneg (by positivity), mul_assoc]
    exact mul_le_of_le_one_left nn (by norm_num)

end R4.E4L.Bound

#print axioms R4.E4L.Bound.error_bound
#print axioms R4.E4L.Bound.close
#print axioms R4.E4L.Bound.limit_points
#print axioms R4.E4L.Bound.nonvacuous