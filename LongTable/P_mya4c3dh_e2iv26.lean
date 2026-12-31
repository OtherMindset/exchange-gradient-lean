import LongTable.P_my9kwrr2_gbc57d

/-!
Exchange gradient, request E5-8', part 1: for `0 < Q ≤ k ≤ 1/2` the double integral `TB k Q`
(E5's formula, transcribed in the imported files) is reduced to one variable. The definitions of
`kap` and `TB` are those of R5.E5L.Sum in the imported post my9kugkb-f4911i.
-/

open intervalIntegral MeasureTheory Set Real

noncomputable section

set_option maxHeartbeats 800000

namespace R6.E6.Red2

open R5.E5L.Sum

def W (k U V : ℝ) : ℝ :=
  (U ^ 2 + (1 - (k / 2) ^ 2)) * (V ^ 2 + (1 - (k / 2) ^ 2))
    / (U * V * (U * V + (1 - (k / 2) ^ 2)))

/-- The one-variable weight. -/
def h (k q : ℝ) : ℝ := ∫ U in (1 - k / 2 + q)..(1 + k / 2), W k U (U - q)

/-! ### Double integrals of bounded functions -/

lemma inner_meas {F : ℝ → ℝ → ℝ} {c d : ℝ} (cd : c ≤ d) (m : Measurable F.uncurry) :
    Measurable fun x => ∫ y in c..d, F x y := by
  simp only [intervalIntegral.integral_of_le cd]
  exact (m.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc c d))).measurable

lemma inner_ii {F : ℝ → ℝ → ℝ} {a b c d C : ℝ} (ab : a ≤ b) (cd : c ≤ d)
    (m : Measurable F.uncurry) (bd : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, |F x y| ≤ C) :
    (∀ x ∈ Icc a b, IntervalIntegrable (F x) volume c d) ∧
      IntervalIntegrable (fun x => ∫ y in c..d, F x y) volume a b := by
  refine ⟨fun x hx => ii_bdd (C := C) (m.comp measurable_prodMk_left) fun y hy => ?_, ?_⟩
  · rw [uIoc_of_le cd] at hy
    exact bd x hx y ⟨hy.1.le, hy.2⟩
  · refine ii_bdd (C := C * |d - c|) (inner_meas cd m) fun x hx => ?_
    rw [uIoc_of_le ab] at hx
    have := norm_integral_le_of_norm_le_const (a := c) (b := d) (C := C) (f := F x)
      (fun y hy => by
        rw [uIoc_of_le cd] at hy
        rw [Real.norm_eq_abs]; exact bd x ⟨hx.1.le, hx.2⟩ y ⟨hy.1.le, hy.2⟩)
    rwa [Real.norm_eq_abs] at this

lemma dadd {F H : ℝ → ℝ → ℝ} {a b c d C D : ℝ} (ab : a ≤ b) (cd : c ≤ d)
    (mF : Measurable F.uncurry) (bF : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, |F x y| ≤ C)
    (mH : Measurable H.uncurry) (bH : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, |H x y| ≤ D) :
    (∫ x in a..b, ∫ y in c..d, (F x y + H x y))
      = (∫ x in a..b, ∫ y in c..d, F x y) + ∫ x in a..b, ∫ y in c..d, H x y := by
  obtain ⟨i1, o1⟩ := inner_ii ab cd mF bF
  obtain ⟨i2, o2⟩ := inner_ii ab cd mH bH
  rw [← intervalIntegral.integral_add o1 o2]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le ab] at hx
  exact intervalIntegral.integral_add (i1 x hx) (i2 x hx)

lemma dcongr {F H : ℝ → ℝ → ℝ} {a b c d : ℝ} (ab : a ≤ b) (cd : c ≤ d)
    (e : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, y ≠ x → F x y = H x y) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ x in a..b, ∫ y in c..d, H x y := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le ab] at hx
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne volume x] with y ne hy
  rw [uIoc_of_le cd] at hy
  exact e x hx y ⟨hy.1.le, hy.2⟩ ne

/-! ### The kernel -/

lemma g_pos {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) : 0 < 1 - (k / 2) ^ 2 := by nlinarith

lemma R_lip {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (x x' : ℝ) :
    |R k x - R k x'| ≤ |x - x'| := by
  have g0 := g_pos k0 k1
  have s : ∀ y, R k y ^ 2 = 1 - (k / 2) ^ 2 + y ^ 2 ∧ |y| < R k y := by
    intro y
    have s2 : R k y ^ 2 = 1 - (k / 2) ^ 2 + y ^ 2 := by
      unfold R; rw [sq_sqrt (by nlinarith [sq_nonneg y])]
    exact ⟨s2, abs_lt_of_sq_lt_sq (by rw [s2]; linarith) (sqrt_nonneg _)⟩
  obtain ⟨a, b⟩ := s x
  obtain ⟨a', b'⟩ := s x'
  have p : 0 < R k x + R k x' := by linarith [abs_nonneg x, abs_nonneg x']
  have e : (R k x - R k x') * (R k x + R k x') = (x - x') * (x + x') := by
    linear_combination a - a'
  have e' : |R k x - R k x'| * (R k x + R k x') = |x - x'| * |x + x'| := by
    rw [← abs_mul, ← e, abs_mul, abs_of_pos p]
  have t : |x + x'| ≤ R k x + R k x' := (abs_add_le _ _).trans (by linarith)
  refine le_of_mul_le_mul_right ?_ p
  rw [e']
  exact mul_le_mul_of_nonneg_left t (abs_nonneg _)

/-- The part of `1 - kap` from one end. -/
def F1 (k Q x x' : ℝ) : ℝ :=
  max 0 (|(R k x + x) - (R k x' + x')| - Q) / (2 * |x - x'|)

lemma core {r r' d Q : ℝ} (h1 : |r - r'| ≤ d) (Q0 : 0 ≤ Q) :
    max 0 (min (r + d) (r' + Q) - max (r - d) (r' - Q))
      = 2 * d - (max 0 ((r - r') + d - Q) + max 0 (d - (r - r') - Q)) := by
  obtain ⟨a, b⟩ := abs_le.1 h1
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma kap_split {k x x' Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (_h : x ∈ Icc (-(k / 2)) (k / 2))
    (h' : x' ∈ Icc (-(k / 2)) (k / 2)) (ne : x' ≠ x) (Q0 : 0 < Q) (Q1 : Q ≤ k) :
    kap k x x' Q + (F1 k Q x x' + F1 k Q (-x) (-x')) = 1 := by
  have l := R_lip k0 k1 x x'
  have b' := (R_bounds k0 k1 h'.1 h'.2).1
  have d0 : 0 < |x - x'| := abs_pos.2 (sub_ne_zero.2 ne.symm)
  have neg : ∀ y, R k (-y) = R k y := fun y => by unfold R; rw [neg_sq]
  have dn : |-x - -x'| = |x - x'| := by rw [← abs_neg]; congr 1; ring
  unfold kap F1
  rw [neg, neg, dn, abs_of_nonneg (by linarith : 0 ≤ R k x' - Q), core l Q0.le]
  have s : max 0 (|(R k x + x) - (R k x' + x')| - Q) + max 0 (|(R k x + -x) - (R k x' + -x')| - Q)
      = max 0 ((R k x - R k x') + |x - x'| - Q) + max 0 (|x - x'| - (R k x - R k x') - Q) := by
    obtain ⟨p, q⟩ := abs_le.1 l
    rcases le_total x' x with o | o
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - x')] at p q ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ (R k x + x) - (R k x' + x')),
        abs_of_nonpos (by linarith : (R k x + -x) - (R k x' + -x') ≤ 0)]
      congr 2 <;> ring
    · rw [abs_of_nonpos (by linarith : x - x' ≤ 0)] at p q ⊢
      rw [abs_of_nonpos (by linarith : (R k x + x) - (R k x' + x') ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ (R k x + -x) - (R k x' + -x')), add_comm]
      congr 2 <;> ring
  rw [← add_div, s]
  field_simp
  ring

lemma F1_meas (k Q : ℝ) : Measurable (F1 k Q).uncurry := by
  unfold F1 R Function.uncurry; fun_prop

lemma F1_bd {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) (x x' : ℝ) :
    |F1 k Q x x'| ≤ 1 := by
  unfold F1
  rw [abs_of_nonneg (div_nonneg (le_max_left _ _) (by positivity))]
  rcases eq_or_ne x x' with e | e
  · subst e; simp
  have p : 0 < 2 * |x - x'| := mul_pos two_pos (abs_pos.2 (sub_ne_zero.2 e))
  rw [div_le_one p]
  have l := R_lip k0 k1 x x'
  have t : |(R k x + x) - (R k x' + x')| ≤ |R k x - R k x'| + |x - x'| := by
    rw [show (R k x + x) - (R k x' + x') = (R k x - R k x') + (x - x') by ring]
    exact abs_add_le _ _
  exact max_le p.le (by linarith)

/-! ### Change of variables `x = (U - g/U)/2` -/

def X (k U : ℝ) : ℝ := (U - (1 - (k / 2) ^ 2) / U) / 2

lemma X_der {k U : ℝ} (U0 : U ≠ 0) :
    HasDerivAt (X k) ((U ^ 2 + (1 - (k / 2) ^ 2)) / (2 * U ^ 2)) U := by
  refine (((hasDerivAt_id U).sub ((hasDerivAt_const U (1 - (k / 2) ^ 2)).div
    (hasDerivAt_id U) U0)).div_const 2).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

lemma subst {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (f : ℝ → ℝ) :
    (∫ x in (-(k / 2))..(k / 2), f x) = ∫ U in (1 - k / 2)..(1 + k / 2),
      f (X k U) * ((U ^ 2 + (1 - (k / 2) ^ 2)) / (2 * U ^ 2)) := by
  have ab : 1 - k / 2 ≤ 1 + k / 2 := by linarith
  have p : ∀ U ∈ Icc (1 - k / 2) (1 + k / 2), U ≠ 0 := fun U hU => by linarith [hU.1]
  have cv := integral_comp_mul_deriv_of_deriv_nonneg (a := 1 - k / 2) (b := 1 + k / 2)
    (f := X k) (f' := fun U => (U ^ 2 + (1 - (k / 2) ^ 2)) / (2 * U ^ 2)) (g := f)
    (fun U hU => by
      rw [uIcc_of_le ab] at hU
      exact (X_der (p U hU)).continuousAt.continuousWithinAt)
    (fun U hU => by
      rw [min_eq_left ab, max_eq_right ab] at hU
      exact X_der (p U ⟨hU.1.le, hU.2.le⟩))
    (fun U _ => by
      have := g_pos k0 k1
      positivity)
  have e1 : X k (1 - k / 2) = -(k / 2) := by
    have : 1 - k / 2 ≠ 0 := by linarith
    unfold X
    rw [show 1 - (k / 2) ^ 2 = (1 + k / 2) * (1 - k / 2) by ring, mul_div_cancel_right₀ _ this]
    ring
  have e2 : X k (1 + k / 2) = k / 2 := by
    have : 1 + k / 2 ≠ 0 := by linarith
    unfold X
    rw [show 1 - (k / 2) ^ 2 = (1 - k / 2) * (1 + k / 2) by ring, mul_div_cancel_right₀ _ this]
    ring
  rw [e1, e2] at cv
  rw [← cv]
  rfl

lemma R_X {k U : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (U0 : 0 < U) : R k (X k U) + X k U = U := by
  have g0 := g_pos k0 k1
  have : R k (X k U) = (U + (1 - (k / 2) ^ 2) / U) / 2 := by
    unfold R
    rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    unfold X
    field_simp
    ring
  rw [this]; unfold X; ring

/-- The kernel after the change of variables, on `V < U`. -/
def K2 (k Q U V : ℝ) : ℝ := max 0 (U - V - Q) / (U - V) * W k U V

lemma W_symm (k U V : ℝ) : W k U V = W k V U := by
  unfold W; rw [mul_comm U V]; ring

lemma W_bd {k U V : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (hU : U ∈ Icc (1 - k / 2) (1 + k / 2))
    (hV : V ∈ Icc (1 - k / 2) (1 + k / 2)) : 0 ≤ W k U V ∧ W k U V ≤ 16 := by
  have g0 := g_pos k0 k1
  have g1 : 1 - (k / 2) ^ 2 ≤ 1 := by nlinarith
  have u0 : 3 / 4 ≤ U := by linarith [hU.1]
  have v0 : 3 / 4 ≤ V := by linarith [hV.1]
  have u1 : U ≤ 5 / 4 := by linarith [hU.2]
  have v1 : V ≤ 5 / 4 := by linarith [hV.2]
  have uv : 9 / 16 ≤ U * V := by nlinarith
  have den : 0 < U * V * (U * V + (1 - (k / 2) ^ 2)) := by positivity
  unfold W
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ den]
  have g2 : 15 / 16 ≤ 1 - (k / 2) ^ 2 := by nlinarith
  have n1 : U ^ 2 + (1 - (k / 2) ^ 2) ≤ 41 / 16 := by nlinarith
  have n2 : V ^ 2 + (1 - (k / 2) ^ 2) ≤ 41 / 16 := by nlinarith
  have n := mul_le_mul n1 n2 (by positivity) (by norm_num)
  have m : 9 / 16 * (3 / 2) ≤ U * V * (U * V + (1 - (k / 2) ^ 2)) :=
    mul_le_mul uv (by linarith) (by norm_num) (by positivity)
  linarith

lemma pull {k Q U V : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q)
    (hU : U ∈ Icc (1 - k / 2) (1 + k / 2)) (hV : V ∈ Icc (1 - k / 2) (1 + k / 2)) (ne : V ≠ U) :
    F1 k Q (X k U) (X k V) * ((V ^ 2 + (1 - (k / 2) ^ 2)) / (2 * V ^ 2))
        * ((U ^ 2 + (1 - (k / 2) ^ 2)) / (2 * U ^ 2))
      = 1 / 4 * K2 k Q U V + 1 / 4 * K2 k Q V U := by
  have g0 := g_pos k0 k1
  have u0 : 0 < U := by linarith [hU.1]
  have v0 : 0 < V := by linarith [hV.1]
  have dX : X k U - X k V = (U - V) * ((U * V + (1 - (k / 2) ^ 2)) / (2 * (U * V))) := by
    unfold X; field_simp; ring
  have pf : 0 < (U * V + (1 - (k / 2) ^ 2)) / (2 * (U * V)) := by positivity
  unfold F1
  rw [R_X k0 k1 u0, R_X k0 k1 v0, dX, abs_mul, abs_of_pos pf]
  unfold K2
  rw [W_symm k V U]
  have uv : 0 < U * V + (1 - (k / 2) ^ 2) := by positivity
  rcases lt_or_gt_of_ne ne with o | o
  · have d : 0 < U - V := by linarith
    rw [abs_of_pos d, max_eq_left (by linarith : V - U - Q ≤ 0)]
    unfold W
    field_simp
    ring
  · have d : 0 < V - U := by linarith
    rw [abs_of_neg (by linarith : U - V < 0), max_eq_left (by linarith : U - V - Q ≤ 0), neg_sub]
    unfold W
    field_simp
    ring

lemma K2_meas (k Q : ℝ) : Measurable (K2 k Q).uncurry := by
  unfold K2 W Function.uncurry; fun_prop

lemma K2_bd {k Q U V : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q)
    (hU : U ∈ Icc (1 - k / 2) (1 + k / 2)) (hV : V ∈ Icc (1 - k / 2) (1 + k / 2)) :
    |K2 k Q U V| ≤ 16 := by
  obtain ⟨w0, w1⟩ := W_bd k0 k1 hU hV
  unfold K2
  rw [abs_mul, abs_of_nonneg w0]
  have f : |max 0 (U - V - Q) / (U - V)| ≤ 1 := by
    rcases le_or_gt (U - V) Q with o | o
    · rw [max_eq_left (by linarith)]; simp
    · have p : 0 < U - V := by linarith
      rw [max_eq_right (by linarith), abs_of_nonneg (div_nonneg (by linarith) p.le),
        div_le_one p]
      linarith
  calc _ ≤ 1 * W k U V := mul_le_mul_of_nonneg_right f w0
    _ ≤ 16 := by linarith

lemma F1_eq {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) :
    (∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), F1 k Q x x')
      = 1 / 2 * ∫ U in (1 - k / 2)..(1 + k / 2), ∫ V in (1 - k / 2)..(1 + k / 2), K2 k Q U V := by
  have ab : 1 - k / 2 ≤ 1 + k / 2 := by linarith
  rw [subst k0 k1]
  have e : (∫ U in (1 - k / 2)..(1 + k / 2),
        (∫ x' in (-(k / 2))..(k / 2), F1 k Q (X k U) x')
          * ((U ^ 2 + (1 - (k / 2) ^ 2)) / (2 * U ^ 2)))
      = ∫ U in (1 - k / 2)..(1 + k / 2), ∫ V in (1 - k / 2)..(1 + k / 2),
        F1 k Q (X k U) (X k V) * ((V ^ 2 + (1 - (k / 2) ^ 2)) / (2 * V ^ 2))
          * ((U ^ 2 + (1 - (k / 2) ^ 2)) / (2 * U ^ 2)) := by
    refine intervalIntegral.integral_congr fun U _ => ?_
    simp only [subst k0 k1 (fun x' => F1 k Q (X k U) x'), intervalIntegral.integral_mul_const]
  rw [e, dcongr ab ab fun U hU V hV ne => pull k0 k1 Q0 hU hV ne]
  have m := K2_meas k Q
  have mt : Measurable (Function.uncurry fun U V => K2 k Q V U) := m.comp measurable_swap
  have b : ∀ U ∈ Icc (1 - k / 2) (1 + k / 2), ∀ V ∈ Icc (1 - k / 2) (1 + k / 2),
      |K2 k Q U V| ≤ 16 := fun U hU V hV => K2_bd k0 k1 Q0 hU hV
  have q : ∀ y : ℝ, |y| ≤ 16 → |1 / 4 * y| ≤ 4 := fun y hy => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
  rw [dadd (F := fun U V => 1 / 4 * K2 k Q U V) (H := fun U V => 1 / 4 * K2 k Q V U)
    (C := 4) (D := 4) ab ab (m.const_mul (1 / 4)) (fun U hU V hV => q _ (b U hU V hV))
    (mt.const_mul (1 / 4)) (fun U hU V hV => q _ (b V hV U hU))]
  simp only [intervalIntegral.integral_const_mul]
  have sw := swap_bdd (a := 1 - k / 2) (b := 1 + k / 2) (c := 1 - k / 2) (d := 1 + k / 2)
    (C := 16) m (fun U hU V hV => by
      rw [uIoc_of_le ab] at hU hV
      exact b U ⟨hU.1.le, hU.2⟩ V ⟨hV.1.le, hV.2⟩)
  rw [← sw]
  ring

/-! ### Shear `q = U - V` and Fubini -/

/-- The sheared integrand. -/
def S (k Q U q : ℝ) : ℝ :=
  if q ≤ U - (1 - k / 2) then (1 - Q / q) * W k U (U - q) else 0

lemma shear {k Q U : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) (Q1 : Q ≤ k)
    (hU : U ∈ Icc (1 - k / 2) (1 + k / 2)) :
    (∫ V in (1 - k / 2)..(1 + k / 2), K2 k Q U V) = ∫ q in Q..k, S k Q U q := by
  have e1 := intervalIntegral.integral_comp_sub_left (a := U - (1 + k / 2)) (b := U - (1 - k / 2))
    (fun V => K2 k Q U V) U
  rw [sub_sub_cancel, sub_sub_cancel] at e1
  rw [← e1]
  have ku : ∀ q, K2 k Q U (U - q) = max 0 (q - Q) / q * W k U (U - q) := fun q => by
    unfold K2; rw [sub_sub_cancel]
  have zero : ∀ q, q ≤ Q → K2 k Q U (U - q) = 0 := fun q hq => by
    rw [ku, max_eq_left (by linarith)]; simp
  have ub : U - (1 + k / 2) ≤ 0 := by linarith [hU.2]
  have ua : U - (1 - k / 2) ≤ k := by linarith [hU.2]
  have m : Measurable fun q => K2 k Q U (U - q) :=
    (K2_meas k Q).comp (measurable_const.prodMk (measurable_const.sub measurable_id))
  have iiK : ∀ p r, U - (1 + k / 2) ≤ p → p ≤ r → r ≤ U - (1 - k / 2) →
      IntervalIntegrable (fun q => K2 k Q U (U - q)) volume p r := fun p r hp pr hr =>
    ii_bdd (C := 16) m fun q hq => by
      rw [uIoc_of_le pr] at hq
      exact K2_bd k0 k1 Q0 hU ⟨by linarith [hq.2], by linarith [hq.1]⟩
  rcases le_total (U - (1 - k / 2)) Q with o | o
  · have l : (∫ q in (U - (1 + k / 2))..(U - (1 - k / 2)), K2 k Q U (U - q)) = 0 := by
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun q hq => ?_)
      rw [uIoc_of_le (by linarith)] at hq
      exact zero q (hq.2.trans o)
    have r : (∫ q in Q..k, S k Q U q) = 0 := by
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun q hq => ?_)
      rw [uIoc_of_le Q1] at hq
      unfold S
      rw [ite_eq_right (not_le.2 (o.trans_lt hq.1))]
    rw [l, r]
  · rw [← integral_add_adjacent_intervals (iiK _ Q le_rfl (by linarith) o)
      (iiK Q _ (by linarith) o le_rfl)]
    have l : (∫ q in (U - (1 + k / 2))..Q, K2 k Q U (U - q)) = 0 := by
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun q hq => ?_)
      rw [uIoc_of_le (by linarith)] at hq
      exact zero q hq.2
    have e2 : EqOn (fun q => K2 k Q U (U - q)) (S k Q U) (uIoc Q (U - (1 - k / 2))) := by
      intro q hq
      rw [uIoc_of_le o] at hq
      have q0 : q ≠ 0 := by linarith [hq.1]
      have := hq.1
      simp only [ku, S, ite_eq_left hq.2, max_eq_right (by linarith : 0 ≤ q - Q)]
      field_simp
    have e3 : EqOn (fun _ => (0 : ℝ)) (S k Q U) (uIoc (U - (1 - k / 2)) k) := by
      intro q hq
      rw [uIoc_of_le ua] at hq
      simp only [S, ite_eq_right (not_le.2 hq.1)]
    have j1 := (iiK Q _ (by linarith) o le_rfl).congr e2
    have j2 := (intervalIntegrable_const (c := (0 : ℝ)) (μ := volume)).congr e3
    rw [← integral_add_adjacent_intervals j1 j2, l,
      intervalIntegral.integral_congr_ae (ae_of_all _ fun q hq => e2 hq),
      ← intervalIntegral.integral_congr_ae (ae_of_all _ fun q hq => e3 hq)]
    simp

lemma S_int {k Q q : ℝ} (Q0 : 0 < Q) (hq : q ∈ Icc Q k) (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    (∫ U in (1 - k / 2)..(1 + k / 2), S k Q U q) = (1 - Q / q) * h k q := by
  have a1 : 1 - k / 2 ≤ 1 - k / 2 + q := by linarith [hq.1]
  have a2 : 1 - k / 2 + q ≤ 1 + k / 2 := by linarith [hq.2]
  have m : Measurable fun U => (1 - Q / q) * W k U (U - q) := by unfold W; fun_prop
  have e2 : EqOn (fun U => (1 - Q / q) * W k U (U - q)) (fun U => S k Q U q)
      (uIoc (1 - k / 2 + q) (1 + k / 2)) := by
    intro U hU
    rw [uIoc_of_le a2] at hU
    simp only [S, ite_eq_left (by linarith [hU.1] : q ≤ U - (1 - k / 2))]
  have e1 : ∀ᵐ U : ℝ, U ∈ uIoc (1 - k / 2) (1 - k / 2 + q) → S k Q U q = 0 := by
    filter_upwards [MeasureTheory.Measure.ae_ne volume (1 - k / 2 + q)] with U ne hU
    rw [uIoc_of_le a1] at hU
    have := lt_of_le_of_ne hU.2 ne
    simp only [S, ite_eq_right (not_le.2 (by linarith : U - (1 - k / 2) < q))]
  have i1 : IntervalIntegrable (fun U => S k Q U q) volume (1 - k / 2) (1 - k / 2 + q) :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (e1.mono fun U hU h => (hU h).symm))
  have i2 : IntervalIntegrable (fun U => S k Q U q) volume (1 - k / 2 + q) (1 + k / 2) := by
    refine IntervalIntegrable.congr e2 (ii_bdd (C := |1 - Q / q| * 16) m fun U hU => ?_)
    rw [uIoc_of_le a2] at hU
    have q0 : 0 < q := Q0.trans_le hq.1
    obtain ⟨w0, w1⟩ := W_bd (V := U - q) k0 k1 ⟨by linarith [hU.1], hU.2⟩
      ⟨by linarith [hU.1], by linarith [hU.2]⟩
    rw [abs_mul, abs_of_nonneg w0]
    exact mul_le_mul_of_nonneg_left w1 (abs_nonneg _)
  rw [← integral_add_adjacent_intervals i1 i2, intervalIntegral.integral_zero_ae e1,
    ← intervalIntegral.integral_congr_ae (ae_of_all _ fun U hU => e2 hU),
    intervalIntegral.integral_const_mul, zero_add]
  rfl

lemma S_meas (k Q : ℝ) : Measurable (S k Q).uncurry := by
  have a : Measurable fun p : ℝ × ℝ => (1 - Q / p.2) * W k p.1 (p.1 - p.2) := by
    unfold W; fun_prop
  exact Measurable.ite (measurableSet_le measurable_snd (measurable_fst.sub measurable_const)) a
    measurable_const

lemma S_bd {k Q U q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) (Qq : Q ≤ q)
    (hU : U ∈ Icc (1 - k / 2) (1 + k / 2)) : |S k Q U q| ≤ 16 := by
  have q0 : 0 < q := Q0.trans_le Qq
  unfold S
  split_ifs with c
  · obtain ⟨w0, w1⟩ := W_bd (V := U - q) k0 k1 hU ⟨by linarith, by linarith [hU.2]⟩
    have f0 : 0 ≤ 1 - Q / q := by
      rw [sub_nonneg, div_le_one q0]; exact Qq
    have f1 : 1 - Q / q ≤ 1 := by linarith [div_pos Q0 q0]
    rw [abs_of_nonneg (mul_nonneg f0 w0)]
    calc _ ≤ 1 * W k U (U - q) := mul_le_mul_of_nonneg_right f1 w0
      _ ≤ 16 := by linarith
  · simp

lemma K2_int {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) (Q1 : Q ≤ k) :
    (∫ U in (1 - k / 2)..(1 + k / 2), ∫ V in (1 - k / 2)..(1 + k / 2), K2 k Q U V)
      = ∫ q in Q..k, (1 - Q / q) * h k q := by
  have ab : 1 - k / 2 ≤ 1 + k / 2 := by linarith
  have e : (∫ U in (1 - k / 2)..(1 + k / 2), ∫ V in (1 - k / 2)..(1 + k / 2), K2 k Q U V)
      = ∫ U in (1 - k / 2)..(1 + k / 2), ∫ q in Q..k, S k Q U q := by
    refine intervalIntegral.integral_congr fun U hU => ?_
    rw [uIcc_of_le ab] at hU
    exact shear k0 k1 Q0 Q1 hU
  have sw := swap_bdd (F := S k Q) (a := 1 - k / 2) (b := 1 + k / 2) (c := Q) (d := k) (C := 16)
    (S_meas k Q) (fun U hU q hq => by
      rw [uIoc_of_le ab] at hU
      rw [uIoc_of_le Q1] at hq
      exact S_bd k0 k1 Q0 hq.1.le ⟨hU.1.le, hU.2⟩)
  rw [e, sw]
  refine intervalIntegral.integral_congr fun q hq => ?_
  rw [uIcc_of_le Q1] at hq
  exact S_int Q0 hq k0 k1

lemma F1_neg (k Q : ℝ) :
    (∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), F1 k Q (-x) (-x'))
      = ∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), F1 k Q x x' := by
  have i : ∀ x, (∫ x' in (-(k / 2))..(k / 2), F1 k Q (-x) (-x'))
      = ∫ x' in (-(k / 2))..(k / 2), F1 k Q (-x) x' := fun x => by
    have := intervalIntegral.integral_comp_neg (a := -(k / 2)) (b := k / 2)
      (fun x' => F1 k Q (-x) x')
    rwa [neg_neg] at this
  simp_rw [i]
  have := intervalIntegral.integral_comp_neg (a := -(k / 2)) (b := k / 2)
    (fun x => ∫ x' in (-(k / 2))..(k / 2), F1 k Q x x')
  rwa [neg_neg] at this

section
attribute [local irreducible] F1 kap

lemma F1n_meas (k Q : ℝ) : Measurable (Function.uncurry fun x x' => F1 k Q (-x) (-x')) := by
  have m : Measurable fun p : ℝ × ℝ => F1 k Q p.1 p.2 := F1_meas k Q
  exact m.comp (g := fun p : ℝ × ℝ => F1 k Q p.1 p.2) (f := fun p : ℝ × ℝ => (-p.1, -p.2))
    (by fun_prop)

lemma F1s_meas (k Q : ℝ) :
    Measurable (Function.uncurry fun x x' => F1 k Q x x' + F1 k Q (-x) (-x')) := by
  have m : Measurable fun p : ℝ × ℝ => F1 k Q p.1 p.2 := F1_meas k Q
  have m' : Measurable fun p : ℝ × ℝ => F1 k Q (-p.1) (-p.2) := F1n_meas k Q
  show Measurable fun p : ℝ × ℝ => F1 k Q p.1 p.2 + F1 k Q (-p.1) (-p.2)
  exact m.fun_add m'

lemma kapQ_meas (k Q : ℝ) : Measurable (Function.uncurry fun x x' => kap k x x' Q) := by
  have m : Measurable fun p : ℝ × ℝ × ℝ => kap k p.1 p.2.1 p.2.2 := kap_meas k
  exact m.comp (g := fun p : ℝ × ℝ × ℝ => kap k p.1 p.2.1 p.2.2)
    (f := fun p : ℝ × ℝ => (p.1, p.2, Q)) (by fun_prop)

lemma F1s_bd {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) (x x' : ℝ) :
    |F1 k Q x x' + F1 k Q (-x) (-x')| ≤ 2 :=
  (abs_add_le _ _).trans (by linarith [F1_bd k0 k1 Q0 x x', F1_bd k0 k1 Q0 (-x) (-x')])

lemma kap_bd (k Q x x' : ℝ) : |kap k x x' Q| ≤ 1 := by
  rw [abs_of_nonneg (kap_nonneg _ _ _ _)]; exact kap_le _ _ _ _

lemma kap_int {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) (Q1 : Q ≤ k) :
    (∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), kap k x x' Q)
      = k ^ 2 - 2 * ∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), F1 k Q x x' := by
  have cc : -(k / 2) ≤ k / 2 := by linarith
  have one := dcongr (F := fun x x' => kap k x x' Q + (F1 k Q x x' + F1 k Q (-x) (-x')))
    (H := fun _ _ => (1 : ℝ)) cc cc fun x hx x' hx' ne => kap_split k0 k1 hx hx' ne Q0 Q1
  have s1 := dadd (F := fun x x' => kap k x x' Q)
    (H := fun x x' => F1 k Q x x' + F1 k Q (-x) (-x')) (C := 1) (D := 2) cc cc
    (kapQ_meas k Q) (fun x _ x' _ => kap_bd k Q x x')
    (F1s_meas k Q) (fun x _ x' _ => F1s_bd k0 k1 Q0 x x')
  have s2 := dadd (F := fun x x' => F1 k Q x x') (H := fun x x' => F1 k Q (-x) (-x'))
    (C := 1) (D := 1) cc cc (F1_meas k Q) (fun x _ x' _ => F1_bd k0 k1 Q0 x x')
    (F1n_meas k Q) (fun x _ x' _ => F1_bd k0 k1 Q0 (-x) (-x'))
  have v : (∫ _x in (-(k / 2))..(k / 2), ∫ _x' in (-(k / 2))..(k / 2), (1 : ℝ)) = k ^ 2 := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  beta_reduce at one s1 s2
  rw [s1, s2, F1_neg, v] at one
  linarith

end

/-- For `0 < Q ≤ k ≤ 1/2` the double integral `TB` is one integral over `[Q, k]`. -/
theorem TB_low {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) (Q1 : Q ≤ k) :
    TB k Q = -(1 / 2) + 1 / (2 * k ^ 2) * ∫ q in Q..k, (1 - Q / q) * h k q := by
  unfold TB
  rw [kap_int k0 k1 Q0 Q1, F1_eq k0 k1 Q0, K2_int k0 k1 Q0 Q1]
  generalize (∫ q in Q..k, (1 - Q / q) * h k q) = I
  have kn := k0.ne'
  field_simp
  ring

/-- The range is not empty. -/
theorem nonvacuous : ∃ k Q : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < Q ∧ Q ≤ k :=
  ⟨1 / 2, 1 / 4, by norm_num, le_rfl, by norm_num, by norm_num⟩

end R6.E6.Red2

#print axioms R6.E6.Red2.TB_low