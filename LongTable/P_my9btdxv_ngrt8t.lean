import LongTable.P_my9bltuc_8gv3d1
import LongTable.P_my9ajakh_a34bgn

/-!
Exchange gradient, definitions and lemmas for the screened response built from a density `T` that equals the integral of
formulas (a), (b) of my980c68-cvzcb9 up to `y = (2-k)²` and satisfies three facts beyond it (the statement about its limit points is in the next file). Those three facts, and the reduction of the many-body
integral to `T`, are paper derivations and are not machine-checked.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R3.E3L.Ray R4.E4L.Density R4.E4L.Bound R4.E4L.Final

noncomputable section

set_option maxHeartbeats 800000

namespace R4.E4L.Setup

/-! ### The density, the response and two elementary integrals -/

/-- `q T'(q²)` for `q ≤ 2 - k`: formula (a) up to `k`, formula (b) beyond. -/
def qT (k q : ℝ) : ℝ := if q ≤ k then P k q else -(q * ell k / (4 * k))

/-- The integral of `T'` from `0`. -/
def Tin (k y : ℝ) : ℝ := ∫ q in (0 : ℝ)..√y, 2 * qT k q

/-- What is assumed of the density at one `k`. -/
structure Phys (T : ℝ → ℝ) (k B : ℝ) : Prop where
  inner : ∀ y ∈ Icc 0 ((2 - k) ^ 2), T y = Tin k y
  int : IntervalIntegrable T volume ((2 - k) ^ 2) ((2 + k) ^ 2)
  bd : ∀ y ∈ Icc ((2 - k) ^ 2) ((2 + k) ^ 2), |T y| ≤ B
  sum : (∫ y in (0 : ℝ)..(2 + k) ^ 2, T y) = -(2 * R3.E3L.SmallK.f (k / 2) ^ 2)
  first : (∫ y in (0 : ℝ)..(2 + k) ^ 2, T y / y) = R3.E3L.SmallK.I k

/-- The local term `I(0, m)` as a function of `w = m²`. -/
def I0 (w : ℝ) : ℝ := -1 + w / 4 * log (1 + 4 / w)

def K (T : ℝ → ℝ → ℝ) (k m : ℝ) : ℝ :=
  ((∫ y in (0 : ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2)) - I0 (m ^ 2)) / k ^ 2

def ind (y : ℝ) : ℝ := if y < 4 then y / 4 else 0

lemma ind_int (g : ℝ → ℝ) {Y : ℝ} (Y4 : 4 ≤ Y)
    (hg : IntervalIntegrable (fun y => y / 4 * g y) volume 0 4) :
    IntervalIntegrable (fun y => ind y * g y) volume 0 Y ∧
      (∫ y in (0 : ℝ)..Y, ind y * g y) = ∫ y in (0 : ℝ)..4, y / 4 * g y := by
  have e1 : ∀ᵐ y : ℝ, y ∈ uIoc (0 : ℝ) 4 → y / 4 * g y = ind y * g y := by
    filter_upwards [MeasureTheory.Measure.ae_ne volume (4 : ℝ)] with y y4 hy
    rw [uIoc_of_le (by norm_num)] at hy
    simp only [ind, ite_eq_left (lt_of_le_of_ne hy.2 y4)]
  have e2 : EqOn (fun _ : ℝ => (0 : ℝ)) (fun y => ind y * g y) (uIoc 4 Y) := by
    intro y hy
    rw [uIoc_of_le Y4] at hy
    simp only [ind, ite_eq_right (not_lt.2 hy.1.le), zero_mul]
  have i1 : IntervalIntegrable (fun y => ind y * g y) volume 0 4 :=
    hg.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 e1)
  have i2 : IntervalIntegrable (fun y => ind y * g y) volume 4 Y :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr e2
  refine ⟨i1.trans i2, ?_⟩
  rw [← integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_congr_ae e1,
    ← intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => e2 hy),
    intervalIntegral.integral_zero, add_zero]

lemma ind_screen {w Y : ℝ} (w0 : 0 < w) (Y4 : 4 ≤ Y) :
    IntervalIntegrable (fun y => ind y / (y + w)) volume 0 Y ∧
      (∫ y in (0 : ℝ)..Y, ind y / (y + w)) = -I0 w := by
  have ne : ∀ y ∈ uIcc (0 : ℝ) 4, y + w ≠ 0 := by
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    have := hy.1
    positivity
  have hg : IntervalIntegrable (fun y => y / 4 * (y + w)⁻¹) volume 0 4 :=
    ContinuousOn.intervalIntegrable ((continuousOn_id.div_const 4).mul
      ((continuousOn_id.add continuousOn_const).inv₀ ne))
  obtain ⟨a, b⟩ := ind_int (fun y => (y + w)⁻¹) Y4 hg
  simp only [div_eq_mul_inv (ind _)]
  refine ⟨a, ?_⟩
  rw [b]
  have der : ∀ y ∈ uIcc (0 : ℝ) 4, HasDerivAt (fun y => (y - w * log (y + w)) / 4)
      (y / 4 * (y + w)⁻¹) y := by
    intro y hy
    have h := ne y hy
    refine (((hasDerivAt_id y).sub ((((hasDerivAt_id y).add_const w).log h).const_mul w)).div_const
      4).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt der hg]
  have i : log (1 + 4 / w) = log (4 + w) - log w := by
    rw [← log_div (by positivity) w0.ne']
    congr 1
    field_simp
    ring
  unfold I0
  rw [i, zero_add]
  ring

lemma qT_int {k b : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (b0 : 0 ≤ b) :
    IntervalIntegrable (fun q => 2 * qT k q) volume 0 b := by
  have low : ∀ c, 0 ≤ c → c ≤ k → IntervalIntegrable (fun q => 2 * qT k q) volume 0 c := by
    intro c c0 ck
    refine (P_int k0 k1 c0 ck).congr fun q hq => ?_
    rw [uIoc_of_le c0] at hq
    simp only [qT, ite_eq_left (hq.2.trans ck)]
  rcases le_total b k with h | h
  · exact low b b0 h
  · refine (low k k0.le le_rfl).trans ?_
    have c : Continuous fun q : ℝ => 2 * -(q * ell k / (4 * k)) := by fun_prop
    refine (c.intervalIntegrable k b).congr fun q hq => ?_
    rw [uIoc_of_le h] at hq
    simp only [qT, ite_eq_right (not_le.2 hq.1)]

lemma Tin_low {k y : ℝ} (yk : √y ≤ k) : Tin k y = ∫ q in (0 : ℝ)..√y, 2 * P k q := by
  refine intervalIntegral.integral_congr fun q hq => ?_
  rw [uIcc_of_le (sqrt_nonneg y)] at hq
  simp only [qT, ite_eq_left (hq.2.trans yk)]

lemma Tin_high {k y : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (ky : k ^ 2 ≤ y) :
    Tin k y = (∫ q in (0 : ℝ)..k, 2 * P k q) - ell k / (4 * k) * (y - k ^ 2) := by
  have y0 : 0 ≤ y := (sq_nonneg k).trans ky
  have ks : k ≤ √y := le_sqrt_of_sq_le ky
  have i1 := qT_int k0 k1 k0.le
  have i2 : IntervalIntegrable (fun q => 2 * qT k q) volume k (√y) :=
    i1.symm.trans (qT_int k0 k1 (sqrt_nonneg y))
  unfold Tin
  rw [← integral_add_adjacent_intervals i1 i2]
  have a : (∫ q in (0 : ℝ)..k, 2 * qT k q) = ∫ q in (0 : ℝ)..k, 2 * P k q := by
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [uIcc_of_le k0.le] at hq
    simp only [qT, ite_eq_left hq.2]
  have b : (∫ q in k..√y, 2 * qT k q) = ∫ q in k..√y, (-(ell k / (2 * k))) * q := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun q hq => ?_)
    rw [uIoc_of_le ks] at hq
    simp only [qT, ite_eq_right (not_le.2 hq.1)]
    ring
  rw [a, b, intervalIntegral.integral_const_mul (-(ell k / (2 * k))), integral_id, sq_sqrt y0]
  ring

lemma f_bounds {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) :
    |2 - 2 * R3.E3L.SmallK.f (k / 2) ^ 2| ≤ k ^ 2 / 2 := by
  obtain ⟨e, le, e1, _, e3, e4⟩ := ell_e k0 k1
  have e0 : 0 ≤ e := le_trans (by positivity) e1
  set u := k ^ 2 with hu
  have u0 : 0 < u := by positivity
  have u1 : u ≤ 1 / 4 := by rw [hu]; nlinarith
  have fe : R3.E3L.SmallK.f (k / 2) = 1 + (e - u / 4 - u * e / 4) / 2 := by
    unfold R3.E3L.SmallK.f
    have i : log ((1 + k / 2) / (1 - k / 2)) = k * (1 + e) := by rw [← le, ← l_ell]; rfl
    rw [i, hu]
    have := k0.ne'
    field_simp
    ring
  have ue0 : 0 ≤ u * e := mul_nonneg u0.le e0
  have ue : u * e ≤ u * (1 / 40) := mul_le_mul_of_nonneg_left e4 u0.le
  set f := R3.E3L.SmallK.f (k / 2) with hf
  have hi : f ≤ 1 := by rw [fe]; linarith
  have lo : 1 - u / 8 ≤ f := by rw [fe]; linarith
  have f0 : 0 ≤ f := by linarith
  have i : 2 - 2 * f ^ 2 = 2 * ((1 - f) * (1 + f)) := by ring
  have a : (1 - f) * (1 + f) ≤ u / 8 * 2 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have b : 0 ≤ (1 - f) * (1 + f) := mul_nonneg (by linarith) (by linarith)
  rw [i, abs_of_nonneg (by linarith)]
  linarith

end R4.E4L.Setup

#print axioms R4.E4L.Setup.ind_screen
#print axioms R4.E4L.Setup.Tin_high
#print axioms R4.E4L.Setup.f_bounds