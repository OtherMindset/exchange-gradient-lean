import LongTable.P_myb3w44x_u879ap

/-!
Exchange gradient, file 5 of 6 (supporting): the first part of the response is `8π²k²` times the
integral of `TA` against `1/(y+m²)` (`first`). The height is integrated first; the pole at `s = 1`
in `TA` appears only after the two sides are combined. `TA`, `G`, `ell` are those of my9kugkb-f4911i.
-/

open intervalIntegral MeasureTheory Set Real Filter Topology
open scoped ENNReal
open R5.E5L.Sum (R G kap ell TA)

noncomputable section

set_option maxHeartbeats 800000

namespace R11.E11.Geo

/-- Reorder one half: height first. `D` is the region, `[lo σ, hi σ)` its section. -/
lemma half {k m c : ℝ} {D : ℝ → ℝ → Prop} [∀ z σ, Decidable (D z σ)] {lo hi : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hD : MeasurableSet {w : ℝ × ℝ | D w.1 w.2})
    (h1 : ∀ z s, z ∈ Ioi (0:ℝ) → s ∈ Ioi (0:ℝ) →
      jj k (z, s) = if D z (s + (z + c) ^ 2) then 1 / z else 0)
    (h2 : ∀ z σ, D z σ → 0 < z ∧ (z + c) ^ 2 < σ)
    (h3 : ∀ σ ∈ S, 0 < lo σ ∧ lo σ ≤ hi σ ∧ ∀ z, z ≠ lo σ → (D z σ ↔ z ∈ Ico (lo σ) (hi σ)))
    (h4 : ∀ σ, σ ∉ S → σ ≠ 1 → ∀ z, ¬ D z σ)
    (i : IntegrableOn (gg k m c) (Ioi 0 ×ˢ Ioi 0)) :
    ∫ w in Ioi 0 ×ˢ Ioi 0, gg k m c w
      = ∫ σ in S, (W k m σ - W k m 1) * (1 / lo σ - 1 / hi σ) := by
  set K : ℝ × ℝ → ℝ := fun w => if D w.1 w.2 then (W k m w.2 - W k m 1) / w.1 ^ 2 else 0 with hK
  have Km : Measurable K := Measurable.ite hD
    ((((W_meas k m).comp measurable_snd).sub_const _).div (by fun_prop)) measurable_const
  have Q : MeasurableSet (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have e : (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)).indicator (gg k m c) = fun w => K (w.1, w.2 + (w.1 + c) ^ 2) := by
    funext w
    by_cases hw : w ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
    · rw [indicator_of_mem hw]
      have z0 : w.1 ≠ 0 := ne_of_gt hw.1
      simp only [gg, hK]
      rw [show jj k w = _ from h1 w.1 w.2 hw.1 hw.2]
      by_cases d : D w.1 (w.2 + (w.1 + c) ^ 2)
      · rw [ite_eq_left d, ite_eq_left d]; field_simp
      · rw [ite_eq_right d, ite_eq_right d, zero_mul]
    · rw [indicator_of_notMem hw]
      simp only [hK]
      rw [ite_eq_right]
      intro d
      have := h2 _ _ d
      exact hw ⟨this.1, by simpa using this.2⟩
  obtain ⟨a, b⟩ := shear (φ := fun z => (z + c) ^ 2) (by fun_prop) Km
  rw [← integrable_indicator_iff Q, e] at i
  have Ki := a i
  rw [← MeasureTheory.integral_indicator Q, e, b, Measure.volume_eq_prod, integral_prod_symm _ Ki,
    ← MeasureTheory.integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1:ℝ)] with σ σ1
  by_cases hσ : σ ∈ S
  · rw [indicator_of_mem hσ]
    obtain ⟨l0, lh, iff_⟩ := h3 σ hσ
    have : (fun z => K (z, σ)) =ᵐ[volume] (Ico (lo σ) (hi σ)).indicator
        fun z => (W k m σ - W k m 1) * (1 / z ^ 2) := by
      filter_upwards [Measure.ae_ne volume (lo σ)] with z hz
      simp only [hK, iff_ z hz, indicator_apply]
      congr 1; ring
    rw [integral_congr_ae this, MeasureTheory.integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le lh, intervalIntegral.integral_const_mul, inv_sq l0 lh]
  · rw [indicator_of_notMem hσ]
    simp only [hK, h4 σ hσ σ1, ite_false, MeasureTheory.integral_zero]

/-- The part from `σ < 1`. -/
lemma half_minus {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2)
    (i : IntegrableOn (gg k m (-(k / 2))) (Ioi 0 ×ˢ Ioi 0)) :
    ∫ w in Ioi 0 ×ˢ Ioi 0, gg k m (-(k / 2)) w
      = ∫ s in (1 - k)..1, 2 * s * ((W k m (s ^ 2) - W k m 1)
          * (1 / ((1 - s ^ 2) / (2 * k)) - 1 / (k / 2 + s))) := by
  have h := half (k := k) (m := m) (c := -(k / 2))
    (D := fun z σ => 0 < z ∧ (z + -(k / 2)) ^ 2 < σ ∧ σ < 1 ∧ 1 ≤ σ + 2 * k * z)
    (lo := fun σ => (1 - σ) / (2 * k)) (hi := fun σ => k / 2 + √σ) (S := Ioo ((1 - k) ^ 2) (1 ^ 2))
    measurableSet_Ioo ?_ ?_ (fun z σ d => ⟨d.1, d.2.1⟩) ?_ ?_ i
  · rw [h, sq_sub (by linarith) (by linarith)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    rw [sqrt_sq (by linarith [hs.1])]
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt (f := fun w : ℝ × ℝ => (w.1 + -(k / 2)) ^ 2) (by fun_prop)
        measurable_snd).inter ((measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_le (g := fun w : ℝ × ℝ => w.2 + 2 * k * w.1) measurable_const (by fun_prop))))
  · intro z s hz hs
    have z0 : 0 < z := hz
    have s0 : 0 < s := hs
    have q : s + (z + k / 2) ^ 2 = s + (z - k / 2) ^ 2 + 2 * k * z := by ring
    have p : 0 < k * z := mul_pos k0 z0
    by_cases a : s + (z - k / 2) ^ 2 < 1 <;> by_cases b : s + (z + k / 2) ^ 2 < 1
    · rw [show jj k (z, s) = 0 by unfold jj; simp [a, b], ite_eq_right (by rintro ⟨_, _, _, h⟩; linarith)]
    · rw [show jj k (z, s) = 1 / z by unfold jj; simp [a, b], ite_eq_left ⟨z0, by linarith, by linarith, by linarith⟩]
    · exact absurd (show s + (z - k / 2) ^ 2 < 1 by nlinarith) a
    · rw [show jj k (z, s) = 0 by unfold jj; simp [a, b], ite_eq_right (by rintro ⟨_, _, h, _⟩; exact a (by linarith))]
  · intro σ hσ
    have h1 : (1 - k) ^ 2 < σ := hσ.1
    have h2 : σ < 1 := by simpa using hσ.2
    have σ0 : 0 < σ := lt_of_le_of_lt (sq_nonneg _) h1
    have s1 : 1 - k < √σ := lt_sqrt_of_sq_lt h1
    have s2 := sq_sqrt σ0.le
    have s3 : √σ < 1 := by rw [sqrt_lt' one_pos]; linarith
    refine ⟨div_pos (by linarith) (by linarith), ?_, fun z hz => ?_⟩
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · rw [mem_Ico, div_le_iff₀ (by linarith)]
      constructor
      · rintro ⟨_, a, _, b⟩
        have := (abs_lt.1 ((lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; exact a))).2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨a, b⟩
        have z0 : 0 < z := by
          by_contra h; nlinarith [mul_nonneg k0.le (neg_nonneg.2 (not_lt.1 h))]
        have l : k / 2 - √σ < z := by
          by_contra h
          nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) k0.le]
        refine ⟨z0, ?_, h2, by linarith⟩
        rw [← sq_abs, ← lt_sqrt (abs_nonneg _), abs_lt]; exact ⟨by linarith, by linarith⟩
  · rintro σ hσ - z ⟨z0, a, b, c⟩
    have σ0 : 0 < σ := lt_of_le_of_lt (sq_nonneg _) a
    have s2 := sq_sqrt σ0.le
    have := (abs_lt.1 ((lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; exact a))).2
    have s0 := sqrt_nonneg σ
    refine hσ ⟨?_, by simpa using b⟩
    have : 1 - k < √σ := by nlinarith
    nlinarith

/-- The part from `σ > 1`. -/
lemma half_plus {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2)
    (i : IntegrableOn (gg k m (k / 2)) (Ioi 0 ×ˢ Ioi 0)) :
    ∫ w in Ioi 0 ×ˢ Ioi 0, gg k m (k / 2) w
      = ∫ s in (1:ℝ)..(1 + k), 2 * s * ((W k m (s ^ 2) - W k m 1)
          * (1 / ((s ^ 2 - 1) / (2 * k)) - 1 / (s - k / 2))) := by
  have h := half (k := k) (m := m) (c := k / 2)
    (D := fun z σ => 0 < z ∧ (z + k / 2) ^ 2 < σ ∧ 1 ≤ σ ∧ σ < 1 + 2 * k * z)
    (lo := fun σ => (σ - 1) / (2 * k)) (hi := fun σ => √σ - k / 2) (S := Ioo (1 ^ 2) ((1 + k) ^ 2))
    measurableSet_Ioo ?_ ?_ (fun z σ d => ⟨d.1, d.2.1⟩) ?_ ?_ i
  · rw [h, sq_sub (by linarith) (by linarith)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    rw [sqrt_sq (by linarith [hs.1])]
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt (f := fun w : ℝ × ℝ => (w.1 + k / 2) ^ 2) (by fun_prop)
        measurable_snd).inter ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_lt (g := fun w : ℝ × ℝ => 1 + 2 * k * w.1) measurable_snd (by fun_prop))))
  · intro z s hz hs
    have z0 : 0 < z := hz
    have s0 : 0 < s := hs
    have q : s + (z + k / 2) ^ 2 = s + (z - k / 2) ^ 2 + 2 * k * z := by ring
    have p : 0 < k * z := mul_pos k0 z0
    by_cases a : s + (z - k / 2) ^ 2 < 1 <;> by_cases b : s + (z + k / 2) ^ 2 < 1
    · rw [show jj k (z, s) = 0 by unfold jj; simp [a, b], ite_eq_right (by rintro ⟨_, _, h, _⟩; linarith)]
    · rw [show jj k (z, s) = 1 / z by unfold jj; simp [a, b], ite_eq_left ⟨z0, by linarith, not_lt.1 b, by linarith⟩]
    · exact absurd (show s + (z - k / 2) ^ 2 < 1 by nlinarith) a
    · rw [show jj k (z, s) = 0 by unfold jj; simp [a, b], ite_eq_right (by rintro ⟨_, _, _, h⟩; exact a (by linarith))]
  · intro σ hσ
    have h1 : 1 < σ := by simpa using hσ.1
    have h2 : σ < (1 + k) ^ 2 := hσ.2
    have σ0 : 0 < σ := by linarith
    have s1 : √σ < 1 + k := by rw [sqrt_lt' (by linarith)]; exact h2
    have s2 := sq_sqrt σ0.le
    have s3 : 1 < √σ := lt_sqrt_of_sq_lt (by linarith)
    refine ⟨div_pos (by linarith) (by linarith), ?_, fun z hz => ?_⟩
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · have hz' : (σ - 1) / (2 * k) ≠ z := Ne.symm hz
      have e : (σ - 1) / (2 * k) ≤ z ↔ (σ - 1) / (2 * k) < z :=
        ⟨fun h => lt_of_le_of_ne h hz', le_of_lt⟩
      rw [mem_Ico, e, div_lt_iff₀ (by linarith)]
      constructor
      · rintro ⟨_, a, _, b⟩
        have := (abs_lt.1 ((lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; exact a))).2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨a, b⟩
        have z0 : 0 < z := by
          by_contra h; nlinarith [mul_nonneg k0.le (neg_nonneg.2 (not_lt.1 h))]
        refine ⟨z0, ?_, h1.le, by linarith⟩
        rw [← sq_abs, ← lt_sqrt (abs_nonneg _), abs_lt]; exact ⟨by linarith, by linarith⟩
  · rintro σ hσ σ1 z ⟨z0, a, b, c⟩
    have σ0 : 0 < σ := lt_of_le_of_lt (sq_nonneg _) a
    have s2 := sq_sqrt σ0.le
    have := (abs_lt.1 ((lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; exact a))).2
    have s0 := sqrt_nonneg σ
    refine hσ ⟨by simpa using lt_of_le_of_ne b (Ne.symm σ1), ?_⟩
    have : √σ < 1 + k := by nlinarith
    nlinarith

/-- The linear functional of which `k² TA` is the value at `G(·,Q)`. -/
def Lam (k : ℝ) (H : ℝ → ℝ) : ℝ := k * ell k * H 1
    + (∫ s in (1 - k)..(1 + k), 2 * k * (H s - H 1) / (1 - s ^ 2))
    - (∫ s in (1 - k)..(1:ℝ), H s / (s + k / 2)) + ∫ s in (1:ℝ)..(1 + k), H s / (s - k / 2)

lemma TA_Lam (k Q : ℝ) : TA k Q = 1 / k ^ 2 * Lam k (fun s => G s Q) := rfl

/-- The two halves together. -/
lemma halves {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    (∫ s in (1 - k)..1, 2 * s * ((W k m (s ^ 2) - W k m 1)
          * (1 / ((1 - s ^ 2) / (2 * k)) - 1 / (k / 2 + s))))
      - (∫ s in (1:ℝ)..(1 + k), 2 * s * ((W k m (s ^ 2) - W k m 1)
          * (1 / ((s ^ 2 - 1) / (2 * k)) - 1 / (s - k / 2)))) = 2 * Lam k (hh k m) := by
  obtain ⟨l1, l2, l3⟩ := logs k0 k1
  set H := hh k m with hH
  have Hm : Measurable H := hh_meas k m
  set M := 2 * π * (1 / 4) / m ^ 2 * 7
  have H1 : ∀ s, |H s| ≤ M := fun s => by
    rw [abs_of_nonneg (hh_nonneg m0 s)]; exact hh_le k0 k1 m0 s
  have M0 : 0 ≤ M := (abs_nonneg _).trans (H1 0)
  set L := 56 * π / m ^ 2
  have pp := pi_pos
  have L0 : 0 ≤ L := by positivity
  set q : ℝ → ℝ := fun s => 2 * k * (H s - H 1) / (1 - s ^ 2) with hq
  have qi : ∀ a b, 1 - k ≤ a → a ≤ b → b ≤ 1 + k → IntervalIntegrable q volume a b := by
    intro a b ha ab hb
    refine R5.E5L.Sum.ii_bdd (C := 2 * k * L)
      (((Hm.sub_const _).const_mul _).div (by fun_prop)) fun s hs => ?_
    rw [uIoc_of_le ab] at hs
    have l := hh_lip (s := s) (t := 1) k0 k1 m0 (by linarith [hs.1]) (by linarith [hs.2])
      (by norm_num) (by norm_num)
    rcases eq_or_ne s 1 with e | e
    · subst e; simp only [hq]; norm_num; positivity
    have p : 0 < |s - 1| := abs_pos.2 (sub_ne_zero.2 e)
    have d : |1 - s ^ 2| = |s - 1| * (1 + s) := by
      rw [show 1 - s ^ 2 = -((s - 1) * (1 + s)) by ring, abs_neg, abs_mul,
        abs_of_pos (by linarith [hs.1] : 0 < 1 + s)]
    have s1 : 0 < s := by linarith [hs.1]
    simp only [hq]
    rw [abs_div, d, div_le_iff₀ (mul_pos p (by linarith)), abs_mul, abs_of_pos (by linarith : 0 < 2 * k)]
    calc _ ≤ 2 * k * (L * |s - 1|) := mul_le_mul_of_nonneg_left l (by linarith)
      _ ≤ 2 * k * (L * |s - 1|) * (1 + s) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring
  have hi : ∀ a b c, a ≤ b → 1 / 4 ≤ a + c → IntervalIntegrable (fun s => H s / (s + c)) volume a b := by
    intro a b c ab ac
    refine R5.E5L.Sum.ii_bdd (C := M / (1 / 4)) (Hm.div (by fun_prop)) fun s hs => ?_
    rw [uIoc_of_le ab] at hs
    have p : 1 / 4 ≤ s + c := by linarith [hs.1]
    rw [abs_div, abs_of_pos (by linarith : 0 < s + c)]
    exact div_le_div₀ M0 (H1 s) (by norm_num) p
  have W1 : W k m 1 = H 1 := by unfold W; rw [sqrt_one, div_one]
  have Ws : ∀ s, 0 < s → W k m (s ^ 2) = H s / s := fun s hs => by
    unfold W; rw [sqrt_sq hs.le]
  have im : (∫ s in (1 - k)..1, 2 * s * ((W k m (s ^ 2) - W k m 1)
          * (1 / ((1 - s ^ 2) / (2 * k)) - 1 / (k / 2 + s))))
      = 2 * (∫ s in (1 - k)..1, q s) - 2 * (∫ s in (1 - k)..1, H s / (s + k / 2)) + 2 * H 1 * k
        + 4 * k * H 1 * (∫ s in (1 - k)..1, (s + 1)⁻¹) - k * H 1 * ell k := by
    have a1 := (qi (1 - k) 1 le_rfl (by linarith) (by linarith)).const_mul 2
    have a2 := (hi (1 - k) 1 (k / 2) (by linarith) (by linarith)).const_mul 2
    have a3 : IntervalIntegrable (fun _ : ℝ => 2 * H 1) volume (1 - k) 1 := intervalIntegrable_const
    have a4 := (ii_inv (a := 1 - k) (b := 1) (c := 1) (by linarith) (by linarith)).const_mul
      (4 * k * H 1)
    have a5 := (ii_inv (a := 1 - k) (b := 1) (c := k / 2) (by linarith) (by linarith)).const_mul
      (k * H 1)
    rw [← l1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul (4 * k * H 1),
      ← intervalIntegral.integral_const_mul (k * H 1),
      show 2 * H 1 * k = ∫ _s in (1 - k)..1, 2 * H 1 by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring,
      ← intervalIntegral.integral_sub a1 a2, ← intervalIntegral.integral_add (a1.sub a2) a3,
      ← intervalIntegral.integral_add ((a1.sub a2).add a3) a4,
      ← intervalIntegral.integral_sub (((a1.sub a2).add a3).add a4) a5]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s s1 hs
    rw [uIoc_of_le (by linarith)] at hs
    have s0 : 0 < s := by linarith [hs.1]
    rw [Ws s s0, W1]
    have n1 : 1 - s ≠ 0 := sub_ne_zero.2 s1.symm
    have n2 : s + 1 ≠ 0 := by linarith
    have n3 : k / 2 + s ≠ 0 := by linarith
    have n4 : k + 2 * s ≠ 0 := by linarith
    simp only [hq]
    rw [show 1 - s ^ 2 = (1 - s) * (s + 1) by ring, add_comm s (k / 2),
      show k / 2 + s = (k + 2 * s) / 2 by ring]
    field_simp
    ring
  have ip : (∫ s in (1:ℝ)..(1 + k), 2 * s * ((W k m (s ^ 2) - W k m 1)
          * (1 / ((s ^ 2 - 1) / (2 * k)) - 1 / (s - k / 2))))
      = -2 * (∫ s in (1:ℝ)..(1 + k), q s) - 2 * (∫ s in (1:ℝ)..(1 + k), H s / (s - k / 2))
        + 2 * H 1 * k - 4 * k * H 1 * (∫ s in (1:ℝ)..(1 + k), (s + 1)⁻¹) + k * H 1 * ell k := by
    have a1 := (qi 1 (1 + k) (by linarith) (by linarith) le_rfl).const_mul (-2)
    have a2 := (hi 1 (1 + k) (-(k / 2)) (by linarith) (by linarith)).const_mul 2
    have a3 : IntervalIntegrable (fun _ : ℝ => 2 * H 1) volume 1 (1 + k) := intervalIntegrable_const
    have a4 := (ii_inv (a := 1) (b := 1 + k) (c := 1) (by linarith) (by linarith)).const_mul
      (4 * k * H 1)
    have a5 := (ii_inv (a := 1) (b := 1 + k) (c := -(k / 2)) (by linarith) (by linarith)).const_mul
      (k * H 1)
    simp only [← sub_eq_add_neg] at a2 a5
    rw [← l2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul (4 * k * H 1),
      ← intervalIntegral.integral_const_mul (k * H 1),
      show 2 * H 1 * k = ∫ _s in (1:ℝ)..(1 + k), 2 * H 1 by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring,
      ← intervalIntegral.integral_sub a1 a2, ← intervalIntegral.integral_add (a1.sub a2) a3,
      ← intervalIntegral.integral_sub ((a1.sub a2).add a3) a4,
      ← intervalIntegral.integral_add (((a1.sub a2).add a3).sub a4) a5]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s s1 hs
    rw [uIoc_of_le (by linarith)] at hs
    have s0 : 0 < s := by linarith [hs.1]
    rw [Ws s s0, W1]
    have n1 : 1 - s ≠ 0 := sub_ne_zero.2 s1.symm
    have n2 : s + 1 ≠ 0 := by linarith
    have n4 : 2 * s - k ≠ 0 := by linarith [hs.1]
    simp only [hq]
    rw [show 1 - s ^ 2 = (1 - s) * (s + 1) by ring, show s ^ 2 - 1 = -((1 - s) * (s + 1)) by ring,
      show s - k / 2 = (2 * s - k) / 2 by ring]
    field_simp
    ring
  have s1 := integral_add_adjacent_intervals (qi (1 - k) 1 le_rfl (by linarith) (by linarith))
    (qi 1 (1 + k) (by linarith) (by linarith) le_rfl)
  have s2 := integral_add_adjacent_intervals
    (ii_inv (a := 1 - k) (b := 1) (c := 1) (by linarith) (by linarith))
    (ii_inv (a := 1) (b := 1 + k) (c := 1) (by linarith) (by linarith))
  rw [l3] at s2
  rw [im, ip]
  unfold Lam
  rw [← s1]
  linear_combination 4 * k * H 1 * s2

/-- `Lam` commutes with the integral over the squared distance. -/
lemma Lam_hh {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    Lam k (hh k m) = 2 * π * k ^ 2 * ∫ y in (0:ℝ)..(2 + k) ^ 2, TA k (√y) / (y + m ^ 2) := by
  have Gm : Measurable fun w : ℝ × ℝ => G w.1 (√w.2) :=
    R5.E5L.Sum.G_cont.measurable.comp (by fun_prop : Measurable fun w : ℝ × ℝ => (w.1, √w.2))
  have G1m : Measurable fun w : ℝ × ℝ => G 1 (√w.2) :=
    R5.E5L.Sum.G_cont.measurable.comp (by fun_prop : Measurable fun w : ℝ × ℝ => ((1:ℝ), √w.2))
  have gi : ∀ s, IntervalIntegrable (fun y => G s (√y) / (y + m ^ 2)) volume 0 ((2 + k) ^ 2) := by
    intro s
    have h := (hh_int (k := k) m0 s).const_mul (1 / (2 * π))
    refine h.congr (fun y _ => ?_)
    have := pi_pos
    field_simp
  have hv : ∀ s, hh k m s = 2 * π * ∫ y in (0:ℝ)..(2 + k) ^ 2, G s (√y) / (y + m ^ 2) := by
    intro s
    unfold hh
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ => by ring
  obtain ⟨a1, b1⟩ := sw (k := k) (a := 1 - k) (b := 1 + k) (C := 4) m0 (by linarith)
    (M := fun s y => 2 * k * (G s (√y) - G 1 (√y)) / (1 - s ^ 2))
    (((Gm.sub G1m).const_mul _).div (by fun_prop)) (by norm_num) (fun s hs y hy =>
      R5.E5L.Sum.mid_bd k0 k1 (sqrt_nonneg y) (sqrt_le_five k0 k1 hy.2) hs.1.le hs.2)
  have side : ∀ c s y : ℝ, 1 / 4 ≤ s + c → |G s (√y) / (s + c)| ≤ 1 := by
    intro c s y h
    rw [abs_of_nonneg (div_nonneg (R5.E5L.Sum.G_nonneg _ _) (by linarith)), div_le_one (by linarith)]
    exact (R5.E5L.Sum.G_le _ _).trans h
  obtain ⟨a2, b2⟩ := sw (k := k) (a := 1 - k) (b := 1) (C := 1) m0 (by linarith)
    (M := fun s y => G s (√y) / (s + k / 2)) (Gm.div (by fun_prop)) (by norm_num)
    (fun s hs y _ => side _ s y (by linarith [hs.1]))
  obtain ⟨a3, b3⟩ := sw (k := k) (a := 1) (b := 1 + k) (C := 1) m0 (by linarith)
    (M := fun s y => G s (√y) / (s - k / 2)) (Gm.div (by fun_prop)) (by norm_num)
    (fun s hs y _ => by
      have := side (-(k / 2)) s y (by linarith [hs.1]); rwa [← sub_eq_add_neg] at this)
  have c1 : (∫ s in (1 - k)..(1 + k), 2 * k * (hh k m s - hh k m 1) / (1 - s ^ 2))
      = 2 * π * ∫ s in (1 - k)..(1 + k), ∫ y in (0:ℝ)..(2 + k) ^ 2,
          2 * k * (G s (√y) - G 1 (√y)) / (1 - s ^ 2) / (y + m ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hv s, hv 1, ← mul_sub, ← intervalIntegral.integral_sub (gi s) (gi 1),
      show 2 * k * (2 * π * ∫ y in (0:ℝ)..(2 + k) ^ 2, (G s (√y) / (y + m ^ 2)
        - G 1 (√y) / (y + m ^ 2))) / (1 - s ^ 2) = 2 * π * (2 * k / (1 - s ^ 2)
        * ∫ y in (0:ℝ)..(2 + k) ^ 2, (G s (√y) / (y + m ^ 2) - G 1 (√y) / (y + m ^ 2))) by ring,
      ← intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr fun y _ => by ring
  have c2 : ∀ a b c : ℝ, (∫ s in a..b, hh k m s / (s + c))
      = 2 * π * ∫ s in a..b, ∫ y in (0:ℝ)..(2 + k) ^ 2, G s (√y) / (s + c) / (y + m ^ 2) := by
    intro a b c
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hv s, mul_div_assoc, ← intervalIntegral.integral_div]
    congr 1
    exact intervalIntegral.integral_congr fun y _ => by ring
  have c3 := c2 1 (1 + k) (-(k / 2))
  simp only [← sub_eq_add_neg] at c3
  have tot : (∫ y in (0:ℝ)..(2 + k) ^ 2, TA k (√y) / (y + m ^ 2))
      = 1 / k ^ 2 * (k * ell k * (∫ y in (0:ℝ)..(2 + k) ^ 2, G 1 (√y) / (y + m ^ 2))
        + (∫ y in (0:ℝ)..(2 + k) ^ 2, (∫ s in (1 - k)..(1 + k),
            2 * k * (G s (√y) - G 1 (√y)) / (1 - s ^ 2)) / (y + m ^ 2))
        - (∫ y in (0:ℝ)..(2 + k) ^ 2, (∫ s in (1 - k)..1, G s (√y) / (s + k / 2)) / (y + m ^ 2))
        + ∫ y in (0:ℝ)..(2 + k) ^ 2,
            (∫ s in (1:ℝ)..(1 + k), G s (√y) / (s - k / 2)) / (y + m ^ 2)) := by
    have b0 := (gi 1).const_mul (k * ell k)
    rw [← intervalIntegral.integral_const_mul (k * ell k), ← intervalIntegral.integral_add b0 b1,
      ← intervalIntegral.integral_sub (b0.add b1) b2,
      ← intervalIntegral.integral_add ((b0.add b1).sub b2) b3,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [TA]
    ring
  have kn := k0.ne'
  rw [tot]
  unfold Lam
  rw [c1, c2 (1 - k) 1 (k / 2), c3, hv 1, a1, a2, a3]
  field_simp

/-- **The first part of the response is the integral of `TA`.** -/
theorem first {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    ∫ q, J k q * (Fk k m q / q.2)
      = 8 * π ^ 2 * k ^ 2 * ∫ y in (0:ℝ)..(2 + k) ^ 2, TA k (√y) / (y + m ^ 2) := by
  obtain ⟨i1, i2⟩ := gg_int k0 k1 m0
  have res : ∀ {f : ℝ × ℝ → ℝ}, Integrable f μ₂ → IntegrableOn f (Ioi 0 ×ˢ Ioi 0) := by
    intro f hf
    have := hf.integrableOn (s := Ioi (0:ℝ) ×ˢ univ)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict,
      ← Measure.volume_eq_prod] at this
  rw [first_split k0 k1 m0, half_minus k0 k1 (res i1), half_plus k0 k1 (res i2), halves k0 k1 m0,
    Lam_hh k0 k1 m0]
  ring

def E1 (k m : ℝ) (q : (ℝ × ℝ) × ℝ) : ℝ := J k q * (Fk k m q / q.2)

lemma Fk_meas (k m : ℝ) : Measurable (Fk k m) := by
  have : Measurable fun w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => fk k w.2 * vv m w.1 w.2 :=
    ((fk_meas k).comp measurable_snd).mul (vv_meas m)
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ((ℝ × ℝ) × ℝ)))
    this.stronglyMeasurable).measurable

lemma E1_int {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) : Integrable (E1 k m) := by
  obtain ⟨C, C0, hC⟩ := W_bd k0 k1 m0
  refine ((J_int k0 k1).const_mul (C + C)).mono'
    ((J_meas k).mul ((Fk_meas k m).div measurable_snd)).aestronglyMeasurable ?_
  filter_upwards [Fk_ae k0 k1 m0, ae_off] with q h1 h2
  unfold E1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (J_nonneg k0 q), mul_comm]
  by_cases j : J k q = 0
  · rw [j, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (J_nonneg k0 q)
  obtain ⟨a, b⟩ := hC (Ps q).1 (Ps q).2 h2 j
  rw [h1 j]
  calc _ = |(W k m ((Ps q).2 + ((Ps q).1 - k / 2) ^ 2) - W k m 1) / (Ps q).1
        - (W k m ((Ps q).2 + ((Ps q).1 + k / 2) ^ 2) - W k m 1) / (Ps q).1| := by
        rw [← sub_div]; congr 2; ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add a b)

theorem first_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m :=
  ⟨1 / 2, 1, by norm_num, le_rfl, one_pos⟩

end R11.E11.Geo

#print axioms R11.E11.Geo.first