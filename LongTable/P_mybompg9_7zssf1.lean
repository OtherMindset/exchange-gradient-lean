import LongTable.P_myb5s3yr_d15v2m
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
Exchange gradient, Y16A file 1 of 3 (supporting). Estimates for the bare Coulomb interaction in the box that
do not depend on the size of the box. `g m q y` is bare minus screened interaction, `0` at `q = y`.
`g_refl`: the reflection bound that controls `1/q_z`. `pair_bd`: Young's inequality with a factor `m^(1/4)`.
`sum_J`, `sum_N`: the two lattice sums it leaves (`J^(7/4)`, `|q - y|^(-21/8)`) are bounded uniformly.
-/
noncomputable section
open MeasureTheory Set Filter Topology Real
set_option maxHeartbeats 800000

namespace R16.Y16A.Unif
open R11.E11.Final (P Ig)
open R11.E11.Geo (J vv dist2 fk)
open R12.E12C.Box (Z Big pt)
open R12.E12C.Limit

/-! ### The difference of the bare and the screened kernel -/
/-- Bare minus screened interaction as a function of the squared distance. -/
def gd (m D : ℝ) : ℝ := 1 / D - 1 / (D + m ^ 2)
lemma gd_eq {D : ℝ} (m : ℝ) (h : 0 < D) : gd m D = 1 / D * (m ^ 2 / (D + m ^ 2)) := by
  unfold gd
  have : D + m ^ 2 ≠ 0 := by positivity
  field_simp; ring
lemma gd_nn {D : ℝ} (m : ℝ) (h : 0 < D) : 0 ≤ gd m D := by rw [gd_eq m h]; positivity
lemma refl_bd {D D' z z' : ℝ} (m : ℝ) (h0 : 0 < D) (h : D ≤ D') (e : D' - D = 4 * (|z| * |z'|))
    (s : z' ^ 2 ≤ D') : |z'| * |gd m D - gd m D'| ≤ 8 * |z| * gd m D := by
  have h1 : 0 < D' := h0.trans_le h
  have g0 := gd_nn m h0
  have m2 := sq_nonneg m
  have id : gd m D - gd m D' = gd m D * ((D' - D) / D') * ((D' + D + m ^ 2) / (D' + m ^ 2)) := by
    rw [gd_eq m h0, gd_eq m h1]
    have : D + m ^ 2 ≠ 0 := by positivity
    have : D' + m ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have r : (D' + D + m ^ 2) / (D' + m ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have r0 : 0 ≤ (D' + D + m ^ 2) / (D' + m ^ 2) := by positivity
  have t0 : 0 ≤ (D' - D) / D' := div_nonneg (by linarith) h1.le
  have t : |z'| * ((D' - D) / D') ≤ 4 * |z| := by
    rw [mul_div_assoc', div_le_iff₀ h1, e]
    have : |z'| * |z'| ≤ D' := by rw [abs_mul_abs_self]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg z)]
  rw [id, abs_of_nonneg (mul_nonneg (mul_nonneg g0 t0) r0)]
  calc _ = gd m D * ((|z'| * ((D' - D) / D')) * ((D' + D + m ^ 2) / (D' + m ^ 2))) := by ring
    _ ≤ gd m D * (4 * |z| * 2) := mul_le_mul_of_nonneg_left (mul_le_mul t r r0 (by positivity)) g0
    _ = _ := by ring

/-- The same as a function of two points, `0` when they coincide. -/
def g (m : ℝ) (q y : P) : ℝ := if q = y then 0 else gd m (dist2 y q)
lemma dist2_norm (q y : P) : ‖q - y‖ ^ 2 ≤ dist2 y q := by
  have a : ∀ {x S : ℝ}, x ^ 2 ≤ S → |x| ≤ √S := fun h => abs_le_sqrt h
  have n : ‖q - y‖ ≤ √(dist2 y q) := by
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le (max_le ?_ ?_) ?_ <;> rw [Real.norm_eq_abs] <;> refine a ?_ <;> unfold dist2 <;>
      simp only [Prod.fst_sub, Prod.snd_sub] <;>
      nlinarith [sq_nonneg (y.1.1 - q.1.1), sq_nonneg (y.1.2 - q.1.2), sq_nonneg (y.2 - q.2)]
  have d : 0 ≤ dist2 y q := by unfold dist2; positivity
  calc _ ≤ √(dist2 y q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n 2
    _ = _ := sq_sqrt d
lemma dist2_pos {q y : P} (h : q ≠ y) : 0 < dist2 y q :=
  (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 h)) 2).trans_le (dist2_norm q y)
lemma g_nn (m : ℝ) (q y : P) : 0 ≤ g m q y := by
  unfold g; split_ifs with h
  · rfl
  · exact gd_nn m (dist2_pos h)
lemma g_refl (m : ℝ) {q : P} (y : P) (hq : q.2 ≠ 0) :
    |y.2 * (g m q y - g m q (Rf y))| ≤ 8 * |q.2| * (g m q y + g m q (Rf y)) := by
  have p1 := g_nn m q y
  have p2 := g_nn m q (Rf y)
  have q0 := abs_pos.2 hq
  rw [abs_mul]
  have dd : dist2 (Rf y) q - dist2 y q = 4 * (q.2 * y.2) := by unfold dist2 Rf; ring
  by_cases h1 : q = y
  · have : g m q y = 0 := by unfold g; exact ite_eq_left h1
    rw [this, zero_sub, abs_neg, abs_of_nonneg p2, ← h1, zero_add]
    have : 0 ≤ g m q (Rf q) := g_nn m q _
    nlinarith
  by_cases h2 : q = Rf y
  · have : g m q (Rf y) = 0 := by unfold g; exact ite_eq_left h2
    have e : |y.2| = |q.2| := by rw [h2]; unfold Rf; simp
    rw [this, sub_zero, abs_of_nonneg p1, e, add_zero]
    nlinarith
  have d1 := dist2_pos h1
  have d2 := dist2_pos h2
  have e1 : g m q y = gd m (dist2 y q) := ite_eq_right h1
  have e2 : g m q (Rf y) = gd m (dist2 (Rf y) q) := ite_eq_right h2
  have s1 : (y.2 - q.2) ^ 2 ≤ dist2 y q := by
    unfold dist2; nlinarith [sq_nonneg (y.1.1 - q.1.1), sq_nonneg (y.1.2 - q.1.2)]
  have s2 : (y.2 + q.2) ^ 2 ≤ dist2 (Rf y) q := by
    unfold dist2 Rf; nlinarith [sq_nonneg (y.1.1 - q.1.1), sq_nonneg (y.1.2 - q.1.2)]
  rw [e1] at p1 ⊢
  rw [e2] at p2 ⊢
  rcases le_total 0 (q.2 * y.2) with s | s
  · have := refl_bd (D := dist2 y q) (D' := dist2 (Rf y) q) (z := q.2) (z' := y.2) m d1 (by linarith) (by rw [dd, ← abs_mul, abs_of_nonneg s])
      (by nlinarith [sq_nonneg q.2])
    nlinarith
  · have := refl_bd (D := dist2 (Rf y) q) (D' := dist2 y q) (z := q.2) (z' := y.2) m d2 (by linarith)
      (by rw [← abs_mul, abs_of_nonpos s]; linarith) (by nlinarith [sq_nonneg q.2])
    rw [abs_sub_comm]; nlinarith

/-! ### Three-term Young inequality -/
lemma young {A B G : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ G) : A * B * G ≤
    A ^ (7/4 : ℝ) * G ^ (7/6 : ℝ) + B ^ (7/4 : ℝ) * G ^ (7/6 : ℝ) + A ^ (7/4 : ℝ) * B ^ (7/4 : ℝ) := by
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := 3/7) (w₂ := 3/7) (w₃ := 1/7)
    (p₁ := A ^ (7/4 : ℝ) * G ^ (7/6 : ℝ)) (p₂ := B ^ (7/4 : ℝ) * G ^ (7/6 : ℝ)) (p₃ := A ^ (7/4 : ℝ) * B ^ (7/4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) (by positivity) (by norm_num)
  have e : (A ^ (7/4 : ℝ) * G ^ (7/6 : ℝ)) ^ (3/7 : ℝ) * (B ^ (7/4 : ℝ) * G ^ (7/6 : ℝ)) ^ (3/7 : ℝ)
      * (A ^ (7/4 : ℝ) * B ^ (7/4 : ℝ)) ^ (1/7 : ℝ) = A * B * G := by
    rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
      mul_rpow (by positivity) (by positivity)]
    simp only [← rpow_mul a, ← rpow_mul b, ← rpow_mul c]
    have k : ∀ {x : ℝ}, 0 ≤ x → ∀ {s t : ℝ}, 0 < s → 0 < t → s + t = 1 → x ^ s * x ^ t = x := by
      intro x hx s t hs ht hst
      rw [← rpow_add_of_nonneg hx hs.le ht.le, hst, rpow_one]
    calc _ = (A ^ (7/4 * (3/7) : ℝ) * A ^ (7/4 * (1/7) : ℝ)) * (B ^ (7/4 * (3/7) : ℝ) * B ^ (7/4 * (1/7) : ℝ))
          * (G ^ (7/6 * (3/7) : ℝ) * G ^ (7/6 * (3/7) : ℝ)) := by ring
      _ = _ := by
        rw [k a (by norm_num) (by norm_num) (by norm_num), k b (by norm_num) (by norm_num) (by norm_num),
          k c (by norm_num) (by norm_num) (by norm_num)]
  rw [e] at h
  have x1 : 0 ≤ A ^ (7/4 : ℝ) * G ^ (7/6 : ℝ) := by positivity
  have x2 : 0 ≤ B ^ (7/4 : ℝ) * G ^ (7/6 : ℝ) := by positivity
  have x3 : 0 ≤ A ^ (7/4 : ℝ) * B ^ (7/4 : ℝ) := by positivity
  linarith

/-- Inverse power of the distance, `0` when the points coincide. -/
def N (q y : P) : ℝ := if q = y then 0 else ‖q - y‖ ^ (-(21/8) : ℝ)
lemma N_nn (q y : P) : 0 ≤ N q y := by unfold N; split_ifs <;> positivity
lemma gd_le {m D : ℝ} (m0 : 0 < m) (h : 0 < D) : gd m D ≤ m ^ (1/4 : ℝ) * D ^ (-(9/8) : ℝ) := by
  rw [gd_eq m h]
  have x0 : 0 < m ^ 2 / (D + m ^ 2) := by positivity
  have x1 : m ^ 2 / (D + m ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have s1 : m ^ 2 / (D + m ^ 2) ≤ (m ^ 2 / (D + m ^ 2)) ^ (1/8 : ℝ) := by
    nth_rewrite 1 [← rpow_one (m ^ 2 / (D + m ^ 2))]
    exact rpow_le_rpow_of_exponent_ge x0 x1 (by norm_num)
  have s2 : (m ^ 2 / (D + m ^ 2)) ^ (1/8 : ℝ) ≤ (m ^ 2 / D) ^ (1/8 : ℝ) :=
    rpow_le_rpow x0.le (div_le_div_of_nonneg_left (by positivity) h (by nlinarith [sq_nonneg m])) (by norm_num)
  have e : (m ^ 2 / D) ^ (1/8 : ℝ) = m ^ (1/4 : ℝ) * D ^ (-(1/8) : ℝ) := by
    rw [div_rpow (by positivity) h.le, ← rpow_natCast, ← rpow_mul m0.le, rpow_neg h.le, div_eq_mul_inv]
    norm_num
  calc _ ≤ 1 / D * (m ^ (1/4 : ℝ) * D ^ (-(1/8) : ℝ)) :=
        mul_le_mul_of_nonneg_left ((s1.trans s2).trans_eq e) (by positivity)
    _ = m ^ (1/4 : ℝ) * (D ^ (-1 : ℝ) * D ^ (-(1/8) : ℝ)) := by rw [rpow_neg_one]; ring
    _ = _ := by rw [← rpow_add h]; norm_num
lemma pair_bd {m : ℝ} (m0 : 0 < m) (q y : P) {A B : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) : A * B * g m q y ≤
    m ^ (1/4 : ℝ) * (A ^ (7/4 : ℝ) * N q y + B ^ (7/4 : ℝ) * N q y + A ^ (7/4 : ℝ) * B ^ (7/4 : ℝ)) := by
  unfold g N
  split_ifs with h
  · rw [mul_zero]; positivity
  have n0 : 0 < ‖q - y‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have d : gd m (dist2 y q) ≤ m ^ (1/4 : ℝ) * ‖q - y‖ ^ (-(9/4) : ℝ) := by
    refine (gd_le m0 (dist2_pos h)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (rpow_le_rpow_of_nonpos (by positivity) (dist2_norm q y) (by norm_num)).trans_eq ?_
    rw [← rpow_natCast, ← rpow_mul n0.le]; norm_num
  have Y := young a b (rpow_nonneg n0.le (-(9/4)))
  rw [← rpow_mul n0.le, show (-(9/4) * (7/6) : ℝ) = -(21/8) by norm_num] at Y
  calc _ ≤ A * B * (m ^ (1/4 : ℝ) * ‖q - y‖ ^ (-(9/4) : ℝ)) := mul_le_mul_of_nonneg_left d (by positivity)
    _ = m ^ (1/4 : ℝ) * (A * B * ‖q - y‖ ^ (-(9/4) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left Y (by positivity)

/-! ### Two sums bounded uniformly in the box -/
variable {k m : ℝ} {j : ℕ}
lemma ps_int' (A : ℝ) : Integrable fun t => ps A t ^ (7/4 : ℝ) := by
  set φ : ℝ → ℝ := (Ioc 0 A).indicator fun t => t ^ (-(7/8) : ℝ)
  have h : Integrable φ := (integrable_indicator_iff measurableSet_Ioc).2
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := A) (by norm_num)).1)
  refine (h.add h.comp_neg).congr (ae_of_all _ fun t => ?_)
  have r : ps A t ^ (7/4 : ℝ) = if |t| ≤ A then |t| ^ (-(7/8) : ℝ) else 0 := by
    unfold ps; split_ifs
    · rw [← rpow_mul (abs_nonneg t)]; norm_num
    · rw [zero_rpow (by norm_num)]
  show φ t + φ (-t) = ps A t ^ (7/4 : ℝ)
  rw [r]
  simp only [φ, indicator, mem_Ioc]
  rcases lt_trichotomy t 0 with s | s | s
  · rw [abs_of_neg s, ite_eq_right (by intro h; linarith [h.1]), zero_add]
    simp only [neg_pos, s, true_and]
  · subst s; simp
  · rw [abs_of_pos s, ite_eq_right (c := 0 < -t ∧ _) (by intro h; linarith [h.1]), add_zero]
    simp only [s, true_and]
open R11.E11.Geo (Ps Ps_meas Ps_map) in
lemma DD_int' (k : ℝ) : Integrable fun x => DD k x ^ (7/4 : ℝ) := by
  have a : Integrable (fun w : ℝ × ℝ => ps 4 w.1 ^ (7/4 : ℝ) * ps 23 (w.2 - (1 - k^2/4)) ^ (7/4 : ℝ))
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ)))) :=
    (ps_int' 4).mul_prod (((ps_int' 23).comp_sub_right (1 - k^2/4)).restrict)
  have b : Integrable (fun w : ℝ × ℝ => ps 4 w.1 ^ (7/4 : ℝ) * ps 23 (w.2 - (1 - k^2/4)) ^ (7/4 : ℝ))
      (Measure.map Ps volume) := by
    rw [Ps_map]; exact a.smul_measure ENNReal.ofReal_ne_top
  refine ((b.comp_measurable Ps_meas).const_mul (8 ^ (7/4 : ℝ))).congr (ae_of_all _ fun x => ?_)
  have := ps_nonneg 4 (Ps x).1
  have := ps_nonneg 23 ((Ps x).2 - (1 - k^2/4))
  show 8 ^ (7/4 : ℝ) * (ps 4 (Ps x).1 ^ (7/4 : ℝ) * ps 23 ((Ps x).2 - (1 - k^2/4)) ^ (7/4 : ℝ)) = DD k x ^ (7/4 : ℝ)
  unfold DD
  rw [mul_rpow (by norm_num) (by positivity), mul_rpow (by positivity) (by positivity)]
/-- First bound. -/
def C1 (k : ℝ) : ℝ := ∫ x, DD k x ^ (7/4 : ℝ)
lemma C1_nn (k : ℝ) : 0 ≤ C1 k := MeasureTheory.integral_nonneg fun x => rpow_nonneg (by
  unfold DD; exact mul_nonneg (by norm_num) (mul_nonneg (ps_nonneg _ _) (ps_nonneg _ _))) _
lemma sum_J (k0 : 0 < k) (k1 : k ≤ 1/2) (j0 : 0 < j) {B : Finset Z} (hB : Big B (sd k j) j) :
    dl k j ^ 3 * ∑ a ∈ B, |J k (qz k j a)| ^ (7/4 : ℝ) ≤ C1 k := by
  rw [← sum_int k0 j0 B (fun a => |J k (qz k j a)| ^ (7/4 : ℝ)) fun a h => mem_of_fk k0 j0 hB (J_ne fun z => h (by
    rw [z, abs_zero, zero_rpow (by norm_num)]))]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (DD_int' k) ?_
  filter_upwards [J_dom k0 k1] with x hx
  exact rpow_le_rpow (abs_nonneg _) (hx j j0) (by norm_num)

lemma haarP : (volume : Measure P).IsAddHaarMeasure := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.volume_eq_prod]; infer_instance
/-- The integrable majorant of the inverse power. -/
def W (x : P) : ℝ := 2 ^ (21/8 : ℝ) * if ‖x‖ < 6 then ‖x‖ ^ (-(21/8) : ℝ) else 0
lemma W_int : Integrable W := by
  have := haarP
  refine Integrable.const_mul ?_ _
  have h := (integrable_fun_norm_addHaar (volume : Measure P)
    (f := fun t : ℝ => if t < 6 then t ^ (-(21/8) : ℝ) else 0)).2 ?_
  · exact h
  have d : Module.finrank ℝ P = 3 := by simp [P]
  rw [d]
  have i : IntegrableOn (fun t : ℝ => t ^ (-(5/8) : ℝ)) (Ioc 0 6) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 6) (by norm_num)).1
  have i := (integrable_indicator_iff measurableSet_Ioc).2 i
  refine (i.integrableOn (s := Ioi 0)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (Measure.ae_ne volume (6:ℝ))] with t (t0 : 0 < t) t6
  simp only [indicator, mem_Ioc, t0, true_and, smul_eq_mul]
  by_cases h : t < 6
  · rw [ite_eq_left h.le, ite_eq_left h, ← rpow_natCast, ← rpow_add t0]; norm_num
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (lt_of_le_of_ne h' t6)), mul_zero]
def C2 : ℝ := ∫ x, W x
lemma W_nn (x : P) : 0 ≤ W x := by unfold W; split_ifs <;> positivity
lemma C2_nn : 0 ≤ C2 := MeasureTheory.integral_nonneg W_nn
lemma supp_norm (k0 : 0 < k) (k1 : k ≤ 1/2) {q : P} (h : J k q ≠ 0) : ‖q‖ ≤ 5/4 := by
  obtain ⟨a, b, c, -⟩ := supp k0 k1 (J_ne h)
  have a := (sq_lt_one_iff_abs_lt_one _).1 a
  have b := (sq_lt_one_iff_abs_lt_one _).1 b
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (max_le ?_ ?_) c <;> rw [Real.norm_eq_abs] <;> linarith
lemma spacing (k0 : 0 < k) (j0 : 0 < j) {a b : Z} (h : qz k j a ≠ qz k j b) : dl k j ≤ ‖qz k j a - qz k j b‖ := by
  have d := dl_pos k0 j0
  have key : ∀ s t : ℤ, s ≠ t → dl k j ≤ |dl k j * s - dl k j * t| := fun s t st => by
    rw [← mul_sub, abs_mul, abs_of_pos d]
    have : (1:ℝ) ≤ |(s:ℝ) - t| := by
      have := Int.one_le_abs (sub_ne_zero.2 st)
      exact_mod_cast this
    nlinarith
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]
  by_cases x : a.1 = b.1
  · by_cases y : a.2.1 = b.2.1
    · by_cases z : a.2.2 = b.2.2
      · exact absurd (by rw [show a = b from Prod.ext x (Prod.ext y z)]) h
      · refine le_max_of_le_right ((key _ _ z).trans_eq ?_)
        unfold qz; simp only; congr 1; ring
    · exact le_max_of_le_left (le_max_of_le_right (key _ _ y))
  · exact le_max_of_le_left (le_max_of_le_left (key _ _ x))
lemma sum_N (k0 : 0 < k) (k1 : k ≤ 1/2) (j0 : 0 < j) {B : Finset Z} (hB : Big B (sd k j) j) {a : Z}
    (ha : J k (qz k j a) ≠ 0) :
    dl k j ^ 3 * ∑ b ∈ B, (if J k (qz k j b) = 0 then 0 else N (qz k j a) (qz k j b)) ≤ C2 := by
  rw [← sum_int k0 j0 B (fun b => if J k (qz k j b) = 0 then 0 else N (qz k j a) (qz k j b)) fun b h =>
    mem_of_fk k0 j0 hB (J_ne fun z => h (ite_eq_left z))]
  have e : C2 = ∫ x, W (x - qz k j a) := (integral_sub_right_eq_self W _).symm
  rw [e]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (W_int.comp_sub_right _) ?_
  · show (0:ℝ) ≤ if J k (qz k j (rr k j x)) = 0 then 0 else N (qz k j a) (qz k j (rr k j x))
    split_ifs
    · rfl
    · exact N_nn _ _
  have := haarP
  have ne : ∀ᵐ x : P, x ≠ qz k j a := by rw [ae_iff]; simp [measure_singleton]
  filter_upwards [ne] with x hx
  show (if J k (qz k j (rr k j x)) = 0 then 0 else N (qz k j a) (qz k j (rr k j x))) ≤ _
  split_ifs with z
  · exact W_nn _
  unfold N
  split_ifs with h
  · exact W_nn _
  set q := qz k j a
  set y := qz k j (rr k j x) with hy
  have s := spacing k0 j0 h
  have n : ‖y - x‖ ≤ dl k j := by
    obtain ⟨b1, b2, b3⟩ := Qr_near k0 j0 x
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (max_le b1 b2) b3
  have t : ‖x - q‖ ≤ 2 * ‖q - y‖ := by
    have : x - q = -(y - x) - (q - y) := by abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]; linarith
  have u : ‖q - y‖ ≤ 5/2 := (norm_sub_le _ _).trans (by linarith [supp_norm k0 k1 ha, supp_norm k0 k1 z])
  have p : 0 < ‖x - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  unfold W
  rw [ite_eq_left (by linarith)]
  have r := rpow_le_rpow_of_nonpos (z := -(21/8)) (by positivity : 0 < ‖x - q‖ / 2) (by linarith : ‖x - q‖ / 2 ≤ ‖q - y‖) (by norm_num)
  refine r.trans_eq ?_
  rw [div_rpow p.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]

end R16.Y16A.Unif
end

#print axioms R16.Y16A.Unif.g_refl
#print axioms R16.Y16A.Unif.pair_bd
#print axioms R16.Y16A.Unif.sum_J
#print axioms R16.Y16A.Unif.sum_N