import LongTable.P_myb60q00_ttsd40

/-! Exchange gradient, general interaction, file 2 of 4 (supporting): the two weights on pairs of momenta
that carry the static response, `H1` and `H2`, are absolutely integrable with the bare Coulomb kernel
`1/|q-q'|²`; the potential of the occupation difference is that of its difference `dif` with a shift, for every
interaction that is a function of `|p|²`. `f`, `K`, `sh`, `nsq` are those of myb5xs4k-ji2l63 (`R12.E12B.Geo`).
The result is in file 4. -/

open MeasureTheory Set Filter Topology Real ENNReal
open scoped ENNReal
open R12.E12B.Geo

noncomputable section
namespace R15.X15E.Kern
set_option maxHeartbeats 1000000
local notation "Ж" => ENNReal.ofReal
local notation "ℝ²" => ℝ × ℝ

/-- The occupation difference is thin near the plane of height `0`. -/
lemma f_thin (h z : ℝ) : ∫⁻ x : ℝ², ‖f h (x, z)‖ₑ ≤ Ж (4 * π * |z|) := by
  have e : ∀ x : ℝ², f h (x, z) = n (x, h - z) - n (x, z + h) := by
    intro x
    have : n (x, z - h) = n (x, h - z) := by
      unfold n nsq; simp only; rw [show (z - h) ^ 2 = (h - z) ^ 2 by ring]
    unfold f; rw [this]
  simp_rw [e]
  refine (n_slice _ _).trans (le_of_eq ?_)
  rw [show h - z - (z + h) = -(2 * z) by ring, abs_neg, abs_mul, abs_two]
  congr 1; ring

/-- The difference of `f` and its shift, which carries the potential. -/
def dif (h z : ℝ) (q : P) : ℝ := f h q - f h (sh (-(2 * z)) q)

lemma dif_meas (h : ℝ) : Measurable fun r : P × P => dif h r.1.2 r.2 := by
  unfold dif sh
  exact ((f_meas h).comp measurable_snd).sub ((f_meas h).comp (by fun_prop))

lemma dif_meas' (h z : ℝ) : Measurable (dif h z) := (f_meas h).sub ((f_meas h).comp (sh_meas _))

lemma dif_abs (h z : ℝ) (q : P) : |dif h z q| ≤ 2 := by
  have a := abs_le.1 (f_abs h q)
  have b := abs_le.1 (f_abs h (sh (-(2 * z)) q))
  unfold dif; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- A larger box. -/
def Bb : Set P := Sq ×ˢ Icc (-7) 7

lemma Bb_meas : MeasurableSet Bb := Sq_meas.prod measurableSet_Icc
lemma Bb_fin : volume Bb < ⊤ :=
  ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).measure_lt_top

lemma dif_off {h z : ℝ} (h0 : 0 < h) (h1 : h < 1) (hz : |z| ≤ 2) {q : P} (hq : q ∉ Bb) :
    dif h z q = 0 := by
  have a : q.1 ∉ Sq ∨ 7 < |q.2| := by
    by_contra hc
    push Not at hc
    exact hq ⟨hc.1, abs_le.1 hc.2⟩
  unfold dif
  rw [f_off h0 h1 (a.imp_right fun h => by linarith), f_off (q := sh (-(2 * z)) q) h0 h1 (a.imp_right fun h => ?_), sub_self]
  show 2 ≤ |q.2 + -(2 * z)|
  have := abs_sub_abs_le_abs_sub q.2 (2 * z)
  rw [abs_mul, abs_two] at this
  rw [← sub_eq_add_neg]; linarith

lemma dif_mass {h z : ℝ} (h0 : 0 < h) (h1 : h < 1) (hz : |z| ≤ 2) :
    ∫⁻ q, ‖dif h z q‖ₑ ≤ Ж (112 * π * |z|) := by
  have pp := pi_pos
  rw [vep, lintegral_prod_symm' _ (dif_meas' h z).enorm]
  calc _ ≤ ∫⁻ z', (Icc (-7 : ℝ) 7).indicator (fun _ => Ж (8 * π * |z|)) z' := by
        refine lmo fun z' => ?_
        by_cases hz' : z' ∈ Icc (-7 : ℝ) 7
        · rw [iom hz']
          have s := f_slice h (-(2 * z)) z'
          refine le_trans (le_of_eq (lcg fun x => ?_)) (s.trans (le_of_eq ?_))
          · unfold dif; rw [← enorm_neg, neg_sub]
          · rw [abs_neg, abs_mul, abs_two]; congr 1; ring
        · rw [ion hz']
          have : ∀ x : ℝ², dif h z (x, z') = 0 := fun x => dif_off h0 h1 hz fun hq => hz' hq.2
          simp [this]
    _ = _ := by
        rw [lii measurableSet_Icc, setLIntegral_const, volume_Icc, ← ofm (by positivity)]
        congr 1; ring

/-- The potential of `dif` with the Coulomb kernel is small near the plane. -/
lemma dif_pot {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, q.2 ≠ 0 → |q.2| ≤ 2 →
    ∫⁻ q', ‖dif h q.2 q' * K 0 (q - q')‖ₑ ≤ Ж (C * |q.2| ^ (1 / 8 : ℝ)) := by
  obtain ⟨C, C0, hC⟩ := loc (volume : Measure P) (p := 5 / 2) (by norm_num) (by simp)
    (by simp; norm_num) Bb_fin
  have pp := pi_pos
  refine ⟨224 * π + 2 * C, by positivity, fun q q0 q2 => ?_⟩
  set a := |q.2| with ha
  have a0 : 0 < a := abs_pos.2 q0
  set l := a ^ (-(1 / 2) : ℝ) with hl
  have l0 : 0 < l := by positivity
  have pt : ∀ p : P, K 0 p ≤ l + a ^ (1 / 8 : ℝ) * ‖p‖ ^ (-(5 / 2) : ℝ) := by
    intro p
    by_cases p0 : p = 0
    · subst p0; have : K 0 (0 : P) = 0 := by unfold K nsq; simp
      rw [this]; positivity
    have b0 : 0 < ‖p‖ := norm_pos_iff.2 p0
    have k : K 0 p ≤ ‖p‖ ^ (-2 : ℝ) := by
      unfold K
      rw [Real.rpow_neg b0.le, ← one_div, Real.rpow_two]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [sq_le_nsq p])
    refine k.trans ?_
    rcases le_total (a ^ (1 / 4 : ℝ)) ‖p‖ with c | c
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      calc _ ≤ (a ^ (1 / 4 : ℝ)) ^ (-2 : ℝ) := rnp (by positivity) c (by norm_num)
        _ = l := by rw [← Real.rpow_mul a0.le, hl]; norm_num
    · refine le_add_of_nonneg_of_le l0.le ?_
      calc ‖p‖ ^ (-2 : ℝ) = ‖p‖ ^ (1 / 2 : ℝ) * ‖p‖ ^ (-(5 / 2) : ℝ) := by
            rw [← Real.rpow_add b0]; norm_num
        _ ≤ (a ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * ‖p‖ ^ (-(5 / 2) : ℝ) := by gcongr
        _ = _ := by rw [← Real.rpow_mul a0.le]; norm_num
  have nm : Measurable fun q' : P => Ж (‖q - q'‖ ^ (-(5 / 2) : ℝ)) := by fun_prop
  calc _ ≤ ∫⁻ q', (Ж l * ‖dif h q.2 q'‖ₑ
          + Ж (2 * a ^ (1 / 8 : ℝ)) * Bb.indicator (fun q' => Ж (‖q - q'‖ ^ (-(5 / 2) : ℝ))) q') := by
        refine lmo fun q' => ?_
        by_cases hq : q' ∈ Bb
        · rw [iom hq, enorm_mul, K_enorm]
          have d : ‖dif h q.2 q'‖ₑ ≤ Ж 2 := by
            rw [← ofReal_norm]; exact ole (dif_abs h _ q')
          calc _ ≤ ‖dif h q.2 q'‖ₑ * (Ж l + Ж (a ^ (1 / 8 : ℝ)) * Ж (‖q - q'‖ ^ (-(5 / 2) : ℝ))) := by
                gcongr
                rw [← ofm (by positivity), ← ofReal_add l0.le (by positivity)]
                exact ole (pt _)
            _ ≤ _ := by
                rw [mul_add, mul_comm _ (Ж l), ofm (by norm_num), mul_assoc]
                gcongr
        · rw [dif_off h0 h1 q2 hq]; simp
    _ = Ж l * (∫⁻ q', ‖dif h q.2 q'‖ₑ)
          + Ж (2 * a ^ (1 / 8 : ℝ)) * ∫⁻ q' in Bb, Ж (‖q - q'‖ ^ (-(5 / 2) : ℝ)) := by
        rw [lal ((dif_meas' h _).enorm.const_mul _), lintegral_const_mul _ (dif_meas' h _).enorm,
          lintegral_const_mul _ (nm.indicator Bb_meas), lii Bb_meas]
    _ ≤ Ж l * Ж (112 * π * a) + Ж (2 * a ^ (1 / 8 : ℝ)) * Ж C := by
        gcongr
        · exact dif_mass h0 h1 q2
        · exact hC q
    _ ≤ _ := by
        rw [← ofm l0.le, ← ofm (by positivity), ← ofReal_add (by positivity) (by positivity)]
        refine ole ?_
        have e : l * a = a ^ (1 / 8 : ℝ) * a ^ (3 / 8 : ℝ) := by
          rw [← Real.rpow_add a0, hl]
          nth_rewrite 2 [← Real.rpow_one a]
          rw [← Real.rpow_add a0]; norm_num
        have u : a ^ (3 / 8 : ℝ) ≤ 2 := by
          calc _ ≤ (2 : ℝ) ^ (3 / 8 : ℝ) := by gcongr
            _ ≤ (2 : ℝ) ^ (1 : ℝ) := by gcongr <;> norm_num
            _ = 2 := Real.rpow_one 2
        have w : 0 < a ^ (1 / 8 : ℝ) := by positivity
        have : l * a ≤ a ^ (1 / 8 : ℝ) * 2 := by rw [e]; gcongr
        nlinarith

/-- `f h` divided by the height. -/
def Jf (h : ℝ) (q : P) : ℝ := f h q / q.2

lemma Jf_meas (h : ℝ) : Measurable (Jf h) := (f_meas h).div measurable_snd

/-- First weight. -/
def H1 (h : ℝ) (r : P × P) : ℝ := Jf h r.1 / r.1.2 * (1 / 2 * dif h r.1.2 r.2) * K 0 (r.1 - r.2)
/-- Second weight. -/
def H2 (h : ℝ) (r : P × P) : ℝ := Jf h r.1 * Jf h r.2 * K 0 (r.1 - r.2)

lemma H1_meas (h : ℝ) : Measurable (H1 h) :=
  ((((Jf_meas h).comp m1).div (by fun_prop)).mul ((dif_meas h).const_mul _)).mul
    ((K_meas 0).comp (m1.sub m2))
lemma H2_meas (h : ℝ) : Measurable (H2 h) :=
  (((Jf_meas h).comp m1).mul ((Jf_meas h).comp m2)).mul ((K_meas 0).comp (m1.sub m2))

lemma Jf_enorm (h : ℝ) (q : P) : ‖Jf h q‖ₑ ≤ ‖f h q‖ₑ * Ж (|q.2| ^ (-1 : ℝ)) := by
  unfold Jf
  rw [div_eq_mul_inv, enorm_mul, Real.rpow_neg_one, ← abs_inv, ← Real.norm_eq_abs, ofReal_norm]

lemma H1_int {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : Integrable (H1 h) := by
  obtain ⟨C, C0, hC⟩ := dif_pot h0 h1
  obtain ⟨A, A0, hA⟩ := pw (p := 7 / 8) (by norm_num) (by norm_num)
  refine ⟨(H1_meas h).aestronglyMeasurable, ?_⟩
  show ∫⁻ r, ‖H1 h r‖ₑ < ⊤
  rw [vep, lintegral_prod _ (H1_meas h).enorm.aemeasurable]
  have gm : Measurable fun q : P => ‖f h q‖ₑ * Ж (C * |q.2| ^ (-(15 / 8) : ℝ)) :=
    (f_meas h).enorm.mul (by fun_prop)
  calc _ ≤ ∫⁻ q : P, ‖f h q‖ₑ * Ж (C * |q.2| ^ (-(15 / 8) : ℝ)) := by
        refine lmo fun q => ?_
        by_cases q0 : q.2 = 0
        · have : ∀ q', H1 h (q, q') = 0 := fun q' => by unfold H1; simp [q0]
          simp [this]
        by_cases q2 : |q.2| ≤ 2
        · have a0 : 0 < |q.2| := abs_pos.2 q0
          have e : ∀ q', ‖H1 h (q, q')‖ₑ
              = ‖Jf h q / q.2 * (1 / 2)‖ₑ * ‖dif h q.2 q' * K 0 (q - q')‖ₑ := by
            intro q'; rw [← enorm_mul]; congr 1; unfold H1; ring
          have dm : Measurable fun q' => ‖dif h q.2 q' * K 0 (q - q')‖ₑ :=
            ((dif_meas' h _).mul ((K_meas 0).comp (mco.sub measurable_id))).enorm
          simp_rw [e]
          rw [lintegral_const_mul _ dm]
          calc _ ≤ ‖f h q‖ₑ * Ж (|q.2| ^ (-2 : ℝ)) * Ж (C * |q.2| ^ (1 / 8 : ℝ)) := by
                gcongr
                · rw [show Jf h q / q.2 * (1 / 2) = f h q * (1 / 2 * (q.2 ^ 2)⁻¹) by
                    unfold Jf; field_simp, enorm_mul]
                  gcongr
                  rw [← ofReal_norm]
                  refine ole ?_
                  rw [nea, abs_mul, abs_inv, abs_of_nonneg (sq_nonneg q.2), Real.rpow_neg a0.le,
                    Real.rpow_two, sq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)]
                  have : 0 ≤ (q.2 ^ 2)⁻¹ := by positivity
                  linarith
                · exact hC q q0 q2
            _ = _ := by
                rw [mul_assoc, ← ofm (by positivity)]
                congr 2
                rw [mul_left_comm, ← Real.rpow_add a0]; norm_num
        · have : ∀ q', H1 h (q, q') = 0 := fun q' => by
            unfold H1 Jf; rw [f_off h0 h1 (Or.inr (not_le.1 q2).le)]; simp
          simp [this]
    _ = ∫⁻ z, ∫⁻ x : ℝ², ‖f h (x, z)‖ₑ * Ж (C * |z| ^ (-(15 / 8) : ℝ)) :=
        lintegral_prod_symm' _ gm
    _ ≤ ∫⁻ z in Tw, Ж (4 * π * C) * Ж (|z - 0| ^ (-(7 / 8) : ℝ)) := by
        rw [← lii mIc]
        refine lma ?_
        filter_upwards [ae_ne 0] with z z0
        by_cases hz : z ∈ Tw
        · have a0 : 0 < |z| := abs_pos.2 z0
          have fm : Measurable fun x : ℝ² => ‖f h (x, z)‖ₑ := ((f_meas h).comp mpr).enorm
          rw [iom hz, lmc _ fm]
          calc _ ≤ Ж (4 * π * |z|) * Ж (C * |z| ^ (-(15 / 8) : ℝ)) := by
                gcongr; exact f_thin h z
            _ = _ := by
                have pp := pi_pos
                rw [← ofm (by positivity), ← ofm (by positivity), sub_zero]
                congr 1
                rw [show (-(7 / 8) : ℝ) = 1 + -(15 / 8) by norm_num, Real.rpow_add a0, Real.rpow_one]
                ring
        · rw [ion hz]
          have : ∀ x : ℝ², f h (x, z) = 0 := fun x => f_offB h0 h1 fun hq => hz hq.2
          simp [this]
    _ ≤ Ж (4 * π * C) * Ж A := by
        rw [lintegral_const_mul _ (by fun_prop)]; gcongr; exact hA 0
    _ < ⊤ := mul_lt_top ofReal_lt_top ofReal_lt_top

/-- The modulus of `f f' K` on a pair of slices. -/
def th (h z z' : ℝ) (r : ℝ² × ℝ²) : ℝ≥0∞ :=
  ‖f h (r.1, z)‖ₑ * ‖f h (r.2, z')‖ₑ * ‖K 0 ((r.1, z) - (r.2, z'))‖ₑ

lemma th_meas (h z z' : ℝ) : Measurable (th h z z') := by
  have fm : ∀ z, Measurable fun x : ℝ² => ‖f h (x, z)‖ₑ := fun z => ((f_meas h).comp mpr).enorm
  exact (((fm z).comp m1).mul ((fm z').comp m2)).mul ((K_meas 0).comp (by fun_prop)).enorm

lemma th_out (h z z' : ℝ) (c : ℝ≥0∞) : ∫⁻ x : ℝ², ∫⁻ x' : ℝ², c * th h z z' (x, x')
    = c * ∫⁻ x : ℝ², ∫⁻ x' : ℝ², th h z z' (x, x') := by
  have a : ∀ x : ℝ², ∫⁻ x' : ℝ², c * th h z z' (x, x') = c * ∫⁻ x' : ℝ², th h z z' (x, x') :=
    fun x => lintegral_const_mul _ ((th_meas h z z').comp measurable_prodMk_left)
  simp_rw [a]
  exact lintegral_const_mul _ (th_meas h z z').lintegral_prod_right'

lemma H2_int {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : Integrable (H2 h) := by
  obtain ⟨C, C0, hC⟩ := slice_K
  obtain ⟨A, A0, hA⟩ := pw (p := 7 / 8) (by norm_num) (by norm_num)
  obtain ⟨B, B0, hB⟩ := pw (p := 1 / 4) (by norm_num) (by norm_num)
  have pp := pi_pos
  refine ⟨(H2_meas h).aestronglyMeasurable, ?_⟩
  show ∫⁻ r, ‖H2 h r‖ₑ < ⊤
  rw [re4 (H2_meas h).enorm]
  have fm : ∀ z, Measurable fun x : ℝ² => ‖f h (x, z)‖ₑ := fun z => ((f_meas h).comp mpr).enorm
  have one : ∀ z z' : ℝ, z ≠ z' → ∫⁻ x : ℝ², ∫⁻ x' : ℝ²,
      ‖f h (x, z)‖ₑ * ‖f h (x', z')‖ₑ * ‖K 0 ((x, z) - (x', z'))‖ₑ
        ≤ Ж (4 * π * |z|) * Ж (C * |z - z'| ^ (-(1 / 8) : ℝ)) := fun z z' ne =>
    pair_slice hC (fm z) (f_thin h z) (fun x => f_enorm h _)
      (fun x hx => by rw [f_off h0 h1 (Or.inl hx), enorm_zero]) 0 ne
  have sw : ∀ z z' : ℝ, ∫⁻ x : ℝ², ∫⁻ x' : ℝ²,
      ‖f h (x, z)‖ₑ * ‖f h (x', z')‖ₑ * ‖K 0 ((x, z) - (x', z'))‖ₑ
      = ∫⁻ x' : ℝ², ∫⁻ x : ℝ², ‖f h (x', z')‖ₑ * ‖f h (x, z)‖ₑ * ‖K 0 ((x', z') - (x, z))‖ₑ := by
    intro z z'
    rw [lintegral_lintegral_swap]
    · refine lcg fun x' => lcg fun x => ?_
      rw [K_even, mul_comm ‖f h (x, z)‖ₑ]
    · refine Measurable.aemeasurable ?_
      exact (((fm z).comp m1).mul ((fm z').comp m2)).mul ((K_meas 0).comp (by fun_prop)).enorm
  have slice : ∀ z z' : ℝ, z ≠ 0 → z' ≠ 0 → z ≠ z' → ∫⁻ x : ℝ², ∫⁻ x' : ℝ², ‖H2 h ((x, z), (x', z'))‖ₑ
      ≤ Ж (4 * π * C * |z| ^ (-(1 / 4) : ℝ)) *
        (Ж (|z' - z| ^ (-(7 / 8) : ℝ)) + Ж (|z' - 0| ^ (-(7 / 8) : ℝ))) := by
    intro z z' z0 z0' ne
    have a0 : 0 < |z| := abs_pos.2 z0
    have b0 : 0 < |z'| := abs_pos.2 z0'
    have mb : ∫⁻ x : ℝ², ∫⁻ x' : ℝ²,
        ‖f h (x, z)‖ₑ * ‖f h (x', z')‖ₑ * ‖K 0 ((x, z) - (x', z'))‖ₑ
          ≤ Ж (4 * π * (|z| ^ (3 / 4 : ℝ) * |z'| ^ (1 / 4 : ℝ)) * (C * |z - z'| ^ (-(1 / 8) : ℝ))) := by
      rcases le_total |z| |z'| with c | c
      · refine (one z z' ne).trans ?_
        rw [← ofm (by positivity)]
        refine ole ?_
        gcongr
        calc |z| = |z| ^ (3 / 4 : ℝ) * |z| ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add a0]; norm_num
          _ ≤ _ := by gcongr
      · rw [sw]
        refine (one z' z ne.symm).trans ?_
        rw [← ofm (by positivity), abs_sub_comm z' z]
        refine ole ?_
        gcongr
        calc |z'| = |z'| ^ (3 / 4 : ℝ) * |z'| ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add b0]; norm_num
          _ ≤ _ := by gcongr
    have e : ∀ x x' : ℝ², ‖H2 h ((x, z), (x', z'))‖ₑ = Ж (|z|⁻¹ * |z'|⁻¹) * th h z z' (x, x') := by
      intro x x'
      unfold th
      rw [← abs_inv, ← abs_inv, ← abs_mul, ← Real.norm_eq_abs, ofReal_norm, ← enorm_mul,
        ← enorm_mul, ← enorm_mul]
      congr 1; unfold H2 Jf; simp only; ring
    simp_rw [e]
    rw [th_out]
    refine (mul_le_mul_right mb _).trans ?_
    rw [← ofReal_add (by positivity) (by positivity), ← ofm (by positivity), ← ofm (by positivity)]
    refine ole ?_
    have y := young (abs_nonneg (z' - z)) b0
    rw [sub_zero]
    calc _ = 4 * π * C * (|z|⁻¹ * |z| ^ (3 / 4 : ℝ)) * (|z - z'| ^ (-(1 / 8) : ℝ)
            * (|z'|⁻¹ * |z'| ^ (1 / 4 : ℝ))) := by ring
      _ = 4 * π * C * |z| ^ (-(1 / 4) : ℝ) * (|z' - z| ^ (-(1 / 8) : ℝ) * |z'| ^ (-(3 / 4) : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_neg_one, ← Real.rpow_add a0, ← Real.rpow_add b0,
            abs_sub_comm z z']
          norm_num
      _ ≤ _ := by gcongr
  calc _ ≤ ∫⁻ z in Tw, ∫⁻ z' in Tw, Ж (4 * π * C * |z| ^ (-(1 / 4) : ℝ)) *
        (Ж (|z' - z| ^ (-(7 / 8) : ℝ)) + Ж (|z' - 0| ^ (-(7 / 8) : ℝ))) := by
        rw [← lii mIc]
        refine lma ?_
        filter_upwards [ae_ne 0] with z z0
        by_cases hz : z ∈ Tw
        · rw [iom hz, ← lii mIc]
          refine lma ?_
          filter_upwards [ae_ne 0, ae_ne z] with z' z0' ne
          by_cases hz' : z' ∈ Tw
          · rw [iom hz']; exact slice z z' z0 z0' ne.symm
          · rw [ion hz']
            have : ∀ x : ℝ², f h (x, z') = 0 := fun x => f_offB h0 h1 fun hq => hz' hq.2
            simp [H2, Jf, this]
        · rw [ion hz]
          have : ∀ x : ℝ², f h (x, z) = 0 := fun x => f_offB h0 h1 fun hq => hz hq.2
          simp [H2, Jf, this]
    _ ≤ ∫⁻ z in Tw, Ж (4 * π * C * (2 * A)) * Ж (|z - 0| ^ (-(1 / 4) : ℝ)) := by
        refine lmo fun z => ?_
        dsimp only
        rw [lintegral_const_mul _ (by fun_prop), lal (by fun_prop), sub_zero]
        refine (mul_le_mul_right (add_le_add (hA z) (hA 0)) _).trans (le_of_eq ?_)
        rw [← ofReal_add A0 A0, ← ofm (by positivity), ← ofm (by positivity)]
        congr 1; ring
    _ ≤ Ж (4 * π * C * (2 * A)) * Ж B := by
        rw [lintegral_const_mul _ (by fun_prop)]; gcongr; exact hB 0
    _ < ⊤ := mul_lt_top ofReal_lt_top ofReal_lt_top

/-- An interaction `c(|p|²)/|p|²`, without the factor `4π`. -/
def Kc (c : ℝ → ℝ) (p : P) : ℝ := c (nsq p) * K 0 p

lemma Kc_meas {c : ℝ → ℝ} (cm : Measurable c) : Measurable (Kc c) :=
  (cm.comp nsq_meas).mul (K_meas 0)

lemma fKc_int {c : ℝ → ℝ} (cm : Measurable c) {B : ℝ} (cB : ∀ y, 0 ≤ y → |c y| ≤ B) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) (q : P) : Integrable fun q' => f h q' * Kc c (q - q') := by
  have := (F_int (m := 0) h0 h1 q).bdd_mul (c := B) (f := fun q' => c (nsq (q - q')))
    (cm.comp (nsq_meas.comp (mco.sub measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun q' => cB _ (nsq_nonneg _))
  refine this.congr (ae_of_all _ fun q' => ?_)
  unfold Kc; ring

/-- The potential of `f` is half that of `dif`: the interaction does not see a reflection. -/
lemma pot_half {c : ℝ → ℝ} (cm : Measurable c) {B : ℝ} (cB : ∀ y, 0 ≤ y → |c y| ≤ B) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) (q : P) :
    Integrable (fun q' => dif h q.2 q' * Kc c (q - q')) ∧
      ∫ q', f h q' * Kc c (q - q') = ∫ q', 1 / 2 * dif h q.2 q' * Kc c (q - q') := by
  set ρ : P → P := fun q' => (q'.1, 2 * q.2 - q'.2)
  have mp : MeasurePreserving ρ (volume : Measure P) volume :=
    (MeasurePreserving.id (volume : Measure ℝ²)).prod
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * q.2))
  have inv : ∀ q', ρ (ρ q') = q' := fun q' => by ext <;> simp [ρ]
  have me : MeasurableEmbedding ρ :=
    (MeasurableEquiv.mk ⟨ρ, ρ, inv, inv⟩ mp.measurable mp.measurable).measurableEmbedding
  have i := fKc_int cm cB h0 h1 q
  have e : ∀ q', f h (ρ q') * Kc c (q - ρ q') = -(f h (sh (-(2 * q.2)) q') * Kc c (q - q')) := by
    intro q'
    have a : f h (ρ q') = -f h (sh (-(2 * q.2)) q') := by
      have nn : ∀ (x : ℝ²) (a b : ℝ), a ^ 2 = b ^ 2 → n (x, a) = n (x, b) := by
        intro x a b hab; unfold n nsq; simp only [hab]
      unfold f sh; simp only [ρ]
      rw [nn q'.1 (2 * q.2 - q'.2 - h) (q'.2 + -(2 * q.2) + h) (by ring),
        nn q'.1 (2 * q.2 - q'.2 + h) (q'.2 + -(2 * q.2) - h) (by ring)]
      ring
    have b : nsq (q - ρ q') = nsq (q - q') := by
      unfold nsq; simp only [ρ, Prod.fst_sub, Prod.snd_sub]; ring
    unfold Kc K; rw [a, b]; ring
  have i' : Integrable fun q' => f h (sh (-(2 * q.2)) q') * Kc c (q - q') := by
    have := ((mp.integrable_comp_emb me).2 i).neg
    refine this.congr (ae_of_all _ fun q' => ?_)
    simp only [Pi.neg_apply, Function.comp_apply, e, neg_neg]
  have v : ∫ q', f h (sh (-(2 * q.2)) q') * Kc c (q - q') = -∫ q', f h q' * Kc c (q - q') := by
    rw [← mp.integral_comp me (fun q' => f h q' * Kc c (q - q')), ← MeasureTheory.integral_neg]
    refine integral_congr_ae (ae_of_all _ fun q' => ?_)
    simp only [e, neg_neg]
  constructor
  · refine (i.sub i').congr (ae_of_all _ fun q' => ?_)
    simp only [Pi.sub_apply]; unfold dif; ring
  · have : ∀ q', 1 / 2 * dif h q.2 q' * Kc c (q - q')
        = 1 / 2 * (f h q' * Kc c (q - q') - f h (sh (-(2 * q.2)) q') * Kc c (q - q')) := by
      intro q'; unfold dif; ring
    simp_rw [this]
    rw [icm, isu i i', v]; ring

end R15.X15E.Kern
end
#print axioms R15.X15E.Kern.H1_int
#print axioms R15.X15E.Kern.H2_int
#print axioms R15.X15E.Kern.pot_half