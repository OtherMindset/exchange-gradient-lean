import LongTable.P_myb3w44x_u879ap
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Exchange gradient, real-frequency limit, file 1 of 4 (supporting): the kernel `1/(|q|²+m²)`, `m ≥ 0`
(bare Coulomb at `m = 0`), and the slices of the occupation difference `f`. The result is in file 4. -/

noncomputable section
open MeasureTheory Set Filter Topology Complex
namespace R12.E12B.Core

lemma im_le (w : ℂ) (a : ℝ) : w.im ≤ ‖w - a‖ := by
 have := (le_abs_self _).trans (Complex.abs_im_le_norm (w - a))
 simpa using this

lemma ne {w : ℂ} (h : 0 < w.im) (a : ℝ) : w - a ≠ 0 := norm_pos_iff.1 (h.trans_le (im_le w a))

lemma inv_le {w : ℂ} (h : 0 < w.im) (a : ℝ) : ‖(w - a)⁻¹‖ ≤ (w.im)⁻¹ := by
 rw [norm_inv]; exact inv_anti₀ h (im_le w a)

end R12.E12B.Core
end

open MeasureTheory Set Filter Topology Real ENNReal
open scoped ENNReal

noncomputable section
namespace R12.E12B.Geo
local notation "Ж" => ENNReal.ofReal
local notation "ℝ²" => ℝ × ℝ
local macro "pos" : tactic => `(tactic| positivity)
local notation "Б" => (-(3 / 4) : ℝ)
local notation "Г" => (-(1 / 8) : ℝ)
local notation "Л" => (3 / 4 : ℝ)
local notation "Ф" => (-(1 / 4) : ℝ)
local notation "Ю" => (-(7 / 8) : ℝ)

alias nng := norm_nonneg
alias abn := abs_nonneg
alias aop := abs_of_pos
alias cnr := Complex.norm_real
alias ing := inv_nonneg
alias isu := MeasureTheory.integral_sub
alias nea := Real.norm_eq_abs
alias snz := sub_ne_zero
alias ofm := ENNReal.ofReal_mul
alias abl := abs_le
alias mlm := mul_le_mul_of_nonneg_left
alias lii := lintegral_indicator
alias mIc := measurableSet_Icc
alias m2 := measurable_snd
alias m1 := measurable_fst
alias rnp := Real.rpow_le_rpow_of_nonpos
alias lcm := lintegral_const_mul
alias lcg := lintegral_congr
alias lmo := lintegral_mono
alias iom := indicator_of_mem
alias eil := enorm_integral_le_lintegral_enorm
alias icm := MeasureTheory.integral_const_mul
alias mpr := measurable_prodMk_right
alias mpl := measurable_prodMk_left
alias lma := lintegral_mono_ae
alias lmc := lintegral_mul_const
alias ole := ENNReal.ofReal_le_ofReal
alias ica := integral_congr_ae
alias mco := measurable_const
alias lal := lintegral_add_left
alias ion := indicator_of_notMem
alias vep := Measure.volume_eq_prod
alias oli := ENNReal.ofReal_le_ofReal_iff

/-- Momentum space, the third component along the wave vector. -/
abbrev P := ℝ² × ℝ
/-- `|p|²`. -/
def nsq (p : P) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
/-- Occupation at zero temperature, `k_F = 1`. -/
def n (p : P) : ℝ := if nsq p < 1 then 1 else 0
/-- The occupation difference, centred. -/
def f (h : ℝ) (q : P) : ℝ := n (q.1, q.2 - h) - n (q.1, q.2 + h)
/-- Shift along the wave vector. -/
def sh (s : ℝ) (q : P) : P := (q.1, q.2 + s)

lemma nsq_meas : Measurable nsq := by unfold nsq; fun_prop
lemma n_meas : Measurable n := Measurable.ite (measurableSet_lt nsq_meas mco) mco mco
lemma sh_meas (s : ℝ) : Measurable (sh s) := by unfold sh; fun_prop
lemma f_meas (h : ℝ) : Measurable (f h) := by
 unfold f
 exact (n_meas.comp (by fun_prop)).sub (n_meas.comp (by fun_prop))
lemma n_nonneg (p : P) : 0 ≤ n p := by unfold n; split_ifs <;> norm_num
lemma n_le (p : P) : n p ≤ 1 := by unfold n; split_ifs <;> norm_num
lemma f_abs (h : ℝ) (q : P) : |f h q| ≤ 1 := by
 unfold f; rw [abl]
 constructor <;> linarith [n_nonneg (q.1, q.2 - h), n_nonneg (q.1, q.2 + h), n_le (q.1, q.2 - h), n_le (q.1, q.2 + h)]

lemma n_zero {p : P} (hp : 1 ≤ |p.1.1| ∨ 1 ≤ |p.1.2| ∨ 1 ≤ |p.2|) : n p = 0 := by
 unfold n nsq
 rw [ite_eq_right]
 rw [not_lt]
 rcases hp with h | h | h
 · nlinarith [sq_abs p.1.1, sq_nonneg p.1.2, sq_nonneg p.2]
 · nlinarith [sq_abs p.1.2, sq_nonneg p.1.1, sq_nonneg p.2]
 · nlinarith [sq_abs p.2, sq_nonneg p.1.2, sq_nonneg p.1.1]

lemma f_zero {h : ℝ} (h0 : 0 < h) (h1 : h < 1) {q : P} (hq : 1 ≤ |q.1.1| ∨ 1 ≤ |q.1.2| ∨ 2 ≤ |q.2|) : f h q = 0 := by
 unfold f
 have z : 2 ≤ |q.2| → 1 ≤ |q.2 - h| ∧ 1 ≤ |q.2 + h| := by
   intro hz
   rcases le_abs.1 hz with h | h
   · exact ⟨le_abs.2 (Or.inl (by linarith)), le_abs.2 (Or.inl (by linarith))⟩
   · exact ⟨le_abs.2 (Or.inr (by linarith)), le_abs.2 (Or.inr (by linarith))⟩
 rw [n_zero (p := (q.1, q.2 - h)), n_zero (p := (q.1, q.2 + h)), sub_self]
 · rcases hq with h | h | h
   · exact Or.inl h
   · exact Or.inr (Or.inl h)
   · exact Or.inr (Or.inr (z h).2)
 · rcases hq with h | h | h
   · exact Or.inl h
   · exact Or.inr (Or.inl h)
   · exact Or.inr (Or.inr (z h).1)

/-- `|x|²` for a transverse vector. -/
def tr (x : ℝ²) : ℝ := x.1 ^ 2 + x.2 ^ 2
lemma tr_meas : Measurable tr := by unfold tr; fun_prop

lemma tr_map : Measure.map tr volume = Ж π • volume.restrict (Ioi (0:ℝ)) := by
 refine Measure.ext fun S hS => ?_
 have h := congrArg (fun μ : Measure (ℝ²) => μ (Icc (0:ℝ) 1 ×ˢ S)) R11.E11.Geo.Ps_map
 rw [Measure.map_apply R11.E11.Geo.Ps_meas (mIc.prod hS), Measure.smul_apply, Measure.prod_prod, volume_Icc] at h
 have e : R11.E11.Geo.Ps ⁻¹' (Icc (0:ℝ) 1 ×ˢ S) = (tr ⁻¹' S) ×ˢ Icc (0:ℝ) 1 := by
   ext q; simp only [R11.E11.Geo.Ps, tr, mem_preimage, mem_prod]; exact and_comm
 rw [e, vep, Measure.prod_prod, volume_Icc] at h
 rw [Measure.map_apply tr_meas hS, Measure.smul_apply]
 simpa using h

lemma disc (l : ℝ) : volume {x : ℝ² | tr x < l} = Ж (π * max l 0) := by
 have h := congrArg (fun μ : Measure ℝ => μ (Iio l)) tr_map
 rw [Measure.map_apply tr_meas measurableSet_Iio, Measure.smul_apply, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, volume_Ioo, sub_zero] at h
 rw [ofm pi_pos.le, ofReal_max, ofReal_zero, max_eq_left (zero_le : 0 ≤ Ж l)]
 exact h

lemma clip (a b : ℝ) : |max (1 - a ^ 2) 0 - max (1 - b ^ 2) 0| ≤ 2 * |a - b| := by
 have e : ∀ a : ℝ, max (1 - a ^ 2) 0 = 1 - min |a| 1 ^ 2 := fun a => by
   rw [← sq_abs]
   rcases le_total |a| 1 with h | h
   · rw [min_eq_left h, max_eq_left]; nlinarith [abn a]
   · rw [min_eq_right h, max_eq_right] <;> nlinarith
 have q : ∀ a : ℝ, 0 ≤ min |a| 1 ∧ min |a| 1 ≤ 1 := fun a =>
   ⟨le_min (abn a) zero_le_one, min_le_right _ _⟩
 have l : |min |b| 1 - min |a| 1| ≤ |a - b| := by
   refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
   rw [sub_self, abs_zero, max_eq_left (abn _), abs_sub_comm a]
   exact abs_abs_sub_abs_le _ _
 rw [e, e, show 1 - min |a| 1 ^ 2 - (1 - min |b| 1 ^ 2) = (min |b| 1 + min |a| 1) * (min |b| 1 - min |a| 1) by ring, abs_mul]
 have := q a; have := q b
 exact mul_le_mul (abl.2 (by constructor <;> linarith)) l (abn _) (by norm_num)

lemma n_slice (a b : ℝ) : ∫⁻ x : ℝ², ‖n (x, a) - n (x, b)‖ₑ ≤ Ж (2 * π * |a - b|) := by
 have key : ∀ a b : ℝ, b ^ 2 ≤ a ^ 2 → ∫⁻ x : ℝ², ‖n (x, a) - n (x, b)‖ₑ ≤ Ж (2 * π * |a - b|) := by
   intro a b hab
   let D : ℝ → Set (ℝ²) := fun l => {x | tr x < l}
   have mD : ∀ l, MeasurableSet (D l) := fun l => measurableSet_lt tr_meas mco
   have sub : D (1 - a ^ 2) ⊆ D (1 - b ^ 2) := fun x hx => by
     have hx' : tr x < 1 - a ^ 2 := hx
     show tr x < 1 - b ^ 2
     linarith
   have e : ∀ x : ℝ², ‖n (x, a) - n (x, b)‖ₑ = (D (1 - b ^ 2) \ D (1 - a ^ 2)).indicator 1 x := by
     intro x
     have i : ∀ c, n (x, c) = if x ∈ D (1 - c ^ 2) then 1 else 0 := by
       intro c; unfold n nsq; simp only [D, tr, mem_ofPred_eq, lt_sub_iff_add_lt]
     rw [i, i]
     by_cases h1 : x ∈ D (1 - a ^ 2)
     · have h2 := sub h1
       rw [ion (fun h => h.2 h1)]
       simp [h1, h2]
     · by_cases h2 : x ∈ D (1 - b ^ 2)
       · rw [iom (show x ∈ D (1 - b ^ 2) \ D (1 - a ^ 2) from ⟨h2, h1⟩)]; simp [h1, h2]
       · rw [ion (fun h => h2 h.1)]; simp [h1, h2]
   simp_rw [e]
   rw [lintegral_indicator_one ((mD _).diff (mD _)), measure_sdiff sub (mD _).nullMeasurableSet (by rw [disc]; exact ofReal_ne_top), disc, disc, ← ofReal_sub _ (by pos)]
   refine ole ?_
   have := (abl.1 (clip a b)).1
   nlinarith [pi_pos]
 rcases le_total (b ^ 2) (a ^ 2) with h | h
 · exact key a b h
 · have := key b a h
   rw [abs_sub_comm] at this
   convert this using 3 with x
   rw [← enorm_neg, neg_sub]

lemma f_slice (h s z : ℝ) : ∫⁻ x : ℝ², ‖f h (sh s (x, z)) - f h (x, z)‖ₑ ≤ Ж (4 * π * |s|) := by
 have m : ∀ a b : ℝ, Measurable fun x : ℝ² => ‖n (x, a) - n (x, b)‖ₑ := fun a b =>
   ((n_meas.comp (by fun_prop)).sub (n_meas.comp (by fun_prop))).enorm
 calc _ ≤ ∫⁻ x : ℝ², (‖n (x, z + s - h) - n (x, z - h)‖ₑ + ‖n (x, z + s + h) - n (x, z + h)‖ₑ) := by
       refine lmo fun x => ?_
       unfold f sh
       dsimp only
       rw [show ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) by intros; ring]
       exact enorm_sub_le
   _ ≤ Ж (2 * π * |s|) + Ж (2 * π * |s|) := by
       rw [lal (m _ _)]
       refine add_le_add ((n_slice _ _).trans (le_of_eq ?_)) ((n_slice _ _).trans (le_of_eq ?_)) <;>
       · congr 3; ring
   _ = _ := by
       rw [← ofReal_add (by pos) (by pos)]; congr 1; ring

/-- The denominator as a function of the height. -/
def W (k : ℝ) (w : ℂ) (z : ℝ) : ℂ := (w - (k * z : ℝ))⁻¹

lemma W_meas (k : ℝ) (w : ℂ) : Measurable (W k w) := by unfold W; fun_prop

lemma loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (p0 : 0 < p) (hd : 1 ≤ Module.finrank ℝ E) (hp : p < Module.finrank ℝ E) {B : Set E} (hB : μ B < ⊤) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E, ∫⁻ x in B, Ж (‖y - x‖ ^ (-p)) ∂μ ≤ Ж C := by
 have m : Measurable fun x : E => ‖x‖ ^ (-p) := by fun_prop
 have fi : ∫⁻ x in Metric.ball (0 : E) 1, Ж (‖x‖ ^ (-p)) ∂μ < ⊤ := by
   have := (integrableOn_ball_of_norm_le_rpow (μ := μ) (f := fun x : E => ‖x‖ ^ (-p)) (C := 1) (r := 1) hd hp (ae_of_all _ fun x => by
       rw [one_mul, nea, abs_of_nonneg (by pos)]) m.aestronglyMeasurable).2
   refine lt_of_le_of_lt (le_of_eq (lcg fun x => ?_)) this
   rw [enorm_eq_ofReal (by pos)]
 set c := ∫⁻ x in Metric.ball (0 : E) 1, Ж (‖x‖ ^ (-p)) ∂μ
 have fin : c + μ B ≠ ⊤ := (add_lt_top.2 ⟨fi, hB⟩).ne
 refine ⟨(c + μ B).toReal, toReal_nonneg, fun y => ?_⟩
 rw [ofReal_toReal fin]
 have pt : ∀ x : E, Ж (‖y - x‖ ^ (-p)) ≤ (Metric.ball (0 : E) 1).indicator (fun x => Ж (‖x‖ ^ (-p))) (y - x) + 1 := by
   intro x
   by_cases h : y - x ∈ Metric.ball (0 : E) 1
   · rw [iom h]; exact le_self_add
   · rw [ion h, zero_add]
     rw [mem_ball_zero_iff, not_lt] at h
     exact ofReal_le_one.2 (rpow_le_one_of_one_le_of_nonpos h (by linarith))
 calc _ ≤ ∫⁻ x in B, ((Metric.ball (0 : E) 1).indicator (fun x => Ж (‖x‖ ^ (-p))) (y - x)
       + 1) ∂μ := lmo fun x => pt x
   _ = (∫⁻ x in B, (Metric.ball (0 : E) 1).indicator (fun x => Ж (‖x‖ ^ (-p))) (y - x) ∂μ) + μ B := by
       rw [lintegral_add_right _ mco]; simp
   _ ≤ (∫⁻ x, (Metric.ball (0 : E) 1).indicator (fun x => Ж (‖x‖ ^ (-p))) (y - x) ∂μ) + μ B := by gcongr; exact Measure.restrict_le_self
   _ = _ := by
       rw [lintegral_sub_left_eq_self (fun x => (Metric.ball (0 : E) 1).indicator (fun x => Ж (‖x‖ ^ (-p))) x) y, lii measurableSet_ball]

/-- The window of heights. -/
abbrev Tw : Set ℝ := Icc (-3) 3

lemma pw {p : ℝ} (p0 : 0 < p) (p1 : p < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, ∫⁻ z in Tw, Ж (|z - y| ^ (-p)) ≤ Ж C := by
 obtain ⟨C, C0, hC⟩ := loc (volume : Measure ℝ) p0 (by simp) (by simpa using p1) (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).measure_lt_top
 refine ⟨C, C0, fun y => ?_⟩
 simp_rw [abs_sub_comm _ y]
 exact hC y

lemma W_pt {k : ℝ} (k0 : 0 < k) {w : ℂ} (hw : 0 < w.im) {z : ℝ} (ne : z ≠ w.re / k) : ‖W k w z‖ ≤ (w.im ^ Ф * k ^ Б) * |z - w.re / k| ^ Б := by
 set x := w.re / k with hx
 have zx : 0 < |z - x| := abs_pos.2 (snz.2 ne)
 set N := ‖w - (k * z : ℝ)‖ with hN
 have N1 : w.im ≤ N := Core.im_le w _
 have N0 : 0 < N := hw.trans_le N1
 have N2 : k * |z - x| ≤ N := by
   have := Complex.abs_re_le_norm (w - (k * z : ℝ))
   refine le_trans (le_of_eq ?_) this
   rw [Complex.sub_re, Complex.ofReal_re, abs_sub_comm, show w.re = k * x by rw [hx]; field_simp, ← mul_sub, abs_mul, aop k0]
 unfold W
 rw [norm_inv, ← hN, mul_assoc, ← mul_rpow k0.le zx.le, Real.rpow_neg hw.le, Real.rpow_neg (by pos), ← mul_inv]
 refine inv_anti₀ (by pos) ?_
 calc _ ≤ N ^ (1 / 4 : ℝ) * N ^ Л := by gcongr
   _ = N := by rw [← Real.rpow_add N0]; norm_num

/-- The double absolute integral of the denominators with a weak singularity between them. -/
def JJ (k : ℝ) (w : ℂ) : ℝ≥0∞ := ∫⁻ z in Tw, ∫⁻ z' in Tw, Ж (|z - z'| ^ Г) * (‖W k w z‖ₑ * ‖W k w z'‖ₑ)

lemma young {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 < b) : a ^ Г * b ^ Б ≤ a ^ Ю + b ^ Ю := by
 rcases a0.eq_or_lt with h | a0
 · rw [← h, zero_rpow (by norm_num)]; simp; positivity
 rcases le_total a b with h | h
 · have : b ^ Б ≤ a ^ Б := rnp a0 h (by norm_num)
   calc _ ≤ a ^ Г * a ^ Б := by gcongr
     _ = a ^ Ю := by rw [← Real.rpow_add a0]; norm_num
     _ ≤ _ := le_add_of_nonneg_right (by pos)
 · have : a ^ Г ≤ b ^ Г := rnp b0 h (by norm_num)
   calc _ ≤ b ^ Г * b ^ Б := by gcongr
     _ = b ^ Ю := by rw [← Real.rpow_add b0]; norm_num
     _ ≤ _ := le_add_of_nonneg_left (by pos)

lemma ae_ne (x : ℝ) : ∀ᵐ z : ℝ, z ≠ x := by rw [ae_iff]; simp

lemma JJ_le {k : ℝ} (k0 : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 0 < w.im → JJ k w ≤ Ж (C / √w.im) := by
 obtain ⟨A, A0, hA⟩ := pw (p := 7 / 8) (by norm_num) (by norm_num)
 obtain ⟨B, B0, hB⟩ := pw (p := 3 / 4) (by norm_num) (by norm_num)
 refine ⟨k ^ Б * k ^ Б * (2 * A * B), by pos, fun w hw => ?_⟩
 set x := w.re / k with hx
 set c := w.im ^ Ф * k ^ Б with hc
 have c0 : 0 ≤ c := by pos
 have pt : ∀ z, z ≠ x → ‖W k w z‖ₑ ≤ Ж (c * |z - x| ^ Б) := by
   intro z hz
   rw [← ofReal_norm]; exact ole (W_pt k0 hw hz)
 have inner : ∀ z', ∫⁻ z in Tw, Ж (|z - z'| ^ Г) * ‖W k w z‖ₑ ≤ Ж (c * (2 * A)) := by
   intro z'
   calc _ ≤ ∫⁻ z in Tw, Ж c * (Ж (|z - z'| ^ Ю)
           + Ж (|z - x| ^ Ю)) := by
         refine lma (ae_restrict_of_ae ?_)
         filter_upwards [ae_ne x] with z hz
         have b0 : 0 < |z - x| := abs_pos.2 (snz.2 hz)
         calc _ ≤ Ж (|z - z'| ^ Г)
               * Ж (c * |z - x| ^ Б) := by gcongr; exact pt z hz
           _ = Ж (c * (|z - z'| ^ Г * |z - x| ^ Б)) := by
               rw [← ofm (by pos)]; congr 1; ring
           _ ≤ Ж (c * (|z - z'| ^ Ю + |z - x| ^ Ю)) := ole (mlm (young (abn _) b0) c0)
           _ = _ := by
               rw [ofm c0, ofReal_add (by pos) (by pos)]
     _ ≤ Ж c * (Ж A + Ж A) := by
         rw [lcm _ (by fun_prop), lal (by fun_prop)]
         gcongr
         · exact hA z'
         · exact hA x
     _ = _ := by rw [← ofReal_add A0 A0, ← ofm c0]; congr 1; ring
 have wm := (W_meas k w).enorm
 calc JJ k w = ∫⁻ z' in Tw, ∫⁻ z in Tw,
       Ж (|z - z'| ^ Г) * (‖W k w z‖ₑ * ‖W k w z'‖ₑ) := by
       unfold JJ
       refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
       exact Measurable.mul (by fun_prop) ((wm.comp m1).mul (wm.comp m2))
   _ = ∫⁻ z' in Tw, (∫⁻ z in Tw, Ж (|z - z'| ^ Г) * ‖W k w z‖ₑ) * ‖W k w z'‖ₑ := by
       refine lcg fun z' => ?_
       have g : Measurable fun z => Ж (|z - z'| ^ Г) * ‖W k w z‖ₑ := Measurable.mul (by fun_prop) wm
       rw [← lmc _ g]
       simp_rw [mul_assoc]
   _ ≤ ∫⁻ z' in Tw, Ж (c * (2 * A)) * Ж (c * |z' - x| ^ Б) := by
       refine lma (ae_restrict_of_ae ?_)
       filter_upwards [ae_ne x] with z' hz'
       exact mul_le_mul' (inner z') (pt z' hz')
   _ = Ж (c * (2 * A)) * (Ж c * ∫⁻ z' in Tw, Ж (|z' - x| ^ Б)) := by
       rw [lcm _ (by fun_prop)]
       congr 1
       rw [← lcm _ (by fun_prop)]
       exact lcg fun z' => ofm c0
   _ ≤ Ж (c * (2 * A)) * (Ж c * Ж B) := by
       gcongr; exact hB x
   _ = _ := by
       rw [← ofm c0, ← ofm (by pos)]
       congr 1
       have q : w.im ^ Ф * w.im ^ Ф = (√w.im)⁻¹ := by
         rw [← Real.rpow_add hw, sqrt_eq_rpow, ← Real.rpow_neg hw.le]; norm_num
       rw [div_eq_mul_inv, ← q, hc]
       generalize w.im ^ Ф = a
       ring

/-- The kernel without its factor `4π`; `m = 0` is the bare Coulomb case. -/
def K (m : ℝ) (q : P) : ℝ := 1 / (nsq q + m ^ 2)

lemma nsq_nonneg (q : P) : 0 ≤ nsq q := by unfold nsq; positivity
lemma K_meas (m : ℝ) : Measurable (K m) := mco.div (nsq_meas.add_const _)
lemma K_nonneg (m : ℝ) (q : P) : 0 ≤ K m q := by
 have := nsq_nonneg q; unfold K; positivity
lemma K_even (m : ℝ) (q q' : P) : K m (q - q') = K m (q' - q) := by
 unfold K nsq; simp only [Prod.fst_sub, Prod.snd_sub]; congr 2; ring
lemma K_enorm (m : ℝ) (q : P) : ‖K m q‖ₑ = Ж (K m q) := enorm_eq_ofReal (K_nonneg m q)

lemma sq_le_nsq (q : P) : ‖q‖ ^ 2 ≤ nsq q := by
 have h : ‖q‖ ≤ √(nsq q) := by
   unfold nsq
   refine max_le (max_le ?_ ?_) ?_ <;> rw [nea] <;> apply abs_le_sqrt <;>
     nlinarith [sq_nonneg q.1.1, sq_nonneg q.1.2, sq_nonneg q.2]
 calc _ ≤ √(nsq q) ^ 2 := pow_le_pow_left₀ (nng _) h 2
   _ = _ := sq_sqrt (nsq_nonneg q)

/-- The square that carries the transverse slices. -/
def Sq : Set (ℝ²) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

lemma Sq_fin : volume Sq < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top

lemma slice_K : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℝ) (x : ℝ²) (z z' : ℝ), z ≠ z' → ∫⁻ x' in Sq, Ж (K m ((x, z) - (x', z'))) ≤ Ж (C * |z - z'| ^ Г) := by
 obtain ⟨C, C0, hC⟩ := loc (volume : Measure (ℝ²)) (p := 15 / 8) (by norm_num) (by simp) (by simp; norm_num) Sq_fin
 refine ⟨C, C0, fun m x z z' ne => ?_⟩
 have b0 : 0 < |z - z'| := abs_pos.2 (snz.2 ne)
 have m1 : Measurable fun x' : ℝ² => Ж (‖x - x'‖ ^ (-(15 / 8) : ℝ)) := by fun_prop
 calc _ ≤ ∫⁻ x' in Sq, Ж (‖x - x'‖ ^ (-(15 / 8) : ℝ))
       * Ж (|z - z'| ^ Г) := by
       refine lma (ae_restrict_of_ae ?_)
       have : ∀ᵐ x' : ℝ², x' ≠ x := by
         rw [ae_iff]; simp
       filter_upwards [this] with x' hx'
       have a0 : 0 < ‖x - x'‖ := norm_pos_iff.2 (snz.2 (Ne.symm hx'))
       rw [← ofm (by pos)]
       refine ole ?_
       set N := max ‖x - x'‖ |z - z'| with hN
       have N0 : 0 < N := lt_max_of_lt_left a0
       have n1 : N ^ 2 ≤ nsq ((x, z) - (x', z')) := sq_le_nsq ((x, z) - (x', z'))
       unfold K
       calc _ ≤ 1 / N ^ 2 := one_div_le_one_div_of_le (by pos) (by linarith [sq_nonneg m])
         _ = N ^ (-(15 / 8) : ℝ) * N ^ Г := by
             rw [← Real.rpow_add N0, one_div, ← Real.rpow_natCast, ← Real.rpow_neg N0.le]; norm_num
         _ ≤ _ := by
             have a1 := rnp a0 (le_max_left ‖x - x'‖ |z - z'|) (show (-(15 / 8) : ℝ) ≤ 0 by norm_num)
             have a2 := rnp b0 (le_max_right ‖x - x'‖ |z - z'|) (show (-(1 / 8) : ℝ) ≤ 0 by norm_num)
             exact mul_le_mul a1 a2 (by pos) (by pos)
   _ ≤ Ж C * Ж (|z - z'| ^ Г) := by
       rw [lmc _ m1]
       gcongr; exact hC x
   _ = _ := (ofm C0).symm

/-- The box that carries `f` and its shifts. -/
def Bx : Set P := Sq ×ˢ Tw

lemma Bx_fin : volume Bx < ⊤ := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).measure_lt_top

instance : (volume : Measure P).IsAddHaarMeasure := inferInstanceAs ((volume : Measure (ℝ²)).prod (volume : Measure ℝ)).IsAddHaarMeasure

lemma box_K : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℝ) (q : P), ∫⁻ q' in Bx, Ж (K m (q - q')) ≤ Ж C := by
 obtain ⟨C, C0, hC⟩ := loc (volume : Measure P) (p := 2) (by norm_num) (by simp) (by simp; norm_num) Bx_fin
 refine ⟨C, C0, fun m q => le_trans (lma (ae_restrict_of_ae ?_)) (hC q)⟩
 have : ∀ᵐ x' : P, x' ≠ q := by rw [ae_iff]; simp
 filter_upwards [this] with q' hq'
 refine ole ?_
 have a0 : 0 < ‖q - q'‖ := norm_pos_iff.2 (snz.2 (Ne.symm hq'))
 unfold K
 rw [Real.rpow_neg a0.le, ← one_div, Real.rpow_two]
 exact one_div_le_one_div_of_le (by pos) (by linarith [sq_nonneg m, sq_le_nsq (q - q')])

lemma pair_slice {C : ℝ} (hC : ∀ (m : ℝ) (x : ℝ²) (z z' : ℝ), z ≠ z' → ∫⁻ x' in Sq, Ж (K m ((x, z) - (x', z'))) ≤ Ж (C * |z - z'| ^ Г)) {u v : ℝ² → ℝ≥0∞} (um : Measurable u) {c : ℝ≥0∞} (hu : ∫⁻ x, u x ≤ c) (hv : ∀ x, v x ≤ 1) (hv0 : ∀ x ∉ Sq, v x = 0) (m : ℝ) {z z' : ℝ} (ne : z ≠ z') : ∫⁻ x, ∫⁻ x', u x * v x' * ‖K m ((x, z) - (x', z'))‖ₑ ≤ c * Ж (C * |z - z'| ^ Г) := by
 calc _ ≤ ∫⁻ x, u x * Ж (C * |z - z'| ^ Г) := by
       refine lmo fun x => ?_
       have km : Measurable fun x' : ℝ² => Ж (K m ((x, z) - (x', z'))) := ((K_meas m).comp (by fun_prop)).ennreal_ofReal
       calc _ ≤ ∫⁻ x', u x * Sq.indicator (fun x' => Ж (K m ((x, z) - (x', z')))) x' := by
             refine lmo fun x' => ?_
             dsimp only
             rw [mul_assoc, K_enorm]
             gcongr
             by_cases h : x' ∈ Sq
             · rw [iom h]; exact mul_le_of_le_one_left' (hv x')
             · rw [hv0 x' h, zero_mul]; exact bot_le
         _ = u x * ∫⁻ x' in Sq, Ж (K m ((x, z) - (x', z'))) := by
             have Sm : MeasurableSet Sq := mIc.prod mIc
             rw [lcm _ (km.indicator Sm), lii Sm]
         _ ≤ _ := by gcongr; exact hC m x z z' ne
   _ = (∫⁻ x, u x) * Ж (C * |z - z'| ^ Г) := lmc _ um
   _ ≤ _ := by gcongr

lemma Sq_meas : MeasurableSet Sq := mIc.prod mIc
lemma Bx_meas : MeasurableSet Bx := Sq_meas.prod mIc

lemma f_off {h : ℝ} (h0 : 0 < h) (h1 : h < 1) {q : P} (hq : q.1 ∉ Sq ∨ 2 ≤ |q.2|) : f h q = 0 := by
 rcases hq with hq | hq
 · apply f_zero h0 h1
   by_contra hc
   push Not at hc
   exact hq ⟨abl.1 hc.1.le, abl.1 hc.2.1.le⟩
 · exact f_zero h0 h1 (Or.inr (Or.inr hq))

lemma f_offB {h : ℝ} (h0 : 0 < h) (h1 : h < 1) {q : P} (hq : q ∉ Bx) : f h q = 0 := by
 apply f_off h0 h1
 by_contra hc
 push Not at hc
 exact hq ⟨hc.1, by have := abs_lt.1 hc.2; exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩

lemma f_enorm (h : ℝ) (q : P) : ‖f h q‖ₑ ≤ 1 := by
 rw [← ofReal_norm]; exact ofReal_le_one.2 (by rw [nea]; exact f_abs h q)

lemma f_int {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : Integrable (f h) := by
 have : IntegrableOn (f h) Bx := by
   refine Measure.integrableOn_of_bounded Bx_fin.ne (f_meas h).aestronglyMeasurable (M := 1) (ae_of_all _ fun q => ?_)
   rw [nea]; exact f_abs h q
 exact (integrableOn_iff_integrable_of_support_subset fun q hq => by
   by_contra hc; exact hq (f_offB h0 h1 hc)).1 this

lemma sh_add (s : ℝ) (q : P) : sh s q = q + ((0, 0), s) := by
 unfold sh; ext <;> simp
lemma sh_mp (s : ℝ) : MeasurePreserving (sh s) (volume : Measure P) volume := (MeasurePreserving.id (volume : Measure (ℝ²))).prod (measurePreserving_add_right volume s)
lemma sh_me (s : ℝ) : MeasurableEmbedding (sh s) := by
 have : sh s = fun q => q + ((0, 0), s) := funext (sh_add s)
 rw [this]; exact measurableEmbedding_addRight _
lemma sh_sub (s : ℝ) (q q' : P) : sh s q - sh s q' = q - q' := by
 rw [sh_add, sh_add]; abel
lemma W_sh (k s : ℝ) (w : ℂ) (z : ℝ) : W k (w + k * s) (z + s) = W k w z := by
 unfold W; congr 1; push_cast; ring
lemma W_bd {k : ℝ} {w : ℂ} (hw : 0 < w.im) (z : ℝ) : ‖W k w z‖ ≤ w.im⁻¹ := Core.inv_le hw _

lemma far {z s : ℝ} (s1 : |s| ≤ 1) (hz : 3 < |z|) : 2 ≤ |z + s| := by
 have := abs_sub_abs_le_abs_sub z (-s)
 rw [sub_neg_eq_add, abs_neg] at this
 linarith

lemma gK_lint {g : P → ℝ} (g1 : ∀ q, ‖g q‖ₑ ≤ 1) (g0 : ∀ q ∉ Bx, g q = 0) {C m : ℝ} (hC : ∀ (m : ℝ) (q : P), ∫⁻ q' in Bx, Ж (K m (q - q')) ≤ Ж C) (q : P) : ∫⁻ q', ‖g q' * K m (q - q')‖ₑ ≤ Ж C := by
 refine le_trans ?_ (hC m q)
 rw [← lii Bx_meas]
 refine lmo fun q' => ?_
 by_cases hq : q' ∈ Bx
 · rw [iom hq, enorm_mul, K_enorm]
   exact mul_le_of_le_one_left' (g1 q')
 · rw [g0 q' hq]; simp

lemma fK_meas (h m : ℝ) (q : P) : Measurable fun q' => f h q' * K m (q - q') := (f_meas h).mul ((K_meas m).comp (mco.sub measurable_id))

lemma F_int {h m : ℝ} (h0 : 0 < h) (h1 : h < 1) (q : P) : Integrable fun q' => f h q' * K m (q - q') := by
 obtain ⟨C, _, hC⟩ := box_K
 exact ⟨(fK_meas h m q).aestronglyMeasurable, (gK_lint (f_enorm h) (fun _ => f_offB h0 h1) hC q).trans_lt ofReal_lt_top⟩

/-- The potential of `f`. -/
def F (h m : ℝ) (q : P) : ℝ := ∫ q', f h q' * K m (q - q')

lemma F_meas (h m : ℝ) : Measurable (F h m) := by
 have : Measurable fun r : P × P => f h r.2 * K m (r.1 - r.2) := ((f_meas h).comp m2).mul ((K_meas m).comp (m1.sub m2))
 exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma F_abs {h m : ℝ} (h0 : 0 < h) (h1 : h < 1) : ∃ C, 0 ≤ C ∧ ∀ q : P, |F h m q| ≤ C := by
 obtain ⟨C, C0, hC⟩ := box_K
 refine ⟨C, C0, fun q => ?_⟩
 have := (eil fun q' => f h q' * K m (q - q')).trans (gK_lint (m := m) (f_enorm h) (fun _ => f_offB h0 h1) hC q)
 rwa [← ofReal_norm, oli C0, nea] at this

end R12.E12B.Geo
end

#print axioms R12.E12B.Geo.slice_K