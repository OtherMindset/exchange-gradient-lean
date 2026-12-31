import LongTable.P_myb63fb2_nts94n

/-!
Exchange gradient, file 4 of 4: the first-order exchange response at real frequency, `ω + i0⁺`, exists for
small `ω` and tends to the static value, for the bare Coulomb interaction (`m = 0`) and for every screening
`m ≥ 0`, at each `0 < k < 2`. No sector condition.

Every definition used in the statements of `boundary_extension` and `real_frequency_limit` is in the last
section of this file; the imports serve the proofs. `Pi1 k m w` transcribes the integral of Eq. (4) of
arXiv:1506.08342v2 (static3.tex, lines 160-171, read r-myb3nyui-1zdjc7) with mass = ħ = e² = k_F = 1, the
wave vector along the third axis, `ω + i0⁺` replaced by a complex `w` with `Im w > 0`, and the interaction
`4π/(|p|²+m²)`; the source has `m = 0`. Not machine-checked: that Eq. (4) is the sum of the exchange
diagrams, and that the limit equals the closed form Eq. (3).
-/

noncomputable section
open MeasureTheory Set Filter Topology Complex
namespace R12.E12B.Core

lemma holo {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : α → ℝ} (hφ : Integrable φ μ) {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ (fun w : ℂ => ∫ p, (φ p : ℂ) * ((w - a p)⁻¹ * (w - b p)⁻¹) ∂μ) w := by
 set e := w.im / 2 with he
 have e0 : 0 < e := by positivity
 have im : ∀ x ∈ Metric.ball w e, e < x.im := by
   intro x hx
   have h1 : |(x - w).im| ≤ ‖x - w‖ := Complex.abs_im_le_norm _
   rw [Metric.mem_ball, dist_eq_norm] at hx
   have h2 := (abs_lt.1 (h1.trans_lt hx)).1
   simp only [Complex.sub_im] at h2
   linarith
 have ms : ∀ x : ℂ, Measurable fun p => (x - a p)⁻¹ * (x - b p)⁻¹ := fun x => by fun_prop
 refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun (w : ℂ) p => (φ p : ℂ) * ((w - a p)⁻¹ * (w - b p)⁻¹)) (F' := fun (w : ℂ) p => (φ p : ℂ) * (-((w - a p) ^ 2)⁻¹ * (w - b p)⁻¹ + (w - a p)⁻¹ * -((w - b p) ^ 2)⁻¹)) (bound := fun p => |φ p| * (e⁻¹ ^ 2 * e⁻¹ + e⁻¹ * e⁻¹ ^ 2)) (x₀ := w) (Metric.ball_mem_nhds w e0) ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
 · exact Eventually.of_forall fun x =>
     (hφ.1.aemeasurable.complex_ofReal.mul (ms x).aemeasurable).aestronglyMeasurable
 · refine hφ.ofReal.mul_bdd (c := e⁻¹ * e⁻¹) (ms w).aestronglyMeasurable (ae_of_all _ fun p => ?_)
   rw [norm_mul]
   have q := im w (Metric.mem_ball_self e0)
   have := inv_anti₀ e0 q.le
   exact mul_le_mul ((inv_le hw _).trans this) ((inv_le hw _).trans this) (norm_nonneg _) (inv_nonneg.2 e0.le)
 · refine (hφ.1.aemeasurable.complex_ofReal.mul ?_).aestronglyMeasurable
   exact Measurable.aemeasurable (by fun_prop)
 · refine ae_of_all _ fun p x hx => ?_
   have q := im x hx
   have x0 := e0.trans q
   have i := inv_anti₀ e0 q.le
   have A := (inv_le x0 (a p)).trans i
   have B := (inv_le x0 (b p)).trans i
   have ei := inv_nonneg.2 e0.le
   rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
   refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
   · rw [norm_mul, norm_neg, ← inv_pow, norm_pow]
     exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) A 2) B (norm_nonneg _) (by positivity)
   · rw [norm_mul, norm_neg, ← inv_pow, norm_pow]
     exact mul_le_mul A (pow_le_pow_left₀ (norm_nonneg _) B 2) (by positivity) ei
 · exact (hφ.abs).mul_const _
 · refine ae_of_all _ fun p x hx => ?_
   have x0 := e0.trans (im x hx)
   have d : ∀ c : ℝ, HasDerivAt (fun x : ℂ => (x - c)⁻¹) (-((x - c) ^ 2)⁻¹) x := by
     intro c
     have := ((hasDerivAt_id x).sub_const (c : ℂ)).inv (ne x0 c)
     exact this.congr_deriv (by simp [neg_div])
   exact ((d (a p)).mul (d (b p))).const_mul _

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
local notation "Л" => (3 / 4 : ℝ)
local notation "Ф" => (-(1 / 4) : ℝ)

lemma one_dim {k ρ A : ℝ} (k0 : 0 < k) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1) (A0 : 0 ≤ A) {D : ℝ → ℝ} (Dm : Measurable D) (b1 : ∀ z, |D z| ≤ A) (b2 : ∀ z, 3 < |z| → D z = 0) (b3 : ∀ z x, |z| ≤ ρ → |x| ≤ ρ → |D z - D x| ≤ A * |z - x| ^ Л) {B : ℝ} (hB : ∀ y : ℝ, ∫⁻ z in Tw, Ж (|z - y| ^ Б) ≤ Ж B) (B0 : 0 ≤ B) {w : ℂ} (hw : 0 < w.im) (hn : ‖w‖ ≤ k * ρ / 2) : ‖∫ z, (D z : ℂ) * (W k w z * W k w z)‖ ≤ A * (k ^ (-(3 / 2) : ℝ) * B / √w.im + 4 / (k ^ 2 * ρ) + 6 * (2 / (k * ρ)) ^ 2) := by
 set x0 := w.re / k with hx
 have x1 : |x0| ≤ ρ := by
   rw [hx, abs_div, aop k0, div_le_iff₀ k0]
   have := Complex.abs_re_le_norm w
   nlinarith
 have wm := W_meas k w
 set S := Icc (-ρ) ρ
 set T := Icc (-3 : ℝ) 3
 have ST : S ⊆ T := Icc_subset_Icc (by linarith) (by linarith)
 set c := k ^ (-(3 / 2) : ℝ) / √w.im with hc
 have c0 : 0 ≤ c := by pos
 have Wp : ∀ z, z ≠ x0 → |z - x0| ^ Л * ‖W k w z * W k w z‖ ≤ c * |z - x0| ^ Б := by
   intro z hz
   have y0 : 0 < |z - x0| := abs_pos.2 (snz.2 hz)
   have q := W_pt k0 hw hz
   rw [norm_mul]
   calc _ ≤ |z - x0| ^ Л * ((w.im ^ Ф * k ^ Б) * |z - x0| ^ Б
         * ((w.im ^ Ф * k ^ Б) * |z - x0| ^ Б)) := by gcongr
     _ = (w.im ^ Ф * w.im ^ Ф) * (k ^ Б * k ^ Б) * (|z - x0| ^ Л * |z - x0| ^ Б) * |z - x0| ^ Б := by ring
     _ = _ := by
         have t1 : w.im ^ Ф * w.im ^ Ф = (√w.im)⁻¹ := by
           rw [← Real.rpow_add hw, sqrt_eq_rpow, ← Real.rpow_neg hw.le]; norm_num
         have t2 : k ^ Б * k ^ Б = k ^ (-(3 / 2) : ℝ) := by
           rw [← Real.rpow_add k0]; norm_num
         have t3 : |z - x0| ^ Л * |z - x0| ^ Б = 1 := by
           rw [← Real.rpow_add y0]; norm_num
         rw [t1, t2, t3, hc]; ring
 have pi1 : IntegrableOn (fun z => |z - x0| ^ Б) T := by
   refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
   refine lt_of_le_of_lt (le_of_eq (lcg fun z => ?_)) ((hB x0).trans_lt ofReal_lt_top)
   exact enorm_eq_ofReal (by pos)
 have pi2 : ∫ z in T, |z - x0| ^ Б ≤ B := by
   rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => by pos) pi1.1]
   exact toReal_le_of_le_ofReal B0 (hB x0)
 have WW : ∀ z, ‖W k w z * W k w z‖ ≤ w.im⁻¹ * w.im⁻¹ := fun z => by
   rw [norm_mul]; exact mul_le_mul (W_bd hw _) (W_bd hw _) (nng _) (ing.2 hw.le)
 have full : ∀ {g : ℝ → ℂ}, Measurable g → ∀ B, (∀ z, ‖g z‖ ≤ B) → IntegrableOn g T := by
   intro g gm B hB
   exact Measure.integrableOn_of_bounded isCompact_Icc.measure_lt_top.ne gm.aestronglyMeasurable (M := B) (ae_of_all _ hB)
 have wwm : Measurable fun z => W k w z * W k w z := wm.mul wm
 have dc : ∀ z, ‖(D z : ℂ)‖ ≤ A := fun z => by
   rw [cnr, nea]; exact b1 z
 have im : Measurable fun z => (D z : ℂ) * (W k w z * W k w z) := (Complex.measurable_ofReal.comp Dm).mul wwm
 have ib : ∀ z, ‖(D z : ℂ) * (W k w z * W k w z)‖ ≤ A * (w.im⁻¹ * w.im⁻¹) := fun z => by
   rw [norm_mul]; exact mul_le_mul (dc z) (WW z) (nng _) A0
 have iT := full im _ ib
 have e1 : ∫ z, (D z : ℂ) * (W k w z * W k w z) = ∫ z in T, (D z : ℂ) * (W k w z * W k w z) := by
   rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
   intro z hz
   rw [b2 z (by by_contra hc; exact hz (abl.1 (not_lt.1 hc)))]; simp
 have e2 := integral_inter_add_sdiff (μ := volume) (s := T) (t := S) mIc iT
 rw [inter_eq_self_of_subset_right ST] at e2
 have iS : IntegrableOn (fun z => (D x0 : ℂ) * (W k w z * W k w z)) S := ((full wwm _ WW).mono_set ST).const_mul _
 have e3 : ∫ z in S, (D z : ℂ) * (W k w z * W k w z) = (∫ z in S, ((D z - D x0 : ℝ) : ℂ) * (W k w z * W k w z)) + (D x0 : ℂ) * ∫ z in S, W k w z * W k w z := by
   rw [← icm, ← integral_add ?_ iS]
   · refine setIntegral_congr_fun mIc fun z _ => ?_
     push_cast; ring
   · refine ((iT.mono_set ST).sub iS).congr (ae_of_all _ fun z => ?_)
     simp only [Pi.sub_apply]; push_cast; ring
 have p1 : ‖∫ z in S, ((D z - D x0 : ℝ) : ℂ) * (W k w z * W k w z)‖ ≤ A * (c * B) := by
   calc _ ≤ ∫ z in S, A * (c * |z - x0| ^ Б) := by
         refine norm_integral_le_of_norm_le (((pi1.mono_set ST).const_mul _).const_mul _) ((ae_restrict_iff' mIc).2 ?_)
         filter_upwards [ae_ne x0] with z hne hz
         rw [norm_mul, cnr, nea]
         calc _ ≤ A * |z - x0| ^ Л * ‖W k w z * W k w z‖ :=
               mul_le_mul_of_nonneg_right (b3 z x0 (abl.2 hz) x1) (nng _)
           _ ≤ _ := by rw [mul_assoc]; exact mlm (Wp z hne) A0
     _ ≤ ∫ z in T, A * (c * |z - x0| ^ Б) := setIntegral_mono_set ((pi1.const_mul _).const_mul _) (ae_of_all _ fun z => by pos) (Eventually.of_forall fun _ h => ST h)
     _ ≤ _ := by
         rw [icm, icm]
         gcongr
 have p2 : ‖(D x0 : ℂ) * ∫ z in S, W k w z * W k w z‖ ≤ A * (4 / (k ^ 2 * ρ)) := by
   rw [norm_mul]; exact mul_le_mul (dc _) (W_sq k0 ρ0 hw hn) (nng _) A0
 have p3 : ‖∫ z in T \ S, (D z : ℂ) * (W k w z * W k w z)‖ ≤ A * (6 * (2 / (k * ρ)) ^ 2) := by
   have fin : volume (T \ S) < ⊤ := (measure_mono sdiff_subset).trans_lt isCompact_Icc.measure_lt_top
   have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := T \ S) fin (f := fun z => (D z : ℂ) * (W k w z * W k w z)) (C := A * (2 / (k * ρ)) ^ 2) (fun z hz => by
       have far : ρ ≤ |z| := by
         by_contra hc; exact hz.2 (abl.1 (not_le.1 hc).le)
       have := W_far k0 ρ0 hn far
       rw [norm_mul, norm_mul, pow_two]
       exact mul_le_mul (dc z) (mul_le_mul this this (nng _) (by pos)) (by pos) A0)
   refine this.trans ?_
   have v : volume.real (T \ S) ≤ 6 := by
     calc _ ≤ volume.real T := measureReal_mono sdiff_subset isCompact_Icc.measure_lt_top.ne
       _ = 6 := by simp only [T, volume_real_Icc]; norm_num
   calc _ ≤ A * (2 / (k * ρ)) ^ 2 * 6 := mlm v (by pos)
     _ = _ := by ring
 rw [e1, ← e2, e3]
 calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add p1 p2)) p3)
   _ = _ := by rw [hc]; ring

/-- The single term. -/
def At (h m k : ℝ) (w : ℂ) : ℂ := ∫ q : P, ((f h q * F h m q : ℝ) : ℂ) * (W k w q.2 * W k w q.2)

lemma fF_int {h m : ℝ} (h0 : 0 < h) (h1 : h < 1) : Integrable fun q => f h q * F h m q := by
 obtain ⟨C, _, hC⟩ := F_abs (m := m) h0 h1
 exact (f_int h0 h1).mul_bdd (c := C) (F_meas h m).aestronglyMeasurable (ae_of_all _ fun x => by rw [nea]; exact hC _)

lemma At_int {h m k : ℝ} (h0 : 0 < h) (h1 : h < 1) {w : ℂ} (hw : 0 < w.im) : Integrable fun q : P => ((f h q * F h m q : ℝ) : ℂ) * (W k w q.2 * W k w q.2) := (fF_int h0 h1).ofReal.mul_bdd (c := w.im⁻¹ * w.im⁻¹) (((W_meas k w).mul (W_meas k w)).comp m2).aestronglyMeasurable (ae_of_all _ fun q => by
     rw [norm_mul]
     exact mul_le_mul (W_bd hw _) (W_bd hw _) (nng _) (ing.2 hw.le))

lemma At_eq {h m k : ℝ} (h0 : 0 < h) (h1 : h < 1) {w : ℂ} (hw : 0 < w.im) : At h m k w = ∫ z, (av h m z : ℂ) * (W k w z * W k w z) ∧ Integrable fun z => (av h m z : ℂ) * (W k w z * W k w z) := by
 have i := At_int (m := m) (k := k) h0 h1 hw
 have e : ∀ z, ∫ x : ℝ², ((f h (x, z) * F h m (x, z) : ℝ) : ℂ) * (W k w z * W k w z) = (av h m z : ℂ) * (W k w z * W k w z) := fun z => by
   rw [integral_mul_const, integral_complex_ofReal]; rfl
 exact ⟨(integral_prod_symm _ i).trans (ica (ae_of_all _ e)), i.integral_prod_right.congr (ae_of_all _ e)⟩

lemma At_shift {h k : ℝ} (h0 : 0 < h) (h1 : h < 1) (k0 : 0 < k) : ∃ C, 0 ≤ C ∧ ∀ (m s : ℝ) (w : ℂ), 0 ≤ m → |s| ≤ (1 - h) / 4 → 0 < w.im → w.im ≤ 1 → ‖w‖ ≤ k * ((1 - h) / 4) / 2 → ‖At h m k (w + k * s) - At h m k w‖ ≤ C * |s| / √w.im := by
 obtain ⟨C1, c1, H1⟩ := av_shift h0 h1
 obtain ⟨C2, c2, H2⟩ := av_second h0 h1
 obtain ⟨B, B0, hB⟩ := pw (p := 3 / 4) (by norm_num) (by norm_num)
 set ρ := (1 - h) / 4 with hρ
 have ρ0 : 0 < ρ := by rw [hρ]; linarith
 have ρ1 : ρ ≤ 1 := by rw [hρ]; linarith
 refine ⟨(C1 + C2) * (k ^ (-(3 / 2) : ℝ) * B + 4 / (k ^ 2 * ρ) + 6 * (2 / (k * ρ)) ^ 2), by pos, fun m s w m0 hs hw hi hn => ?_⟩
 have hw' : 0 < (w + k * s).im := by simpa using hw
 have e : At h m k (w + k * s) = ∫ z, (av h m (z + s) : ℂ) * (W k w z * W k w z) := by
   rw [(At_eq h0 h1 hw').1, ← integral_add_right_eq_self _ s]
   simp_rw [W_sh]
 have i1 : Integrable fun z => (av h m (z + s) : ℂ) * (W k w z * W k w z) := by
   have := (At_eq (m := m) (k := k) h0 h1 hw').2.comp_add_right s
   simp only [W_sh] at this
   exact this
 rw [e, (At_eq h0 h1 hw).1, ← isu i1 (At_eq h0 h1 hw).2]
 have e2 : ∀ z, (av h m (z + s) : ℂ) * (W k w z * W k w z) - (av h m z : ℂ) * (W k w z * W k w z) = ((av h m (z + s) - av h m z : ℝ) : ℂ) * (W k w z * W k w z) := by
   intro z; push_cast; ring
 simp_rw [e2]
 have a0 : 0 ≤ (C1 + C2) * |s| := by pos
 have := one_dim (A := (C1 + C2) * |s|) (D := fun z => av h m (z + s) - av h m z) k0 ρ0 ρ1 a0 (((av_meas h m).comp (measurable_add_const s)).sub (av_meas h m)) (fun z => (H1 m s z (hs.trans ρ1)).trans (mul_le_mul_of_nonneg_right (by linarith) (abn _))) (fun z hz => by
     rw [av_zero h0 h1 (far (hs.trans ρ1) hz), av_zero h0 h1 (by linarith), sub_self])
   (fun z x hz hx => by
     have t : ∀ y : ℝ, |y| ≤ ρ → |y| ≤ (1 - h) / 2 ∧ |y + s| ≤ (1 - h) / 2 := fun y hy =>
       ⟨by linarith, (abs_add_le _ _).trans (by linarith)⟩
     refine (H2 m z x s m0 (t z hz).1 (t z hz).2 (t x hx).1 (t x hx).2).trans ?_
     gcongr; linarith) hB B0 hw hn
 refine this.trans ?_
 have s0 : 0 < √w.im := sqrt_pos.2 hw
 have s1 : 1 ≤ 1 / √w.im := by rw [le_div_iff₀ s0, one_mul]; exact sqrt_le_one.2 hi
 have q1 : 0 ≤ 4 / (k ^ 2 * ρ) + 6 * (2 / (k * ρ)) ^ 2 := by pos
 rw [show (C1 + C2) * (k ^ (-(3 / 2) : ℝ) * B + 4 / (k ^ 2 * ρ) + 6 * (2 / (k * ρ)) ^ 2) * |s| / √w.im = (C1 + C2) * |s| * (k ^ (-(3 / 2) : ℝ) * B / √w.im + (4 / (k ^ 2 * ρ) + 6 * (2 / (k * ρ)) ^ 2) * (1 / √w.im)) by ring]
 refine mlm ?_ a0
 have := mlm s1 q1
 linarith

end R12.E12B.Geo
end

open MeasureTheory Set Filter Topology
open scoped ENNReal
open R12.E12B.Geo (W JJ At Bt ph F K sh)

noncomputable section
namespace R12.E12B.Final

/-- Momentum space, the third component along the wave vector. -/
abbrev P := (ℝ × ℝ) × ℝ
/-- `|p|²`. -/
def nsq (p : P) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
/-- Occupation at zero temperature, `k_F = 1`. -/
def n (p : P) : ℝ := if nsq p < 1 then 1 else 0
/-- Energy `p²/2`. -/
def en (p : P) : ℝ := nsq p / 2
/-- `p + k`. -/
def up (k : ℝ) (p : P) : P := (p.1, p.2 + k)
/-- The interaction, `m` the screening wave number; `m = 0` is the bare Coulomb interaction. -/
def v (m : ℝ) (p : P) : ℝ := 4 * Real.pi / (nsq p + m ^ 2)
/-- The unsplit integrand. -/
def Ig (k m : ℝ) (w : ℂ) (p p' : P) : ℂ := ((v m (p - p') * ((n p - n (up k p)) * (n p' - n (up k p'))) : ℝ) : ℂ) / (w + en p - en (up k p)) * (1 / (w + en p - en (up k p)) - 1 / (w + en p' - en (up k p')))
/-- The first-order exchange response at complex frequency `w`. -/
def Pi1 (k m : ℝ) (w : ℂ) : ℂ := 2 * ∫ p : P, ∫ p' : P, 1 / ((2 * Real.pi) ^ 3 * (2 * Real.pi) ^ 3) * Ig k m w p p'

lemma Ig_shift (k m : ℝ) (w : ℂ) (q q' : P) : Ig k m w (q + ((0, 0), -(k / 2))) (q' + ((0, 0), -(k / 2))) = 4 * Real.pi * (((Geo.f (k / 2) q * (Geo.f (k / 2) q' * K m (q - q')) : ℝ) : ℂ) * (W k w q.2 * W k w q.2) - (ph (k / 2) m (q, q') : ℂ) * (W k w q.2 * W k w q'.2)) := by
 have d : ∀ q : P, w + en (q + ((0, 0), -(k / 2))) - en (up k (q + ((0, 0), -(k / 2)))) = w - (k * q.2 : ℝ) := by
   intro q
   rw [add_sub_assoc, ← Complex.ofReal_sub, sub_eq_add_neg w, ← Complex.ofReal_neg]
   congr 2
   simp only [en, nsq, up, Prod.fst_add, Prod.snd_add]; ring
 have f : ∀ q : P, n (q + ((0, 0), -(k / 2))) - n (up k (q + ((0, 0), -(k / 2)))) = Geo.f (k / 2) q := by
   intro q
   unfold Geo.f Geo.n n Geo.nsq nsq up
   simp only [Prod.fst_add, Prod.snd_add, add_zero]
   rw [show q.2 + -(k / 2) + k = q.2 + k / 2 by ring, ← sub_eq_add_neg]
 have u : v m (q + ((0, 0), -(k / 2)) - (q' + ((0, 0), -(k / 2)))) = 4 * Real.pi * K m (q - q') := by
   rw [add_sub_add_right_eq_sub]
   unfold v K Geo.nsq nsq
   rw [mul_one_div]
 unfold Ig ph W
 rw [d, d, f, f, u]
 push_cast
 simp only [div_eq_mul_inv]
 ring

lemma Pi1_eq {k m : ℝ} (k0 : 0 < k) (k2 : k < 2) {w : ℂ} (hw : 0 < w.im) : Pi1 k m w = 8 * Real.pi / ((2 * Real.pi) ^ 3 * (2 * Real.pi) ^ 3) * (At (k / 2) m k w - Bt (k / 2) m k w) := by
 have h0 : 0 < k / 2 := by linarith
 have h1 : k / 2 < 1 := by linarith
 have Bi : Integrable (fun r : P × P => (ph (k / 2) m r : ℂ) * (W k w r.1.2 * W k w r.2.2)) := Geo.Bt_int h0 h1 hw
 have main : ∫ p : P, ∫ p' : P, Ig k m w p p' = 4 * Real.pi * (At (k / 2) m k w - Bt (k / 2) m k w) := by
   have tr : ∀ g : P → ℂ, ∫ q : P, g (q + ((0, 0), -(k / 2))) = ∫ q, g q := by
     intro g
     have := (Geo.sh_mp (-(k / 2))).integral_comp (by
       have : sh (-(k / 2)) = fun q => q + ((0, 0), -(k / 2)) := funext (Geo.sh_add _)
       rw [this]; exact measurableEmbedding_addRight _) g
     simpa only [Geo.sh_add] using this
   rw [← tr]
   have inner : ∀ᵐ q : P, (∫ p' : P, Ig k m w (q + ((0, 0), -(k / 2))) p') = 4 * Real.pi * (((Geo.f (k / 2) q * F (k / 2) m q : ℝ) : ℂ) * (W k w q.2 * W k w q.2) - ∫ q', (ph (k / 2) m (q, q') : ℂ) * (W k w q.2 * W k w q'.2)) := by
     filter_upwards [Bi.prod_right_ae] with q hq
     rw [← tr]
     simp_rw [Ig_shift]
     have i3 : Integrable fun q' : P =>
         ((Geo.f (k / 2) q * (Geo.f (k / 2) q' * K m (q - q')) : ℝ) : ℂ) * (W k w q.2 * W k w q.2) :=
       ((Geo.F_int h0 h1 q).const_mul _).ofReal.mul_const _
     rw [integral_const_mul, integral_sub i3 hq, integral_mul_const, integral_complex_ofReal, integral_const_mul]
     rfl
   rw [integral_congr_ae inner, integral_const_mul, integral_sub (Geo.At_int h0 h1 hw) Bi.integral_prod_left]
   congr 2
   exact (integral_prod _ Bi).symm
 unfold Pi1
 simp_rw [integral_const_mul]
 rw [main]; ring

/-- The response on a half disc about `0`, up to its real diameter: a Hölder-1/2 function, with radius
and constant that do not depend on the screening `m ≥ 0`. -/
theorem boundary_extension {k : ℝ} (k0 : 0 < k) (k2 : k < 2) : ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ m : ℝ, 0 ≤ m → ∃ V : ℂ → ℂ, (∀ w : ℂ, 0 < w.im → ‖w‖ < r → V w = Pi1 k m w) ∧ (∀ a b : ℂ, 0 ≤ a.im → ‖a‖ < r → 0 ≤ b.im → ‖b‖ < r → ‖V a - V b‖ ≤ C * √‖a - b‖) := by
 have h0 : 0 < k / 2 := by linarith
 have h1 : k / 2 < 1 := by linarith
 set h := k / 2 with hh
 set ρ := (1 - h) / 4 with hρ
 have ρ0 : 0 < ρ := by rw [hρ]; linarith
 have ρ1 : ρ ≤ 1 := by rw [hρ]; linarith
 obtain ⟨CA, cA, HA⟩ := Geo.At_shift (k := k) h0 h1 k0
 obtain ⟨CB, cB, HB⟩ := Geo.Bt_shift h0 h1
 obtain ⟨CL, cL, HL⟩ := Geo.JJ_le k0
 set r := min (k * ρ / 2) (min k 1) / 3 with hr
 have r0 : 0 < r := by
   have : 0 < min (k * ρ / 2) (min k 1) := lt_min (by positivity) (lt_min k0 one_pos)
   positivity
 have r3 : 3 * r = min (k * ρ / 2) (min k 1) := by rw [hr]; ring
 set D := CA + CB * CL with hD
 have D0 : 0 ≤ D := by positivity
 set c : ℂ := 8 * Real.pi / ((2 * Real.pi) ^ 3 * (2 * Real.pi) ^ 3) with hc
 refine ⟨r, ‖c‖ * (5 * (D / k)), r0, by positivity, fun m m0 => ?_⟩
 let U : ℂ → ℂ := fun w => At h m k w - Bt h m k w
 have dif : ∀ w ∈ Core.H (3 * r), DifferentiableAt ℂ U w := by
   intro w hw
   have a := Core.holo (Geo.fF_int (m := m) h0 h1) (a := fun q : P => k * q.2) (b := fun q : P => k * q.2) (by fun_prop) (by fun_prop) hw.1
   have b := Core.holo (Geo.ph_int (m := m) h0 h1) (a := fun q : P × P => k * q.1.2) (b := fun q : P × P => k * q.2.2) (by fun_prop) (by fun_prop) hw.1
   exact a.sub b
 have der : ∀ w ∈ Core.H (3 * r), ‖deriv U w‖ ≤ (D / k) / √w.im := by
   intro w hw
   have e0 := hw.1
   have n1 : ‖w‖ < min (k * ρ / 2) (min k 1) := by rw [← r3]; exact hw.2
   have n2 : ‖w‖ ≤ k * ρ / 2 := (n1.trans_le (min_le_left _ _)).le
   have n3 : ‖w‖ ≤ k := (n1.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
   have n4 : ‖w‖ ≤ 1 := (n1.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
   have e1 : w.im ≤ 1 := ((le_abs_self _).trans (Complex.abs_im_le_norm w)).trans n4
   have lb := HL w e0
   have s0 : 0 < √w.im := Real.sqrt_pos.2 e0
   have key := Core.deriv_le (C := D / √w.im) (s0 := ρ) (dif w hw) k0 ρ0 (by positivity) (fun s hs => by
       have A := HA m s w m0 hs.le e0 e1 n2
       have B0 := (HB m k s w (hs.le.trans ρ1) e0).trans (mul_le_mul' le_rfl lb)
       have B : ‖Bt h m k (w + k * s) - Bt h m k w‖ ≤ CB * |s| * (CL / √w.im) := by
         rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at B0
         exact B0
       calc ‖U (w + k * s) - U w‖
           = ‖(At h m k (w + k * s) - At h m k w) - (Bt h m k (w + k * s) - Bt h m k w)‖ := by
             congr 1; simp only [U]; ring
         _ ≤ CA * |s| / √w.im + CB * |s| * (CL / √w.im) := (norm_sub_le _ _).trans (add_le_add A B)
         _ = D / √w.im * |s| := by rw [hD]; ring)
   refine key.trans (le_of_eq ?_)
   rw [div_right_comm]
 have hol := fun a (ha : a ∈ Core.H r) b (hb : b ∈ Core.H r) =>
   Core.holder dif der (div_nonneg D0 k0.le) ha hb
 obtain ⟨V, V1, V2⟩ := Core.extend hol
 refine ⟨fun w => c * V w, fun w w0 w1 => ?_, fun a b a0 a1 b0 b1 => ?_⟩
 · show c * V w = _
   rw [V1 w ⟨w0, w1⟩, Pi1_eq k0 k2 w0]
 · show ‖c * V a - c * V b‖ ≤ _
   rw [← mul_sub, norm_mul, mul_assoc]
   exact mul_le_mul_of_nonneg_left (V2 a ⟨a0, a1⟩ b ⟨b0, b1⟩) (norm_nonneg _)

/-- **The real-frequency boundary value `R x = Π₁(x + i0⁺)` and its static limit.** -/
theorem real_frequency_limit {k m : ℝ} (k0 : 0 < k) (k2 : k < 2) (m0 : 0 ≤ m) : ∃ (R : ℝ → ℂ) (r C : ℝ), 0 < r ∧ (∀ x : ℝ, |x| < r → Tendsto (fun η : ℝ => Pi1 k m (x + η * Complex.I)) (𝓝[>] 0) (𝓝 (R x))) ∧ Tendsto (Pi1 k m) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 (R 0)) ∧ Tendsto R (𝓝 0) (𝓝 (R 0)) ∧ (∀ x : ℝ, |x| < r → ‖R x - R 0‖ ≤ C * √|x|) ∧ (∀ w : ℂ, 0 < w.im → ‖w‖ < r → ‖Pi1 k m w - R 0‖ ≤ C * √‖w‖) := by
 obtain ⟨r, C, r0, C0, H⟩ := boundary_extension k0 k2
 obtain ⟨V, V1, V2⟩ := H m m0
 have z0 : ‖(0 : ℂ)‖ < r := by simpa using r0
 have lip : ∀ x : ℝ, |x| < r → ‖V x - V 0‖ ≤ C * √|x| := by
   intro x hx
   simpa using V2 x 0 (by simp) (by simpa using hx) le_rfl z0
 have up : ∀ w : ℂ, 0 < w.im → ‖w‖ < r → ‖Pi1 k m w - V 0‖ ≤ C * √‖w‖ := by
   intro w w0 w1
   have := V2 w 0 w0.le w1 le_rfl z0
   rwa [V1 w w0 w1, sub_zero] at this
 have tw : Tendsto (fun w : ℂ => ‖w‖) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 0) := tendsto_norm_zero.mono_left nhdsWithin_le_nhds
 have tx : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) := tendsto_norm_zero
 refine ⟨fun x => V x, r, C, r0, fun x hx => ?_, ?_, ?_, by simpa using lip, by simpa using up⟩
 · have t0 : Tendsto (fun η : ℝ => (x : ℂ) + η * Complex.I) (𝓝[>] 0) (𝓝 x) := by
     have c : Continuous fun η : ℝ => (x : ℂ) + η * Complex.I := by fun_prop
     simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
   have xr : ‖(x : ℂ)‖ < r := by simpa using hx
   refine Core.lim (d := fun η : ℝ => ‖(x : ℂ) + η * Complex.I - x‖) (C := C) (by simpa using (t0.sub_const (x : ℂ)).norm) ?_
   filter_upwards [self_mem_nhdsWithin, t0.norm.eventually (gt_mem_nhds xr)] with η h1 h2
   have i0 : 0 < ((x : ℂ) + η * Complex.I).im := by simpa using h1
   rw [← V1 _ i0 h2]
   exact V2 _ _ i0.le h2 (by simp) xr
 · simp only [Complex.ofReal_zero]
   refine Core.lim (C := C) tw ?_
   filter_upwards [self_mem_nhdsWithin, tw.eventually (gt_mem_nhds r0)] with w h1 h2 using up w h1 h2
 · simp only [Complex.ofReal_zero]
   refine Core.lim (C := C) tx ?_
   filter_upwards [tx.eventually (gt_mem_nhds r0)] with x h1 using lip x h1

theorem boundary_extension_nonvacuous : ∃ k : ℝ, 0 < k ∧ k < 2 := ⟨1, by norm_num, by norm_num⟩

theorem real_frequency_limit_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k < 2 ∧ 0 ≤ m := ⟨1, 0, by norm_num, by norm_num, le_rfl⟩

/-- The bare Coulomb interaction at `k = k_F`. -/
theorem real_frequency_limit_instance : ∃ (R : ℝ → ℂ) (r : ℝ), 0 < r ∧ (∀ x : ℝ, |x| < r → Tendsto (fun η : ℝ => Pi1 1 0 (x + η * Complex.I)) (𝓝[>] 0) (𝓝 (R x))) ∧ Tendsto (Pi1 1 0) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 (R 0)) ∧ Tendsto R (𝓝 0) (𝓝 (R 0)) := by
 obtain ⟨R, r, _, h1, h2, h3, h4, _⟩ := real_frequency_limit (k := 1) (m := 0) one_pos one_lt_two le_rfl
 exact ⟨R, r, h1, h2, h3, h4⟩

end R12.E12B.Final
end

#print axioms R12.E12B.Final.boundary_extension
#print axioms R12.E12B.Final.real_frequency_limit
#print axioms R12.E12B.Final.real_frequency_limit_instance