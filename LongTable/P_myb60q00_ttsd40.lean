import LongTable.P_myb5xs4k_ji2l63
import Mathlib.Analysis.Complex.Norm

/-! Exchange gradient, real-frequency limit, file 2 of 4 (supporting): `f` and its potential under a common
shift of both heights; the potential of the unit ball for `m ≥ 0`. The result is in file 4. -/

open MeasureTheory Set Filter Topology Real ENNReal
open scoped ENNReal

noncomputable section
namespace R12.E12B.Geo
local notation "Ж" => ENNReal.ofReal
local notation "ℝ²" => ℝ × ℝ
local macro "pos" : tactic => `(tactic| positivity)
local notation "Б" => (-(3 / 4) : ℝ)
local notation "Г" => (-(1 / 8) : ℝ)
local notation "Д" => (-(11 / 4) : ℝ)
local notation "Л" => (3 / 4 : ℝ)

/-- The weight of the double term. -/
def ph (h m : ℝ) (r : P × P) : ℝ := f h r.1 * f h r.2 * K m (r.1 - r.2)

lemma ph_meas (h m : ℝ) : Measurable (ph h m) := (((f_meas h).comp m1).mul ((f_meas h).comp m2)).mul ((K_meas m).comp (m1.sub m2))

lemma ph_int {h m : ℝ} (h0 : 0 < h) (h1 : h < 1) : Integrable (ph h m) := by
 obtain ⟨C, _, hC⟩ := box_K
 refine ⟨(ph_meas h m).aestronglyMeasurable, ?_⟩
 show ∫⁻ r, ‖ph h m r‖ₑ < ⊤
 rw [vep, lintegral_prod _ (ph_meas h m).enorm.aemeasurable]
 calc _ ≤ ∫⁻ q : P, ‖f h q‖ₑ * Ж C := by
       refine lmo fun q => ?_
       have e : ∀ q', ‖ph h m (q, q')‖ₑ = ‖f h q‖ₑ * ‖f h q' * K m (q - q')‖ₑ := by
         intro q'; unfold ph; rw [mul_assoc, enorm_mul]
       simp_rw [e]
       rw [lcm _ (fK_meas h m q).enorm]
       gcongr
       exact gK_lint (f_enorm h) (fun _ => f_offB h0 h1) hC q
   _ = (∫⁻ q : P, ‖f h q‖ₑ) * Ж C := lmc _ (f_meas h).enorm
   _ < ⊤ := mul_lt_top (f_int h0 h1).2 ofReal_lt_top

lemma shift_pair {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m s z z' : ℝ), z ≠ z' → ∫⁻ x, ∫⁻ x', ‖ph h m (sh s (x, z), sh s (x', z')) - ph h m ((x, z), (x', z'))‖ₑ ≤ Ж (C * |s| * |z - z'| ^ Г) := by
 obtain ⟨C, C0, hC⟩ := slice_K
 refine ⟨4 * π * C + 4 * π * C, by pos, fun m s z z' ne => ?_⟩
 have pp := pi_pos
 have um : ∀ z, Measurable fun x : ℝ² => ‖f h (sh s (x, z)) - f h (x, z)‖ₑ := fun z =>
   ((((f_meas h).comp (sh_meas s)).sub (f_meas h)).comp mpr).enorm
 have vm : ∀ s z, Measurable fun x : ℝ² => ‖f h (sh s (x, z))‖ₑ := fun s z =>
   (((f_meas h).comp (sh_meas s)).comp mpr).enorm
 have km : Measurable fun r : (ℝ²) × (ℝ²) => ‖K m ((r.1, z) - (r.2, z'))‖ₑ := ((K_meas m).comp (by fun_prop)).enorm
 have v1 : ∀ s z x, ‖f h (sh s (x, z))‖ₑ ≤ 1 := fun s z x => f_enorm h _
 have v0 : ∀ s z, ∀ x ∉ Sq, ‖f h (sh s (x, z))‖ₑ = 0 := fun s z x hx => by
   rw [f_off h0 h1 (Or.inl hx), enorm_zero]
 have T1 := pair_slice hC (um z) (f_slice h s z) (v1 s z') (v0 s z') m ne
 have T2 := pair_slice hC (um z') (f_slice h s z') (v1 0 z) (v0 0 z) m ne.symm
 have sh0 : ∀ q : P, sh 0 q = q := fun q => by unfold sh; simp
 have g1 : Measurable fun r : (ℝ²) × (ℝ²) =>
     ‖f h (sh s (r.1, z)) - f h (r.1, z)‖ₑ * ‖f h (sh s (r.2, z'))‖ₑ * ‖K m ((r.1, z) - (r.2, z'))‖ₑ :=
   (((um z).comp m1).mul ((vm s z').comp m2)).mul km
 have g2 : Measurable fun r : (ℝ²) × (ℝ²) =>
     ‖f h (sh s (r.2, z')) - f h (r.2, z')‖ₑ * ‖f h (sh 0 (r.1, z))‖ₑ * ‖K m ((r.2, z') - (r.1, z))‖ₑ := by
   have : ∀ r : (ℝ²) × (ℝ²), K m ((r.2, z') - (r.1, z)) = K m ((r.1, z) - (r.2, z')) := fun r => K_even m _ _
   simp_rw [this]
   exact (((um z').comp m2).mul ((vm 0 z).comp m1)).mul km
 calc _ ≤ ∫⁻ x, ∫⁻ x', (‖f h (sh s (x, z)) - f h (x, z)‖ₑ * ‖f h (sh s (x', z'))‖ₑ
         * ‖K m ((x, z) - (x', z'))‖ₑ
       + ‖f h (sh s (x', z')) - f h (x', z')‖ₑ * ‖f h (sh 0 (x, z))‖ₑ * ‖K m ((x', z') - (x, z))‖ₑ) := by
       refine lmo fun x => lmo fun x' => ?_
       have e : ph h m (sh s (x, z), sh s (x', z')) - ph h m ((x, z), (x', z')) = (f h (sh s (x, z)) - f h (x, z)) * f h (sh s (x', z')) * K m ((x, z) - (x', z')) + (f h (sh s (x', z')) - f h (x', z')) * f h (x, z) * K m ((x', z') - (x, z)) := by
         unfold ph; dsimp only; rw [sh_sub, K_even m (x', z') (x, z)]; ring
       dsimp only
       rw [e, sh0]
       refine (enorm_add_le _ _).trans ?_
       rw [enorm_mul, enorm_mul, enorm_mul, enorm_mul]
   _ = (∫⁻ x, ∫⁻ x', ‖f h (sh s (x, z)) - f h (x, z)‖ₑ * ‖f h (sh s (x', z'))‖ₑ * ‖K m ((x, z) - (x', z'))‖ₑ) + ∫⁻ x', ∫⁻ x, ‖f h (sh s (x', z')) - f h (x', z')‖ₑ * ‖f h (sh 0 (x, z))‖ₑ * ‖K m ((x', z') - (x, z))‖ₑ := by
       rw [lintegral_lintegral_swap (f := fun x' x => ‖f h (sh s (x', z')) - f h (x', z')‖ₑ * ‖f h (sh 0 (x, z))‖ₑ * ‖K m ((x', z') - (x, z))‖ₑ) (g2.comp measurable_swap).aemeasurable, ← lal g1.lintegral_prod_right']
       exact lcg fun x => lal (g1.comp mpl) _
   _ ≤ _ := add_le_add T1 T2
   _ = _ := by
       rw [abs_sub_comm z' z, ← ofm (by pos), ← ofReal_add (by pos) (by pos)]
       congr 1; ring

lemma inner4 {G : P × P → ℝ≥0∞} (hG : Measurable G) (z : ℝ) : ∫⁻ x : ℝ², ∫⁻ q' : P, G ((x, z), q') = ∫⁻ z', ∫⁻ x : ℝ², ∫⁻ x' : ℝ², G ((x, z), (x', z')) := by
 have e : ∀ x : ℝ², ∫⁻ q' : P, G ((x, z), q') = ∫⁻ z', ∫⁻ x' : ℝ², G ((x, z), (x', z')) := fun x => lintegral_prod_symm' (fun q' : P => G ((x, z), q')) (hG.comp mpl)
 simp_rw [e]
 refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
 have : Measurable fun r : (ℝ² × ℝ) × (ℝ²) => G ((r.1.1, z), (r.2, r.1.2)) := hG.comp (by fun_prop)
 exact this.lintegral_prod_right'

lemma re4 {G : P × P → ℝ≥0∞} (hG : Measurable G) : ∫⁻ r, G r = ∫⁻ z, ∫⁻ z', ∫⁻ x : ℝ², ∫⁻ x' : ℝ², G ((x, z), (x', z')) := by
 rw [vep, lintegral_prod _ hG.aemeasurable]
 refine (lintegral_prod_symm' (fun q : P => ∫⁻ q', G (q, q')) hG.lintegral_prod_right').trans ?_
 exact lcg fun z => inner4 hG z

/-- The double term. -/
def Bt (h m k : ℝ) (w : ℂ) : ℂ := ∫ r : P × P, (ph h m r : ℂ) * (W k w r.1.2 * W k w r.2.2)

lemma WW_meas (k : ℝ) (w : ℂ) : Measurable fun r : P × P => W k w r.1.2 * W k w r.2.2 := ((W_meas k w).comp (by fun_prop)).mul ((W_meas k w).comp (by fun_prop))

lemma Bt_int {h m k : ℝ} (h0 : 0 < h) (h1 : h < 1) {w : ℂ} (hw : 0 < w.im) : Integrable fun r : P × P => (ph h m r : ℂ) * (W k w r.1.2 * W k w r.2.2) := (ph_int h0 h1).ofReal.mul_bdd (c := w.im⁻¹ * w.im⁻¹) (WW_meas k w).aestronglyMeasurable (ae_of_all _ fun r => by
     rw [norm_mul]
     exact mul_le_mul (W_bd hw _) (W_bd hw _) (nng _) (ing.2 hw.le))

lemma ofR (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ := by
 rw [← ofReal_norm, ← ofReal_norm, cnr]

/-- The shift of the pair weight. -/
def dph (h m s : ℝ) (r : P × P) : ℝ := ph h m (sh s r.1, sh s r.2) - ph h m r

lemma dph_meas (h m s : ℝ) : Measurable (dph h m s) := ((ph_meas h m).comp (((sh_meas s).comp m1).prodMk ((sh_meas s).comp m2))).sub (ph_meas h m)

lemma dph_far {h m s : ℝ} (h0 : 0 < h) (h1 : h < 1) (s1 : |s| ≤ 1) {q q' : P} (hz : 3 < |q.2| ∨ 3 < |q'.2|) : dph h m s (q, q') = 0 := by
 unfold dph ph
 rcases hz with hz | hz
 · rw [f_off h0 h1 (q := sh s q) (Or.inr (far s1 hz)), f_off h0 h1 (q := q) (Or.inr (by linarith))]
   simp
 · rw [f_off h0 h1 (q := sh s q') (Or.inr (far s1 hz)), f_off h0 h1 (q := q') (Or.inr (by linarith))]
   simp

lemma Bt_step {h m k s : ℝ} (h0 : 0 < h) (h1 : h < 1) {w : ℂ} (hw : 0 < w.im) : ‖Bt h m k (w + k * s) - Bt h m k w‖ₑ ≤ ∫⁻ r : P × P, ‖dph h m s r‖ₑ * (‖W k w r.1.2‖ₑ * ‖W k w r.2.2‖ₑ) := by
 have hw' : 0 < (w + k * s).im := by simpa using hw
 have mp : MeasurePreserving (Prod.map (sh s) (sh s)) (volume : Measure (P × P)) volume := (sh_mp s).prod (sh_mp s)
 have em : MeasurableEmbedding (Prod.map (sh s) (sh s)) := (sh_me s).prodMap (sh_me s)
 have pt : ∀ r : P × P, (ph h m (Prod.map (sh s) (sh s) r) : ℂ) * (W k (w + k * s) (Prod.map (sh s) (sh s) r).1.2 * W k (w + k * s) (Prod.map (sh s) (sh s) r).2.2) = (ph h m (sh s r.1, sh s r.2) : ℂ) * (W k w r.1.2 * W k w r.2.2) := by
   intro r
   show _ * (W k _ (r.1.2 + s) * W k _ (r.2.2 + s)) = _
   rw [W_sh, W_sh]; rfl
 have e1 : Bt h m k (w + k * s) = ∫ r : P × P, (ph h m (sh s r.1, sh s r.2) : ℂ) * (W k w r.1.2 * W k w r.2.2) := by
   refine (mp.integral_comp em _).symm.trans ?_
   exact ica (ae_of_all _ pt)
 have i1 : Integrable fun r : P × P =>
     (ph h m (sh s r.1, sh s r.2) : ℂ) * (W k w r.1.2 * W k w r.2.2) :=
   ((mp.integrable_comp_emb em).2 (Bt_int (k := k) h0 h1 hw')).congr (ae_of_all _ pt)
 have i2 := Bt_int (m := m) (k := k) h0 h1 hw
 rw [e1, Bt, ← isu i1 i2]
 refine (eil _).trans (le_of_eq (lcg fun r => ?_))
 rw [← sub_mul, enorm_mul, enorm_mul, ← Complex.ofReal_sub, ofR]
 rfl

lemma dph_pair {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m s z z' : ℝ), z ≠ z' → ∫⁻ x : ℝ², ∫⁻ x' : ℝ², ‖dph h m s ((x, z), (x', z'))‖ₑ ≤ Ж (C * |s|) * Ж (|z - z'| ^ Г) := by
 obtain ⟨C, C0, hC⟩ := shift_pair h0 h1
 refine ⟨C, C0, fun m s z z' ne => ?_⟩
 rw [← ofm (by pos)]
 exact hC m s z z' ne

attribute [local irreducible] dph

lemma dph_m {h m s : ℝ} {g : ℝ → ℝ≥0∞} (gm : Measurable g) : Measurable (fun r : P × P => ‖dph h m s r‖ₑ * (g r.1.2 * g r.2.2)) := by
 have a := (dph_meas h m s).enorm
 have b : Measurable fun r : P × P => g r.1.2 := gm.comp (by fun_prop)
 have c : Measurable fun r : P × P => g r.2.2 := gm.comp (by fun_prop)
 exact a.mul (b.mul c)
lemma dph_out {h m s : ℝ} {g : ℝ → ℝ≥0∞} (z z' : ℝ) : ∫⁻ x : ℝ², ∫⁻ x' : ℝ², ‖dph h m s ((x, z), (x', z'))‖ₑ * (g z * g z') = (∫⁻ x : ℝ², ∫⁻ x' : ℝ², ‖dph h m s ((x, z), (x', z'))‖ₑ) * (g z * g z') := by
 have dm : Measurable fun r : (ℝ²) × (ℝ²) => ‖dph h m s ((r.1, z), (r.2, z'))‖ₑ := ((dph_meas h m s).comp (by fun_prop)).enorm
 rw [← lmc _ dm.lintegral_prod_right']
 refine lcg fun x => ?_
 exact lmc (g z * g z') (f := fun x' : ℝ² => ‖dph h m s ((x, z), (x', z'))‖ₑ) (dm.comp mpl)
lemma dph_re {h m s : ℝ} {g : ℝ → ℝ≥0∞} (gm : Measurable g) : ∫⁻ r : P × P, ‖dph h m s r‖ₑ * (g r.1.2 * g r.2.2) = ∫⁻ z, ∫⁻ z', ∫⁻ x : ℝ², ∫⁻ x' : ℝ², ‖dph h m s ((x, z), (x', z'))‖ₑ * (g z * g z') := re4 (G := fun r : P × P => ‖dph h m s r‖ₑ * (g r.1.2 * g r.2.2)) (dph_m gm)
lemma dph_split {h m s : ℝ} {g : ℝ → ℝ≥0∞} (gm : Measurable g) : ∫⁻ r : P × P, ‖dph h m s r‖ₑ * (g r.1.2 * g r.2.2) = ∫⁻ z, ∫⁻ z', (∫⁻ x : ℝ², ∫⁻ x' : ℝ², ‖dph h m s ((x, z), (x', z'))‖ₑ) * (g z * g z') := by
 rw [dph_re gm]
 exact lcg fun z => lcg fun z' => dph_out z z'

lemma win {M φ : ℝ → ℝ → ℝ≥0∞} {g : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (jm : Measurable fun r : ℝ² => φ r.1 r.2 * (g r.1 * g r.2)) (hM : ∀ z z', z ≠ z' → M z z' ≤ c * φ z z') (h0 : ∀ z z', 3 < |z| ∨ 3 < |z'| → M z z' = 0) : ∫⁻ z, ∫⁻ z', M z z' * (g z * g z') ≤ c * ∫⁻ z in Tw, ∫⁻ z' in Tw, φ z z' * (g z * g z') := by
 have jz : ∀ z, Measurable fun z' : ℝ => φ z z' * (g z * g z') := fun z =>
   jm.comp (mpl (x := z))
 have jj : Measurable fun z : ℝ => ∫⁻ z' in Tw, φ z z' * (g z * g z') := jm.lintegral_prod_right'
 have far' : ∀ y : ℝ, y ∉ Tw → 3 < |y| := fun y hy => by
   by_contra hc; exact hy (abl.1 (not_lt.1 hc))
 rw [← lcm c jj, ← lii mIc]
 refine lmo fun z => ?_
 by_cases hz : z ∈ Tw
 · rw [iom hz, ← lcm c (jz z), ← lii mIc]
   refine lma ?_
   filter_upwards [ae_ne z] with z' ne
   by_cases hz' : z' ∈ Tw
   · rw [iom hz', ← mul_assoc c]
     exact mul_le_mul' (hM z z' ne.symm) le_rfl
   · rw [h0 z z' (Or.inr (far' z' hz')), zero_mul]; exact bot_le
 · have e : ∀ z', M z z' * (g z * g z') = 0 := fun z' => by
     rw [h0 z z' (Or.inl (far' z hz)), zero_mul]
   simp only [e, lintegral_zero]; exact bot_le

lemma Bt_shift {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m k s : ℝ) (w : ℂ), |s| ≤ 1 → 0 < w.im → ‖Bt h m k (w + k * s) - Bt h m k w‖ₑ ≤ Ж (C * |s|) * JJ k w := by
 obtain ⟨C, C0, hC⟩ := dph_pair h0 h1
 refine ⟨C, C0, fun m k s w s1 hw => (Bt_step h0 h1 hw).trans ?_⟩
 have wm : Measurable fun z => ‖W k w z‖ₑ := (W_meas k w).enorm
 refine (dph_split (g := fun z => ‖W k w z‖ₑ) wm).trans_le ?_
 have jm : Measurable fun r : ℝ² => Ж (|r.1 - r.2| ^ Г) * (‖W k w r.1‖ₑ * ‖W k w r.2‖ₑ) := Measurable.mul (by fun_prop) ((wm.comp m1).mul (wm.comp m2))
 exact win (φ := fun z z' => Ж (|z - z'| ^ Г)) (g := fun z => ‖W k w z‖ₑ) (M := fun z z' => ∫⁻ x : ℝ², ∫⁻ x' : ℝ², ‖dph h m s ((x, z), (x', z'))‖ₑ) jm (fun z z' ne => hC m s z z' ne) (fun z z' hz => by
     have e : ∀ x x' : ℝ², ‖dph h m s ((x, z), (x', z'))‖ₑ = 0 := fun x x' => by
       rw [dph_far h0 h1 s1 hz, enorm_zero]
     simp only [e, lintegral_zero])

/-- The slice integral of `f` against its potential. -/
def av (h m z : ℝ) : ℝ := ∫ x : ℝ², f h (x, z) * F h m (x, z)

lemma f_sec_int {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (z : ℝ) : Integrable fun x : ℝ² => f h (x, z) := (integrableOn_iff_integrable_of_support_subset fun x hx => by
   by_contra hc; exact hx (f_off h0 h1 (Or.inl hc))).1
   (Measure.integrableOn_of_bounded Sq_fin.ne ((f_meas h).comp mpr).aestronglyMeasurable (M := 1) (ae_of_all _ fun x => by rw [nea]; exact f_abs h _))

lemma av_int {h m : ℝ} (h0 : 0 < h) (h1 : h < 1) (z : ℝ) : Integrable fun x : ℝ² => f h (x, z) * F h m (x, z) := by
 obtain ⟨C, _, hC⟩ := F_abs (m := m) h0 h1
 exact (f_sec_int h0 h1 z).mul_bdd (c := C) ((F_meas h m).comp mpr).aestronglyMeasurable (ae_of_all _ fun x => by rw [nea]; exact hC _)

lemma av_meas (h m : ℝ) : Measurable (av h m) := by
 have : Measurable fun r : ℝ × (ℝ²) => f h (r.2, r.1) * F h m (r.2, r.1) := ((f_meas h).mul (F_meas h m)).comp measurable_swap
 exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma av_zero {h m : ℝ} (h0 : 0 < h) (h1 : h < 1) {z : ℝ} (hz : 2 ≤ |z|) : av h m z = 0 := by
 unfold av
 simp [f_zero h0 h1 (q := (_, z)) (Or.inr (Or.inr hz))]

lemma av_shift {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : ∃ C, 0 ≤ C ∧ ∀ m s z : ℝ, |s| ≤ 1 → |av h m (z + s) - av h m z| ≤ C * |s| := by
 obtain ⟨C, C0, hC⟩ := dph_pair h0 h1
 obtain ⟨A, A0, hA⟩ := pw (p := 1 / 8) (by norm_num) (by norm_num)
 refine ⟨C * A, by pos, fun m s z s1 => ?_⟩
 by_cases hz : 3 < |z|
 · rw [av_zero h0 h1 (far s1 hz), av_zero h0 h1 (by linarith)]; simp; positivity
 have key : ‖av h m (z + s) - av h m z‖ₑ ≤ Ж (C * A * |s|) := by
   unfold av
   rw [← isu (av_int h0 h1 (z + s)) (av_int h0 h1 z)]
   have e : ∀ x : ℝ², f h (x, z + s) * F h m (x, z + s) - f h (x, z) * F h m (x, z) = ∫ q', dph h m s ((x, z), q') := by
     intro x
     have j1 : ∫ q', f h (sh s q') * K m ((x, z) - q') = F h m (x, z + s) := by
       refine Eq.trans ?_ ((sh_mp s).integral_comp (sh_me s) fun q' => f h q' * K m ((x, z + s) - q'))
       refine ica (ae_of_all _ fun q' => ?_)
       show _ = _ * K m (sh s (x, z) - sh s q')
       rw [sh_sub]
     have j2 : Integrable fun q' => f h (sh s q') * K m ((x, z) - q') := by
       refine (((sh_mp s).integrable_comp_emb (sh_me s)).2 (F_int (m := m) h0 h1 (sh s (x, z)))).congr (ae_of_all _ fun q' => ?_)
       show _ * K m (sh s (x, z) - sh s q') = _
       rw [sh_sub]
     rw [← j1, F, ← icm, ← icm, ← isu (j2.const_mul _) ((F_int h0 h1 (x, z)).const_mul _)]
     refine ica (ae_of_all _ fun q' => ?_)
     unfold dph ph
     dsimp only
     rw [sh_sub]
     show f h (sh s (x, z)) * _ - _ = _
     ring
   simp_rw [e]
   calc _ ≤ ∫⁻ x : ℝ², ‖∫ q', dph h m s ((x, z), q')‖ₑ := eil _
     _ ≤ ∫⁻ x : ℝ², ∫⁻ q', ‖dph h m s ((x, z), q')‖ₑ := lmo fun x => eil _
     _ = ∫⁻ z', ∫⁻ x : ℝ², ∫⁻ x' : ℝ², ‖dph h m s ((x, z), (x', z'))‖ₑ := inner4 (dph_meas h m s).enorm z
     _ ≤ ∫⁻ z' in Tw, Ж (C * |s|) * Ж (|z' - z| ^ Г) := by
         rw [← lii mIc]
         refine lma ?_
         filter_upwards [ae_ne z] with z' ne
         by_cases hz' : z' ∈ Tw
         · rw [iom hz', abs_sub_comm]
           exact hC m s z z' ne.symm
         · have : ∀ x x', dph h m s ((x, z), (x', z')) = 0 := fun x x' => dph_far h0 h1 s1 (Or.inr (by by_contra hc; exact hz' (abl.1 (not_lt.1 hc))))
           simp [this]
     _ ≤ Ж (C * |s|) * Ж A := by
         rw [lcm _ (by fun_prop)]
         gcongr
         exact hA z
     _ = _ := by rw [← ofm (by pos)]; congr 1; ring
 rwa [← ofReal_norm, oli (by pos), nea] at key

/-- The potential of the unit ball. -/
def pot (m : ℝ) (p : P) : ℝ := ∫ q, n q * K m (p - q)
/-- The same as a Lebesgue integral of a nonnegative function. -/
def LP (m : ℝ) (p : P) : ℝ≥0∞ := ∫⁻ q, Ж (n q * K m (p - q))

lemma nK_meas (m : ℝ) (p : P) : Measurable fun q => n q * K m (p - q) := n_meas.mul ((K_meas m).comp (mco.sub measurable_id))
lemma nK_nonneg (m : ℝ) (p q : P) : 0 ≤ n q * K m (p - q) := mul_nonneg (n_nonneg _) (K_nonneg _ _)

lemma n_offB {q : P} (hq : q ∉ Bx) : n q = 0 := by
 apply n_zero
 by_contra hc
 push Not at hc
 exact hq ⟨⟨abl.1 hc.1.le, abl.1 hc.2.1.le⟩, by
   have := abs_lt.1 hc.2.2; exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩

lemma LP_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ m p, LP m p ≤ Ж C := by
 obtain ⟨C, C0, hC⟩ := box_K
 refine ⟨C, C0, fun m p => le_trans (le_of_eq (lcg fun q => ?_)) (gK_lint (m := m) (fun q => ?_) (fun _ => n_offB) hC p)⟩
 · exact (enorm_eq_ofReal (nK_nonneg m p q)).symm
 · rw [enorm_eq_ofReal (n_nonneg q)]; exact ofReal_le_one.2 (n_le q)

lemma nK_int (m : ℝ) (p : P) : Integrable fun q => n q * K m (p - q) := by
 obtain ⟨C, _, hC⟩ := LP_le
 refine ⟨(nK_meas m p).aestronglyMeasurable, ?_⟩
 refine lt_of_le_of_lt (le_of_eq (lcg fun q => ?_)) ((hC m p).trans_lt ofReal_lt_top)
 exact enorm_eq_ofReal (nK_nonneg m p q)

lemma pot_LP (m : ℝ) (p : P) : pot m p = (LP m p).toReal := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => nK_nonneg m p q) (nK_meas m p).aestronglyMeasurable

lemma pot_nonneg (m : ℝ) (p : P) : 0 ≤ pot m p := by rw [pot_LP]; exact toReal_nonneg

lemma pot_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ m p, |pot m p| ≤ C := by
 obtain ⟨C, C0, hC⟩ := LP_le
 refine ⟨C, C0, fun m p => ?_⟩
 rw [abs_of_nonneg (pot_nonneg m p), pot_LP]
 exact toReal_le_of_le_ofReal C0 (hC m p)

lemma LP_radial_pos {m : ℝ} (m0 : 0 < m) {p p' : P} (h : 0 < p.1.1 ^ 2 + p.1.2 ^ 2) (h' : 0 < p'.1.1 ^ 2 + p'.1.2 ^ 2) (e : nsq p = nsq p') : LP m p = LP m p' := by
 have key : ∀ p : P, 0 < p.1.1 ^ 2 + p.1.2 ^ 2 → LP m p = ∫⁻ y in Ioi (0:ℝ), R11.E11.Geo.V m y * Ж (2 * π / √(nsq p) * R5.E5L.Sum.G (√(nsq p)) (√y)) := by
   intro p h
   have np : 0 < nsq p := by unfold nsq; nlinarith [sq_nonneg p.2]
   rw [← R11.E11.Geo.ball_pot m0 h (sqrt_pos.2 np) (sq_sqrt np.le)]
   refine lcg fun q => ?_
   rw [ofm (n_nonneg q)]
   congr 1
   unfold K R11.E11.Geo.V R11.E11.Geo.dist2 nsq
   simp only [Prod.fst_sub, Prod.snd_sub]
   congr 3; ring
 rw [key p h, key p' h', e]

lemma LP_radial {m : ℝ} (m0 : 0 ≤ m) {p p' : P} (h : 0 < p.1.1 ^ 2 + p.1.2 ^ 2) (h' : 0 < p'.1.1 ^ 2 + p'.1.2 ^ 2) (e : nsq p = nsq p') : LP m p = LP m p' := by
 rcases m0.eq_or_lt with hm | m0
 swap
 · exact LP_radial_pos m0 h h' e
 subst hm
 have lim : ∀ p : P, Tendsto (fun j : ℕ => LP (1 / ((j : ℝ) + 1)) p) atTop (𝓝 (LP 0 p)) := by
   intro p
   have an : ∀ᵐ q : P, 0 < nsq (p - q) := by
     have : ∀ᵐ q : P, q ≠ p := by rw [ae_iff]; simp
     filter_upwards [this] with q hq
     have a0 : 0 < ‖p - q‖ := norm_pos_iff.2 (snz.2 (Ne.symm hq))
     exact lt_of_lt_of_le (by pos) (sq_le_nsq (p - q))
   refine lintegral_tendsto_of_tendsto_of_monotone (fun j => (nK_meas _ p).ennreal_ofReal.aemeasurable) ?_ ?_
   · refine ae_of_all _ fun q i j ij => ole ?_
     refine mlm ?_ (n_nonneg q)
     unfold K
     have := nsq_nonneg (p - q)
     refine one_div_le_one_div_of_le (by pos) ?_
     gcongr
   · filter_upwards [an] with q hq
     have t : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
     have c : ContinuousAt (fun m : ℝ => Ж (n q * K m (p - q))) 0 := by
       refine continuous_ofReal.continuousAt.comp ?_
       unfold K
       refine continuousAt_const.mul (continuousAt_const.div (by fun_prop) ?_)
       simpa using hq.ne'
     exact c.tendsto.comp t
 have c : ∀ j : ℕ, LP (1 / ((j : ℝ) + 1)) p = LP (1 / ((j : ℝ) + 1)) p' := fun j =>
   LP_radial_pos (by pos) h h' e
 exact tendsto_nhds_unique (lim p) ((lim p').congr fun j => (c j).symm)

/-- The potential as a function of the squared distance. -/
def gam (m q : ℝ) : ℝ := pot m ((√q, 0), 0)

lemma pot_gam {m : ℝ} (m0 : 0 ≤ m) {p : P} (h : 0 < p.1.1 ^ 2 + p.1.2 ^ 2) : pot m p = gam m (nsq p) := by
 have np : 0 < nsq p := by unfold nsq; nlinarith [sq_nonneg p.2]
 unfold gam
 rw [pot_LP, pot_LP, LP_radial m0 h (p' := ((√(nsq p), 0), 0))]
 · show 0 < √(nsq p) ^ 2 + 0 ^ 2
   have := sqrt_pos.2 np; positivity
 · show nsq p = √(nsq p) ^ 2 + 0 ^ 2 + 0 ^ 2
   rw [sq_sqrt np.le]; ring

lemma gam_meas (m : ℝ) : Measurable (gam m) := by
 have : Measurable fun r : P × P => n r.2 * K m (r.1 - r.2) := (n_meas.comp m2).mul ((K_meas m).comp (m1.sub m2))
 have pm : Measurable (pot m) := (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
 unfold gam
 exact pm.comp (by fun_prop)

lemma ker_hoelder {A B d : ℝ} (A0 : 0 < A) (B0 : 0 < B) (hd : |A - B| ≤ d) :
   |1 / A ^ 2 - 1 / B ^ 2| ≤ 2 * d ^ Л * (A ^ Д + B ^ Д) := by
 have key : ∀ A B : ℝ, 0 < A → A ≤ B → |A - B| ≤ d →
     |1 / A ^ 2 - 1 / B ^ 2| ≤ 2 * d ^ Л * A ^ Д := by
   intro A B A0 AB hd
   have B0 : 0 < B := A0.trans_le AB
   have d0 : 0 ≤ d := (abn _).trans hd
   rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 AB)] at hd
   have e0 : 0 ≤ B - A := sub_nonneg.2 AB
   have s1 : B - A ≤ d ^ Л * B ^ (1 / 4 : ℝ) := by
     calc B - A = (B - A) ^ Л * (B - A) ^ (1 / 4 : ℝ) := by
           rcases e0.eq_or_lt with h | h
           · rw [← h, zero_rpow (by norm_num), zero_mul]
           · rw [← Real.rpow_add h]; norm_num
       _ ≤ _ := by gcongr; linarith
   have s2 : |1 / A ^ 2 - 1 / B ^ 2| ≤ (B - A) * (2 / (A ^ 2 * B)) := by
     rw [abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le (by pos) (pow_le_pow_left₀ A0.le AB 2)))]
     rw [show 1 / A ^ 2 - 1 / B ^ 2 = (B - A) * ((A + B) / (A ^ 2 * B ^ 2)) by field_simp; ring]
     refine mlm ?_ e0
     rw [div_le_div_iff₀ (by pos) (by pos)]
     nlinarith [mul_nonneg (mul_nonneg (sq_nonneg A) B0.le) (mul_nonneg B0.le e0)]
   have s3 : B ^ (1 / 4 : ℝ) * (1 / B) ≤ A ^ Б := by
     rw [show 1 / B = B ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div], ← Real.rpow_add B0, show (1 / 4 + -1 : ℝ) = -(3 / 4) by norm_num]
     exact rnp A0 AB (by norm_num)
   have s4 : A ^ Б * (1 / A ^ 2) = A ^ Д := by
     rw [one_div, ← Real.rpow_two, ← Real.rpow_neg A0.le, ← Real.rpow_add A0]; norm_num
   calc _ ≤ (B - A) * (2 / (A ^ 2 * B)) := s2
     _ ≤ (d ^ Л * B ^ (1 / 4 : ℝ)) * (2 / (A ^ 2 * B)) := by gcongr
     _ = 2 * d ^ Л * ((B ^ (1 / 4 : ℝ) * (1 / B)) * (1 / A ^ 2)) := by
         field_simp
     _ ≤ 2 * d ^ Л * (A ^ Б * (1 / A ^ 2)) := by gcongr
     _ = _ := by rw [s4]
 have d0 : 0 ≤ d := (abn _).trans hd
 rcases le_total A B with h | h
 · refine (key A B A0 h hd).trans (mlm ?_ (by pos))
   exact le_add_of_nonneg_right (by pos)
 · rw [abs_sub_comm]; rw [abs_sub_comm] at hd
   refine (key B A B0 h hd).trans (mlm ?_ (by pos))
   exact le_add_of_nonneg_left (by pos)

lemma sqrt_dist {x y c : ℝ} (hc : 0 ≤ c) : |√(x ^ 2 + c) - √(y ^ 2 + c)| ≤ |x - y| := by
 have e : ∀ x : ℝ, √(x ^ 2 + c) = ‖(⟨x, √c⟩ : ℂ)‖ := fun x => by
   rw [Complex.norm_def, Complex.normSq_mk, mul_self_sqrt hc, pow_two]
 rw [e, e]
 refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
 rw [show (⟨x, √c⟩ - ⟨y, √c⟩ : ℂ) = ((x - y : ℝ) : ℂ) by apply Complex.ext <;> simp, cnr]; rfl

end R12.E12B.Geo
end

noncomputable section
open MeasureTheory Set Filter Topology Complex
namespace R12.E12B.Core

lemma deriv_le {f : ℂ → ℂ} {w : ℂ} {C k s0 : ℝ} (hf : DifferentiableAt ℂ f w) (k0 : 0 < k) (s0p : 0 < s0) (C0 : 0 ≤ C) (h : ∀ s : ℝ, |s| < s0 → ‖f (w + k * s) - f w‖ ≤ C * |s|) : ‖deriv f w‖ ≤ C / k := by
 have h1 : HasDerivAt (fun z : ℂ => w + k * z) k (((0 : ℝ)) : ℂ) := by
   simpa using ((hasDerivAt_id (((0 : ℝ)) : ℂ)).const_mul (k : ℂ)).const_add w
 have h3 : HasDerivAt f (deriv f w) (w + k * ((0 : ℝ) : ℂ)) := by simpa using hf.hasDerivAt
 have h2 := (HasDerivAt.comp (((0 : ℝ)) : ℂ) (h := fun z : ℂ => w + k * z) h3 h1).comp_ofReal
 have := h2.le_of_lip' C0 (by
   filter_upwards [Metric.ball_mem_nhds (0:ℝ) s0p] with s hs
   have := h s (by simpa using hs)
   simpa using this)
 rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos k0] at this
 rwa [le_div_iff₀ k0]

end R12.E12B.Core
end

#print axioms R12.E12B.Geo.Bt_shift
#print axioms R12.E12B.Geo.LP_radial