import LongTable.P_myb60q00_ttsd40
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.ExtendFrom

/-! Exchange gradient, real-frequency limit, file 3 of 4 (supporting): the ball potential is Hölder-3/4,
second differences of the slice integral `av`. The result is in file 4. -/

open MeasureTheory Set Filter Topology Real ENNReal
open scoped ENNReal

noncomputable section
namespace R12.E12B.Geo
local notation "Ж" => ENNReal.ofReal
local notation "ℝ²" => ℝ × ℝ
local macro "pos" : tactic => `(tactic| positivity)
local notation "Д" => (-(11 / 4) : ℝ)
local notation "Л" => (3 / 4 : ℝ)

lemma pot_hoelder : ∃ C : ℝ, 0 ≤ C ∧ ∀ m a b : ℝ,
   |pot m ((a, 0), 0) - pot m ((b, 0), 0)| ≤ C * |a - b| ^ Л := by
 obtain ⟨C, C0, hC⟩ := loc (volume : Measure P) (p := 11 / 4) (by norm_num) (by simp) (by simp; norm_num) Bx_fin
 refine ⟨2 * (C + C), by pos, fun m a b => ?_⟩
 set d := |a - b|
 have ptw : ∀ᵐ q : P, |K m (((a, 0), 0) - q) - K m (((b, 0), 0) - q)| ≤ 2 * d ^ Л * (‖(((a, 0), 0) : P) - q‖ ^ Д + ‖(((b, 0), 0) : P) - q‖ ^ Д) := by
   have nn : ∀ y : P, ∀ᵐ q : P, q ≠ y := fun y => by rw [ae_iff]; simp
   filter_upwards [nn ((a, 0), 0), nn ((b, 0), 0)] with q h1 h2
   have m2 := sq_nonneg m
   have pos : ∀ c : ℝ, q ≠ ((c, 0), 0) → 0 < ‖(((c, 0), 0) : P) - q‖ ∧ ‖(((c, 0), 0) : P) - q‖ ≤ √(nsq (((c, 0), 0) - q) + m ^ 2) := by
     intro c hc
     refine ⟨norm_pos_iff.2 (snz.2 (Ne.symm hc)), le_sqrt_of_sq_le ?_⟩
     linarith [sq_le_nsq (((c, 0), 0) - q)]
   obtain ⟨p1, l1⟩ := pos a h1
   obtain ⟨p2, l2⟩ := pos b h2
   have sq : ∀ c : ℝ, K m (((c, 0), 0) - q) = 1 / √(nsq (((c, 0), 0) - q) + m ^ 2) ^ 2 := by
     intro c; rw [sq_sqrt (by have := nsq_nonneg (((c, 0), 0) - q); linarith)]; rfl
   have dd : |√(nsq (((a, 0), 0) - q) + m ^ 2) - √(nsq (((b, 0), 0) - q) + m ^ 2)| ≤ d := by
     have := sqrt_dist (x := a - q.1.1) (y := b - q.1.1) (c := (0 - q.1.2) ^ 2 + (0 - q.2) ^ 2 + m ^ 2) (by pos)
     rw [sub_sub_sub_cancel_right] at this
     convert this using 4 <;> · unfold nsq; simp only [Prod.fst_sub, Prod.snd_sub]; ring
   rw [sq a, sq b]
   refine (ker_hoelder (p1.trans_le l1) (p2.trans_le l2) dd).trans ?_
   have r1 := rnp p1 l1 (show (-(11 / 4) : ℝ) ≤ 0 by norm_num)
   have r2 := rnp p2 l2 (show (-(11 / 4) : ℝ) ≤ 0 by norm_num)
   exact mlm (add_le_add r1 r2) (by pos)
 have mm : ∀ c : ℝ, Measurable fun q : P => Ж (‖(((c, 0), 0) : P) - q‖ ^ Д) := fun c => by fun_prop
 have key : ‖pot m ((a, 0), 0) - pot m ((b, 0), 0)‖ₑ ≤ Ж (2 * (C + C) * d ^ Л) := by
   unfold pot
   rw [← isu (nK_int _ _) (nK_int _ _)]
   calc _ ≤ ∫⁻ q : P, ‖n q * K m (((a, 0), 0) - q) - n q * K m (((b, 0), 0) - q)‖ₑ :=
         eil _
     _ ≤ ∫⁻ q in Bx, Ж (2 * d ^ Л) * (Ж (‖(((a, 0), 0) : P) - q‖ ^ Д) + Ж (‖(((b, 0), 0) : P) - q‖ ^ Д)) := by
         rw [← lii Bx_meas]
         refine lma ?_
         filter_upwards [ptw] with q hq
         by_cases hB : q ∈ Bx
         · rw [iom hB, ← mul_sub, ← ofReal_add (by pos) (by pos), ← ofm (by pos), ← ofReal_norm]
           refine ole ?_
           rw [nea, abs_mul, abs_of_nonneg (n_nonneg q)]
           exact (mul_le_of_le_one_left (abn _) (n_le q)).trans hq
         · rw [n_offB hB]; simp
     _ ≤ Ж (2 * d ^ Л) * (Ж C + Ж C) := by
         rw [lcm _ (show Measurable fun q : P =>
           Ж (‖(((a, 0), 0) : P) - q‖ ^ Д) + Ж (‖(((b, 0), 0) : P) - q‖ ^ Д) from (mm a).add (mm b)),
           lal (mm a)]
         gcongr
         · exact hC _
         · exact hC _
     _ = _ := by
         rw [← ofReal_add C0 C0, ← ofm (by pos)]; congr 1; ring
 rwa [← ofReal_norm, oli (by pos), nea] at key

lemma gam_hoelder : ∃ C : ℝ, 0 ≤ C ∧ ∀ m q q' : ℝ, 1 / 4 ≤ q → 1 / 4 ≤ q' →
   |gam m q - gam m q'| ≤ C * |q - q'| ^ Л := by
 obtain ⟨C, C0, hC⟩ := pot_hoelder
 refine ⟨C, C0, fun m q q' h h' => (hC m _ _).trans ?_⟩
 refine mlm (rpow_le_rpow (abn _) ?_ (by norm_num)) C0
 have a := sq_sqrt (show 0 ≤ q by linarith)
 have b := sq_sqrt (show 0 ≤ q' by linarith)
 have a1 : 1 / 2 ≤ √q := le_sqrt_of_sq_le (by linarith)
 have b1 : 1 / 2 ≤ √q' := le_sqrt_of_sq_le (by linarith)
 have e : q - q' = (√q - √q') * (√q + √q') := by nlinarith
 rw [e, abs_mul, aop (show 0 < √q + √q' by linarith)]
 exact le_mul_of_one_le_right (abn _) (by linarith)

lemma tr_int {g : ℝ → ℝ} (gm : Measurable g) : ∫ x : ℝ², g (tr x) = π * ∫ X in Ioi (0:ℝ), g X := by
 rw [← integral_map tr_meas.aemeasurable gm.aestronglyMeasurable, tr_map, integral_smul_measure, toReal_ofReal pi_pos.le, smul_eq_mul]

lemma tr_ae : ∀ᵐ x : ℝ², 0 < tr x := by
 have : ∀ᵐ x : ℝ², x ≠ 0 := by rw [ae_iff]; simp
 filter_upwards [this] with x hx
 unfold tr
 by_contra hc
 exact hx (Prod.ext (by simp only [Prod.fst_zero]; nlinarith [sq_nonneg x.1, sq_nonneg x.2]) (by simp only [Prod.snd_zero]; nlinarith [sq_nonneg x.1, sq_nonneg x.2]))

lemma F_pot (h m : ℝ) (x : ℝ²) (z : ℝ) : F h m (x, z) = pot m (x, z - h) - pot m (x, z + h) := by
 have pt : ∀ (c : ℝ) (q : P), n (sh (-c) q) * K m ((x, z - c) - sh (-c) q) = n (q.1, q.2 - c) * K m ((x, z) - q) := by
   intro c q
   rw [show ((x, z - c) : P) = sh (-c) (x, z) by unfold sh; rw [sub_eq_add_neg], sh_sub]
   rw [show sh (-c) q = (q.1, q.2 - c) by unfold sh; rw [sub_eq_add_neg]]
 have ii : ∀ c : ℝ, Integrable fun q' : P => n (q'.1, q'.2 - c) * K m ((x, z) - q') := fun c =>
   (((sh_mp (-c)).integrable_comp_emb (sh_me (-c))).2 (nK_int m (x, z - c))).congr (ae_of_all _ (pt c))
 have sft : ∀ c : ℝ, ∫ q', n (q'.1, q'.2 - c) * K m ((x, z) - q') = pot m (x, z - c) := fun c =>
   (ica (ae_of_all _ fun q => (pt c q).symm)).trans ((sh_mp (-c)).integral_comp (sh_me (-c)) fun q => n q * K m ((x, z - c) - q))
 have s2 := sft (-h)
 rw [sub_neg_eq_add] at s2
 rw [← sft h, ← s2, ← isu (ii h) (ii (-h)), F]
 refine ica (ae_of_all _ fun q => ?_)
 simp only [f, sub_neg_eq_add]; ring

lemma gam_ii (m a b : ℝ) : IntervalIntegrable (gam m) volume a b := by
 obtain ⟨C, _, hC⟩ := pot_le
 refine (intervalIntegrable_const (c := C)).mono_fun (gam_meas m).aestronglyMeasurable (ae_of_all _ fun q => ?_)
 show |gam m q| ≤ |C|
 exact (hC m _).trans (le_abs_self _)

lemma cut {a : ℝ} (ha : a ≤ 1) (ψ : ℝ → ℝ) : ∫ X in Ioi (0:ℝ), (if X + a < 1 then 1 else 0) * ψ X = ∫ X in (0:ℝ)..(1 - a), ψ X := by
 rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
 congr 1
 funext X
 by_cases h1 : 0 < X
 · by_cases h2 : X + a < 1
   · rw [iom (show X ∈ Ioi 0 from h1), iom (show X ∈ Ioo 0 (1 - a) from ⟨h1, by linarith⟩)]; simp [h2]
   · rw [iom (show X ∈ Ioi 0 from h1), ion (fun h => h2 (by linarith [h.2]))]
     simp [h2]
 · rw [ion (show X ∉ Ioi 0 from h1), ion (fun h => h1 h.1)]

lemma av_formula {h m z : ℝ} (m0 : 0 ≤ m) (h1 : (z - h) ^ 2 < 1) (h2 : (z + h) ^ 2 < 1) : av h m z = π * ((∫ q in (1 - 4 * h * z)..1, gam m q) - ∫ q in (1:ℝ)..(1 + 4 * h * z), gam m q) := by
 set a := (z - h) ^ 2 with ha
 set b := (z + h) ^ 2 with hb
 have ba : b - a = 4 * h * z := by rw [ha, hb]; ring
 set ψ : ℝ → ℝ := fun X => gam m (X + a) - gam m (X + b) with hψ
 have ψm : Measurable ψ := ((gam_meas m).comp (measurable_add_const a)).sub ((gam_meas m).comp (measurable_add_const b))
 have cm : ∀ c : ℝ, Measurable fun X : ℝ => (if X + c < 1 then (1:ℝ) else 0) := fun c =>
   Measurable.ite (measurableSet_lt (by fun_prop) mco) mco mco
 obtain ⟨C, _, hC⟩ := pot_le
 have ci : ∀ c : ℝ, IntegrableOn (fun X => (if X + c < 1 then (1:ℝ) else 0) * ψ X) (Ioi 0) := by
   intro c
   have i0 : IntegrableOn (fun X => (if X + c < 1 then (1:ℝ) else 0)) (Ioi 0) := by
     have : (fun X => (if X + c < 1 then (1:ℝ) else 0)) = (Iio (1 - c)).indicator 1 := by
       funext X; rw [indicator_apply]; simp only [mem_Iio, lt_sub_iff_add_lt, Pi.one_apply]
     rw [this, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
     exact integrableOn_const (by simp)
   refine i0.mul_bdd (c := C + C) ψm.aestronglyMeasurable (ae_of_all _ fun X => ?_)
   rw [nea]
   exact (abs_sub _ _).trans (add_le_add (hC m _) (hC m _))
 have step : av h m z = ∫ x : ℝ², (fun X => (if X + a < 1 then (1:ℝ) else 0) * ψ X - (if X + b < 1 then 1 else 0) * ψ X) (tr x) := by
   unfold av
   refine ica ?_
   filter_upwards [tr_ae] with x hx
   have p1 : ∀ c : ℝ, pot m (x, c) = gam m (tr x + c ^ 2) := fun c => pot_gam m0 (p := (x, c)) hx
   rw [F_pot, p1, p1]
   unfold f n nsq tr
   simp only [hψ, ← ha, ← hb]
   ring
 have gm : Measurable fun X => (if X + a < 1 then (1:ℝ) else 0) * ψ X - (if X + b < 1 then 1 else 0) * ψ X := ((cm a).mul ψm).sub ((cm b).mul ψm)
 rw [step, tr_int gm, isu (ci a) (ci b), cut h1.le, cut h2.le]
 have j : ∀ c u v : ℝ, IntervalIntegrable (fun X => gam m (X + c)) volume u v := by
   intro c u v
   have := (gam_ii m (u + c) (v + c)).comp_add_right c
   simpa using this
 have jψ : ∀ u v, IntervalIntegrable ψ volume u v := fun u v => (j a u v).sub (j b u v)
 rw [intervalIntegral.integral_interval_sub_left (jψ 0 (1 - a)) (jψ 0 (1 - b))]
 rw [hψ, intervalIntegral.integral_sub (j a _ _) (j b _ _), intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right]
 rw [show 1 - b + a = 1 - 4 * h * z by linarith, sub_add_cancel, sub_add_cancel, show 1 - a + b = 1 + 4 * h * z by linarith]

lemma gam_jj (m a b c : ℝ) : IntervalIntegrable (fun t => gam m (a - t)) volume 0 c ∧ IntervalIntegrable (fun t => gam m (b + t)) volume 0 c := by
 have p := (gam_ii m (a - 0) (a - c)).comp_sub_left a
 have q := (gam_ii m (b + 0) (b + c)).comp_add_left b
 simp only [_root_.sub_sub_cancel, _root_.add_sub_cancel_left] at p q
 exact ⟨p, q⟩

lemma av_incr {h m z s : ℝ} (m0 : 0 ≤ m) (h1 : (z - h) ^ 2 < 1) (h2 : (z + h) ^ 2 < 1) (h3 : (z + s - h) ^ 2 < 1) (h4 : (z + s + h) ^ 2 < 1) : av h m (z + s) - av h m z = π * ∫ t in (0:ℝ)..(4 * h * s), (gam m (1 - 4 * h * z - t) - gam m (1 + 4 * h * z + t)) := by
 have ii := gam_ii m
 rw [av_formula m0 h1 h2, av_formula m0 h3 h4, ← mul_sub]
 congr 1
 have e1 := intervalIntegral.integral_add_adjacent_intervals (ii (1 - 4 * h * (z + s)) (1 - 4 * h * z)) (ii (1 - 4 * h * z) 1)
 have e2 := intervalIntegral.integral_add_adjacent_intervals (ii 1 (1 + 4 * h * z)) (ii (1 + 4 * h * z) (1 + 4 * h * (z + s)))
 obtain ⟨j1, j2⟩ := gam_jj m (1 - 4 * h * z) (1 + 4 * h * z) (4 * h * s)
 rw [intervalIntegral.integral_sub j1 j2, intervalIntegral.integral_comp_sub_left (gam m), intervalIntegral.integral_comp_add_left (gam m), sub_zero, add_zero, show 1 - 4 * h * z - 4 * h * s = 1 - 4 * h * (z + s) by ring, show 1 + 4 * h * z + 4 * h * s = 1 + 4 * h * (z + s) by ring]
 linarith

lemma av_second {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : ∃ C, 0 ≤ C ∧ ∀ m z x s : ℝ, 0 ≤ m →
   |z| ≤ (1 - h) / 2 → |z + s| ≤ (1 - h) / 2 → |x| ≤ (1 - h) / 2 → |x + s| ≤ (1 - h) / 2 →
     |(av h m (z + s) - av h m z) - (av h m (x + s) - av h m x)| ≤ C * |s| * |z - x| ^ Л := by
 obtain ⟨C, C0, hC⟩ := gam_hoelder
 have pp := pi_pos
 refine ⟨π * (C * (4 * h) ^ Л + C * (4 * h) ^ Л) * (4 * h), by pos, fun m z x s m0 z1 z2 x1 x2 => ?_⟩
 have ball : ∀ y : ℝ, |y| ≤ (1 - h) / 2 → (y - h) ^ 2 < 1 ∧ (y + h) ^ 2 < 1 := by
   intro y hy
   have := abl.1 hy
   constructor <;> nlinarith
 rw [av_incr m0 (ball z z1).1 (ball z z1).2 (ball _ z2).1 (ball _ z2).2, av_incr m0 (ball x x1).1 (ball x x1).2 (ball _ x2).1 (ball _ x2).2, ← mul_sub]
 have j : ∀ y, IntervalIntegrable (fun t => gam m (1 - 4 * h * y - t) - gam m (1 + 4 * h * y + t)) volume 0 (4 * h * s) := fun y =>
   (gam_jj m (1 - 4 * h * y) (1 + 4 * h * y) _).1.sub (gam_jj m (1 - 4 * h * y) (1 + 4 * h * y) _).2
 rw [← intervalIntegral.integral_sub (j z) (j x), abs_mul, aop pp]
 have q : ∀ y : ℝ, |y| ≤ (1 - h) / 2 → |4 * h * y| ≤ 1 / 2 := by
   intro y hy
   rw [abs_mul, aop (show 0 < 4 * h by linarith)]
   calc _ ≤ 4 * h * ((1 - h) / 2) := by gcongr
     _ ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * h - 1)]
 have bd : ∀ t ∈ uIoc 0 (4 * h * s), ‖(gam m (1 - 4 * h * z - t) - gam m (1 + 4 * h * z + t)) - (gam m (1 - 4 * h * x - t) - gam m (1 + 4 * h * x + t))‖ ≤ (C * (4 * h) ^ Л + C * (4 * h) ^ Л) * |z - x| ^ Л := by
   intro t ht
   have rng : ∀ y : ℝ, |y| ≤ (1 - h) / 2 → |y + s| ≤ (1 - h) / 2 → |4 * h * y + t| ≤ 1 / 2 := by
     intro y y1 y2
     have a := abl.1 (q y y1)
     have b := abl.1 (q _ y2)
     rw [mul_add] at b
     rw [abl]
     rcases le_total 0 (4 * h * s) with hs | hs
     · rw [uIoc_of_le hs] at ht; constructor <;> linarith [ht.1, ht.2]
     · rw [uIoc_of_ge hs] at ht; constructor <;> linarith [ht.1, ht.2]
   have r1 := abl.1 (rng z z1 z2)
   have r2 := abl.1 (rng x x1 x2)
   have H1 := hC m (1 - 4 * h * z - t) (1 - 4 * h * x - t) (by linarith) (by linarith)
   have H2 := hC m (1 + 4 * h * z + t) (1 + 4 * h * x + t) (by linarith) (by linarith)
   have h4 : 0 < 4 * h := by linarith
   rw [show 1 - 4 * h * z - t - (1 - 4 * h * x - t) = -(4 * h * (z - x)) by ring, abs_neg, abs_mul, aop h4, mul_rpow h4.le (abn _)] at H1
   rw [show 1 + 4 * h * z + t - (1 + 4 * h * x + t) = 4 * h * (z - x) by ring, abs_mul, aop h4, mul_rpow h4.le (abn _)] at H2
   rw [show ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) by intros; ring, nea]
   refine (abs_sub _ _).trans ((add_le_add H1 H2).trans (le_of_eq (by ring)))
 have := intervalIntegral.norm_integral_le_of_norm_le_const bd
 rw [nea, sub_zero, abs_mul, aop (show 0 < 4 * h by linarith)] at this
 calc _ ≤ π * _ := mlm this pp.le
   _ = _ := by ring

lemma W_ne {k : ℝ} {w : ℂ} (hw : 0 < w.im) (z : ℝ) : w - (k * z : ℝ) ≠ 0 := Core.ne hw _

lemma W_far {k ρ : ℝ} (k0 : 0 < k) (ρ0 : 0 < ρ) {w : ℂ} (hn : ‖w‖ ≤ k * ρ / 2) {z : ℝ} (hz : ρ ≤ |z|) : ‖W k w z‖ ≤ 2 / (k * ρ) := by
 unfold W
 rw [norm_inv, ← one_div, div_le_div_iff₀ (norm_pos_iff.2 ?_) (by pos)]
 · have h1 : ‖((k * z : ℝ) : ℂ)‖ - ‖w‖ ≤ ‖w - (k * z : ℝ)‖ := by
     rw [norm_sub_rev]; exact norm_sub_norm_le _ _
   rw [cnr, nea, abs_mul, aop k0] at h1
   have := mlm hz k0.le
   linarith
 · intro h
   have h1 : ‖w‖ = k * |z| := by
     rw [sub_eq_zero.1 h, cnr, nea, abs_mul, aop k0]
   have := mlm hz k0.le
   have : 0 < k * ρ := mul_pos k0 ρ0
   linarith

lemma W_sq {k ρ : ℝ} (k0 : 0 < k) (ρ0 : 0 < ρ) {w : ℂ} (hw : 0 < w.im) (hn : ‖w‖ ≤ k * ρ / 2) : ‖∫ z in Icc (-ρ) ρ, W k w z * W k w z‖ ≤ 4 / (k ^ 2 * ρ) := by
 have d : ∀ z : ℝ, HasDerivAt (fun z : ℝ => W k w z / k) (W k w z * W k w z) z := by
   intro z
   have h1 : HasDerivAt (fun x : ℂ => w - k * x) (-k) (z : ℂ) := by
     simpa using ((hasDerivAt_id (z : ℂ)).const_mul (k : ℂ)).const_sub w
   have h0 : w - k * (z : ℂ) ≠ 0 := by have := W_ne (k := k) hw z; push_cast at this; exact this
   have h2 := ((h1.inv h0).div_const (k : ℂ)).comp_ofReal
   have kc : (k : ℂ) ≠ 0 := by exact_mod_cast k0.ne'
   have e : (fun z : ℝ => W k w z / k) = fun z : ℝ => (fun x : ℂ => w - k * x)⁻¹ (z : ℂ) / k := by
     funext z; simp [W]
   rw [e]
   refine h2.congr_deriv ?_
   unfold W; push_cast; field_simp
 have cW : Continuous fun z => W k w z * W k w z := by
   have : Continuous (W k w) := by
     unfold W
     exact Continuous.inv₀ (by fun_prop) fun z => W_ne hw z
   exact this.mul this
 rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => d z) (cW.intervalIntegrable _ _)]
 have b1 := W_far k0 ρ0 hn (z := ρ) (le_abs_self _)
 have b2 := W_far k0 ρ0 hn (z := -ρ) (by rw [abs_neg]; exact le_abs_self _)
 calc _ ≤ ‖W k w ρ / k‖ + ‖W k w (-ρ) / k‖ := norm_sub_le _ _
   _ ≤ 2 / (k * ρ) / k + 2 / (k * ρ) / k := by
       rw [norm_div, norm_div, cnr, nea, aop k0]
       gcongr
   _ = _ := by field_simp; ring

end R12.E12B.Geo
end

noncomputable section
open MeasureTheory Set Filter Topology Complex
namespace R12.E12B.Core

lemma lim {α : Type} {l : Filter α} {g : α → ℂ} {a : ℂ} {d : α → ℝ} {C : ℝ} (hd : Tendsto d l (𝓝 0)) (h : ∀ᶠ x in l, ‖g x - a‖ ≤ C * √(d x)) : Tendsto g l (𝓝 a) := by
 rw [tendsto_iff_norm_sub_tendsto_zero]
 refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h ?_
 simpa using hd.sqrt.const_mul C

/-- The open half disc. -/
def H (r : ℝ) : Set ℂ := {w | 0 < w.im ∧ ‖w‖ < r}
/-- The half disc with its real diameter. -/
def Hc (r : ℝ) : Set ℂ := {w | 0 ≤ w.im ∧ ‖w‖ < r}

lemma up {f : ℂ → ℂ} {r C : ℝ} (hf : ∀ w ∈ H (3 * r), DifferentiableAt ℂ f w) (hb : ∀ w ∈ H (3 * r), ‖deriv f w‖ ≤ C / √w.im) (C0 : 0 ≤ C) {w : ℂ} (hw : w ∈ H r) {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 2 * r) : ‖f (w + d * I) - f w‖ ≤ 2 * C * √d := by
 have e0 : 0 < w.im := hw.1
 have im : ∀ t : ℝ, (w + t * I).im = w.im + t := fun t => by simp
 have mem : ∀ t ∈ Icc 0 d, w + t * I ∈ H (3 * r) := by
   intro t ht
   refine ⟨by rw [im]; linarith [ht.1], ?_⟩
   calc _ ≤ ‖w‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
     _ = ‖w‖ + t := by simp [abs_of_nonneg ht.1]
     _ < 3 * r := by linarith [hw.2, ht.2]
 have dg : ∀ t ∈ Icc 0 d, HasDerivAt (fun t : ℝ => f (w + t * I) - f w) (deriv f (w + t * I) * I) t := by
   intro t ht
   have h1 : HasDerivAt (fun z : ℂ => w + z * I) I (t : ℂ) := by
     simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add w
   have h2 := ((hf _ (mem t ht)).hasDerivAt.comp (t : ℂ) h1).comp_ofReal
   exact h2.sub_const _
 have B : ∀ t ∈ Icc 0 d, HasDerivAt (fun t : ℝ => 2 * C * (√(w.im + t) - √w.im)) (C / √(w.im + t)) t := by
   intro t ht
   have p : 0 < w.im + t := by linarith [ht.1]
   have h1 : HasDerivAt (fun t : ℝ => w.im + t) 1 t := (hasDerivAt_id t).const_add _
   have := ((h1.sqrt p.ne').sub_const (√w.im)).const_mul (2 * C)
   convert this using 1
   field_simp
 have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t : ℝ => f (w + t * I) - f w) (f' := fun t => deriv f (w + t * I) * I) (B := fun t : ℝ => 2 * C * (√(w.im + t) - √w.im)) (B' := fun t => C / √(w.im + t)) (a := 0) (b := d) (fun t ht => (dg t ht).continuousAt.continuousWithinAt) (fun t ht => (dg t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp) (fun t ht => (B t ht).continuousAt.continuousWithinAt) (fun t ht => (B t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun t ht => by
     have := hb _ (mem t (Ico_subset_Icc_self ht))
     rw [im] at this
     simpa using this) (x := d) ⟨d0, le_rfl⟩
 refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
 have : √(w.im + d) ≤ √w.im + √d := by
   rw [Real.sqrt_le_left (by positivity)]
   nlinarith [Real.sq_sqrt e0.le, Real.sq_sqrt d0, Real.sqrt_nonneg w.im, Real.sqrt_nonneg d, mul_nonneg (Real.sqrt_nonneg w.im) (Real.sqrt_nonneg d)]
 linarith

lemma holder {f : ℂ → ℂ} {r C : ℝ} (hf : ∀ w ∈ H (3 * r), DifferentiableAt ℂ f w) (hb : ∀ w ∈ H (3 * r), ‖deriv f w‖ ≤ C / √w.im) (C0 : 0 ≤ C) {a b : ℂ} (ha : a ∈ H r) (hb' : b ∈ H r) : ‖f a - f b‖ ≤ 5 * C * √‖a - b‖ := by
 rcases eq_or_ne a b with rfl | ne
 · simp
 set d := ‖a - b‖ with hd
 have d0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 ne)
 have d1 : d ≤ 2 * r := by
   have := norm_sub_le a b
   linarith [ha.2, hb'.2]
 have u1 := up hf hb C0 ha d0.le d1
 have u2 := up hf hb C0 hb' d0.le d1
 have m : ‖f (a + d * I) - f (b + d * I)‖ ≤ C * √d := by
   let S : Set ℂ := {w | d ≤ w.im} ∩ Metric.ball 0 (3 * r)
   have cS : Convex ℝ S := (convex_halfSpace_ge (𝕜 := ℝ) Complex.imLm.isLinear d).inter (convex_ball _ _)
   have sH : ∀ w ∈ S, w ∈ H (3 * r) := fun w hw =>
     ⟨d0.trans_le hw.1, by simpa using hw.2⟩
   have mS : ∀ w ∈ H r, w + d * I ∈ S := by
     intro w hw
     refine ⟨by simp [hw.1.le], ?_⟩
     rw [mem_ball_zero_iff]
     calc _ ≤ ‖w‖ + ‖(d : ℂ) * I‖ := norm_add_le _ _
       _ = ‖w‖ + d := by simp [abs_of_pos d0]
       _ < 3 * r := by linarith [hw.2]
   have := cS.norm_image_sub_le_of_norm_deriv_le (f := f) (C := C / √d) (fun w hw => hf w (sH w hw)) (fun w hw => (hb w (sH w hw)).trans (div_le_div_of_nonneg_left C0 (Real.sqrt_pos.2 d0) (Real.sqrt_le_sqrt hw.1))) (mS b hb') (mS a ha)
   rw [add_sub_add_right_eq_sub, ← hd] at this
   refine this.trans (le_of_eq ?_)
   have h2 := Real.mul_self_sqrt d0.le
   have h3 : √d ≠ 0 := (Real.sqrt_pos.2 d0).ne'
   field_simp
   nlinarith
 calc ‖f a - f b‖ = ‖(f (a + d * I) - f (b + d * I)) - (f (a + d * I) - f a)
       + (f (b + d * I) - f b)‖ := by congr 1; ring
   _ ≤ C * √d + 2 * C * √d + 2 * C * √d := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add m u1)) u2)
   _ = 5 * C * √d := by ring

lemma Hc_closure {r : ℝ} {x : ℂ} (hx : x ∈ Hc r) : (𝓝[H r] x).NeBot := by
 have t : Tendsto (fun η : ℝ => x + η * I) (𝓝[>] 0) (𝓝[H r] x) := by
   have t0 : Tendsto (fun η : ℝ => x + η * I) (𝓝 0) (𝓝 x) := by
     have : Continuous fun η : ℝ => x + η * I := by fun_prop
     simpa using this.tendsto 0
   refine tendsto_nhdsWithin_iff.2 ⟨t0.mono_left nhdsWithin_le_nhds, ?_⟩
   have e : ∀ᶠ η : ℝ in 𝓝 0, ‖x + η * I‖ < r := t0.norm.eventually (gt_mem_nhds hx.2)
   filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with η h1 h2
   exact ⟨by simpa using add_pos_of_nonneg_of_pos hx.1 h2, h1⟩
 exact t.neBot

lemma extend {f : ℂ → ℂ} {r C : ℝ} (h : ∀ a ∈ H r, ∀ b ∈ H r, ‖f a - f b‖ ≤ C * √‖a - b‖) : ∃ V : ℂ → ℂ, (∀ w ∈ H r, V w = f w) ∧ (∀ a ∈ Hc r, ∀ b ∈ Hc r, ‖V a - V b‖ ≤ C * √‖a - b‖) := by
 have ex : ∀ x ∈ Hc r, ∃ L, Tendsto f (𝓝[H r] x) (𝓝 L) := by
   intro x hx
   have := Hc_closure hx
   refine cauchy_iff_exists_le_nhds.1 ?_
   rw [cauchy_map_iff]
   refine ⟨inferInstance, ?_⟩
   rw [tendsto_uniformity_iff_dist_tendsto_zero]
   have t1 : Tendsto (fun p : ℂ × ℂ => C * √‖p.1 - p.2‖) (𝓝[H r] x ×ˢ 𝓝[H r] x) (𝓝 0) := by
     have c : Continuous fun p : ℂ × ℂ => C * √‖p.1 - p.2‖ := by fun_prop
     have := c.tendsto (x, x)
     rw [nhds_prod_eq] at this
     simpa using this.mono_left (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
   refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ t1
   filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
   rw [dist_eq_norm]
   exact h _ hp.1 _ hp.2
 let V := extendFrom (H r) f
 have hV : ∀ x ∈ Hc r, Tendsto f (𝓝[H r] x) (𝓝 (V x)) := fun x hx => tendsto_extendFrom (ex x hx)
 have HHc : ∀ x ∈ H r, x ∈ Hc r := fun x hx => ⟨hx.1.le, hx.2⟩
 have half : ∀ a ∈ Hc r, ∀ b ∈ H r, ‖V a - f b‖ ≤ C * √‖a - b‖ := by
   intro a ha b hb
   have := Hc_closure ha
   have t1 : Tendsto (fun x => ‖f x - f b‖) (𝓝[H r] a) (𝓝 ‖V a - f b‖) := ((hV a ha).sub_const _).norm
   have t2 : Tendsto (fun x => C * √‖x - b‖) (𝓝[H r] a) (𝓝 (C * √‖a - b‖)) := by
     have c : Continuous fun x : ℂ => C * √‖x - b‖ := by fun_prop
     exact (c.tendsto a).mono_left nhdsWithin_le_nhds
   refine le_of_tendsto_of_tendsto t1 t2 ?_
   filter_upwards [self_mem_nhdsWithin] with x hx using h x hx b hb
 refine ⟨V, fun w hw => ?_, fun a ha b hb => ?_⟩
 · have := half w (HHc w hw) w hw
   simp only [sub_self, norm_zero, Real.sqrt_zero, mul_zero] at this
   exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
 · have := Hc_closure hb
   have t1 : Tendsto (fun x => ‖V a - f x‖) (𝓝[H r] b) (𝓝 ‖V a - V b‖) := (tendsto_const_nhds.sub (hV b hb)).norm
   have t2 : Tendsto (fun x => C * √‖a - x‖) (𝓝[H r] b) (𝓝 (C * √‖a - b‖)) := by
     have c : Continuous fun x : ℂ => C * √‖a - x‖ := by fun_prop
     exact (c.tendsto b).mono_left nhdsWithin_le_nhds
   refine le_of_tendsto_of_tendsto t1 t2 ?_
   filter_upwards [self_mem_nhdsWithin] with x hx using half a ha x hx

end R12.E12B.Core
end

#print axioms R12.E12B.Geo.av_second
#print axioms R12.E12B.Core.holder