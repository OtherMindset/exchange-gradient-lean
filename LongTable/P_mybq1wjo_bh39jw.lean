import LongTable.P_mybpyksg_q8yzhu
import LongTable.P_mybooytb_mjdm6p
import LongTable.P_mybkqbxl_pnq9uj

/-!
Exchange gradient, Z17A file 3 of 4 (supporting). `dense`: a property of functions on `[0,R]` that holds for `1`
and all `y/(y+t)`, `t > 0`, and passes to linear combinations and uniform limits holds for every continuous
function. `limit`: hence, by the uniform bound of file 2 and the known limits for the bare and the Yukawa
interaction, the box coefficients converge for every kernel `h(|p|²)/|p|²` with `h` continuous on `[0,100]`.
`nu`: what this gives for the gradient coefficient, from the results on the class `Regulator` of mybkmwm0-txx7vy.
-/
noncomputable section
open MeasureTheory Set Filter Topology Real
set_option maxHeartbeats 800000
namespace R17.Z17A.Lim

/-- A property of functions on `[0,R]` that holds for `1` and the Yukawa functions `y/(y+t)`, passes to linear
combinations and to uniform limits, holds for every continuous function. -/
theorem dense {R : ℝ} (R0 : 0 < R) {V : (ℝ → ℝ) → Prop} (one : V fun _ => 1)
    (yk : ∀ t : ℝ, 0 < t → V fun y => y / (y + t))
    (lin : ∀ f g : ℝ → ℝ, ∀ a b : ℝ, V f → V g → V fun y => a * f y + b * g y)
    (cl : ∀ h : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → ∃ f, V f ∧ ∀ y, 0 ≤ y → y ≤ R → |h y - f y| ≤ ε) → V h)
    {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 R)) : V h := by
  have eq : ∀ f h : ℝ → ℝ, V f → (∀ y, 0 ≤ y → y ≤ R → h y = f y) → V h := fun f h hf e =>
    cl h fun ε ε0 => ⟨f, hf, fun y a b => by rw [e y a b, sub_self, abs_zero]; exact ε0.le⟩
  have inv : ∀ t : ℝ, 0 < t → V fun y => 1 / (y + t) := fun t t0 =>
    eq _ _ (lin _ _ (1 / t) (-(1 / t)) one (yk t t0)) fun y y0 _ => by
      have : y + t ≠ 0 := by positivity
      field_simp; ring
  have step : ∀ n : ℕ, ∀ s t : ℝ, 0 < s → 0 < t → V fun y => 1 / (y + s) * (1 / (y + t)) ^ n := by
    intro n
    induction n with
    | zero => intro s t s0 _; exact eq _ _ (inv s s0) fun y _ _ => by simp
    | succ n ih =>
      have ne : ∀ s t : ℝ, 0 < s → 0 < t → s ≠ t → V fun y => 1 / (y + s) * (1 / (y + t)) ^ (n + 1) := by
        intro s t s0 t0 st
        have d : t - s ≠ 0 := sub_ne_zero.2 st.symm
        refine eq _ _ (lin _ _ (1 / (t - s)) (-(1 / (t - s))) (ih s t s0 t0) (ih t t t0 t0)) fun y y0 _ => ?_
        have a : y + s ≠ 0 := by positivity
        have b : y + t ≠ 0 := by positivity
        rw [pow_succ]
        generalize (1 / (y + t)) ^ n = q
        field_simp; ring
      intro s t s0 t0
      by_cases st : s = t
      · subst st
        refine cl _ fun ε ε0 => ⟨_, ne (s + ε * (s ^ 2 * s ^ (n + 1))) s (by positivity) s0 (by
          have : 0 < ε * (s ^ 2 * s ^ (n + 1)) := by positivity
          linarith), fun y y0 _ => ?_⟩
        set δ := ε * (s ^ 2 * s ^ (n + 1)) with hδ
        have δ0 : 0 < δ := by positivity
        have ys : 0 < y + s := by positivity
        have e : 1 / (y + s) * (1 / (y + s)) ^ (n + 1) - 1 / (y + (s + δ)) * (1 / (y + s)) ^ (n + 1)
            = δ * (1 / (y + s) * (1 / (y + (s + δ))) * (1 / (y + s)) ^ (n + 1)) := by
          have : y + (s + δ) ≠ 0 := by positivity
          generalize (1 / (y + s)) ^ (n + 1) = q
          field_simp; ring
        have i1 : 1 / (y + s) ≤ 1 / s := one_div_le_one_div_of_le s0 (by linarith)
        have i2 : 1 / (y + (s + δ)) ≤ 1 / s := one_div_le_one_div_of_le s0 (by linarith)
        rw [e, abs_of_nonneg (by positivity)]
        calc _ ≤ δ * (1 / s * (1 / s) * (1 / s) ^ (n + 1)) := by gcongr
          _ = ε := by rw [hδ, one_div_pow]; field_simp
      · exact ne s t s0 t0 st
  have pw : ∀ n : ℕ, V fun y => (1 / (y + 1)) ^ n := fun n => by
    cases n with
    | zero => exact eq _ _ one fun y _ _ => by simp
    | succ n => exact eq _ _ (step n 1 1 one_pos one_pos) fun y _ _ => by rw [pow_succ, mul_comm]
  have pol : ∀ p : Polynomial ℝ, V fun y => p.eval (1 / (y + 1)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact eq _ _ (lin _ _ 1 1 hp hq) fun y _ _ => by rw [Polynomial.eval_add]; ring
    | monomial n a => exact eq _ _ (lin _ _ a 0 (pw n) one) fun y _ _ => by rw [Polynomial.eval_monomial]; ring
  refine cl h fun ε ε0 => ?_
  have c : ContinuousOn (fun r : ℝ => h (1 / r - 1)) (Icc (1 / (R + 1)) 1) := by
    have r1 : 0 < 1 / (R + 1) := by positivity
    refine hc.comp ((continuousOn_const.div continuousOn_id fun r hr => (r1.trans_le hr.1).ne').sub continuousOn_const) fun r hr => ?_
    have r0 : 0 < r := r1.trans_le hr.1
    have x := hr.1
    rw [div_le_iff₀ (by positivity)] at x
    constructor
    · rw [sub_nonneg, le_div_iff₀ r0]; linarith [hr.2]
    · rw [sub_le_iff_le_add, div_le_iff₀ r0]; linarith
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn _ _ _ c ε ε0
  refine ⟨_, pol p, fun y y0 yR => ?_⟩
  have := hp (1 / (y + 1)) ⟨one_div_le_one_div_of_le (by positivity) (by linarith), by
    rw [div_le_one (by positivity)]; linarith⟩
  rw [abs_sub_comm] at this
  convert this.le using 3
  rw [one_div_one_div]; ring_nf

open R11.E11.Final (P)
open R11.E11.Geo (J dist2 fk occ vv)
open R12.E12C.Box (Z Big pt sh fz dz oz ez)
open R12.E12C.Limit
open R17.Z17A.Bound (S w bound Cb)
variable {k : ℝ} {j : ℕ}
def cs (k : ℝ) : ℝ := 8 * π / (k ^ 2 * (2 * π) ^ 6)
lemma Ebox_S (k0 : 0 < k) (j0 : 0 < j) {B : Finset Z} (hB : Big B (sd k j) j) {m : ℝ} {h : ℝ → ℝ}
    (e : ∀ y, 0 < y → h y / y = 1 / (y + m ^ 2)) : R16.Y16A.Unif.Ebox B k m j = cs k * S B k j h := by
  rw [R16.Y16A.Unif.Ebox_eq k0 j0 hB]
  unfold cs S
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases c : qz k j a = qz k j b
  · by_cases z : (qz k j a).2 = 0
    · have : J k (qz k j a) = 0 := by unfold J; rw [z, div_zero]
      rw [this]; ring
    · rw [← c, div_self z]; ring
  · have : w h (qz k j a) (qz k j b) = vv m (qz k j a) (qz k j b) :=
      (ite_eq_right c).trans (e _ (R16.Y16A.Unif.dist2_pos c))
    rw [this]
lemma FS_S (k0 : 0 < k) (j0 : 0 < j) (B : Finset Z) {v : Z → ℝ} {h : ℝ → ℝ}
    (e : ∀ a : Z, a ≠ 0 → v a = 4 * π * h (R11.E11.Final.nsq (pt (sd k j) a)) / R11.E11.Final.nsq (pt (sd k j) a)) :
    R17.Z17A.Lat.FS B (sd k j) v j = cs k * S B k j h := by
  have p := pi_pos
  have fe : ∀ a, fz (sd k j) j a = fk k (qz k j a) ∧ dz (sd k j) j a = -(k * (qz k j a).2) := fun a => by
    unfold fz dz oz ez
    rw [← R12.E12C.Box.pt_up, (sd_dl k0 j0).2.1, pt_qz k0 j0]
    constructor
    · unfold fk occ R11.E11.Final.n R11.E11.Final.nsq R11.E11.Final.up
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
      rw [show (qz k j a).2 + -(k / 2) + k = (qz k j a).2 + k / 2 by ring, ← sub_eq_add_neg]
    · simp only [R11.E11.Final.en, R11.E11.Final.nsq, R11.E11.Final.up, Prod.fst_add, Prod.snd_add]; ring
  unfold R17.Z17A.Lat.FS S cs
  rw [(sd_dl k0 j0).2.2]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [(fe a).1, (fe a).2, (fe b).1, (fe b).2]
  by_cases ab : a = b
  · subst ab
    have : w h (qz k j a) (qz k j a) = 0 := ite_eq_left rfl
    rw [this]; ring
  have d0 := dl_pos k0 j0
  have c : qz k j a ≠ qz k j b := fun c => ab (by
    have x1 := congrArg (fun q : P => q.1.1) c
    have x2 := congrArg (fun q : P => q.1.2) c
    have x3 := congrArg (fun q : P => q.2) c
    simp only [qz, add_left_inj, mul_eq_mul_left_iff, Int.cast_inj, d0.ne', or_false] at x1 x2 x3
    exact Prod.ext x1 (Prod.ext x2 x3))
  have D : R11.E11.Final.nsq (pt (sd k j) (a - b)) = dist2 (qz k j b) (qz k j a) := by
    rw [← R12.E12C.Box.pt_sub, pt_qz k0 j0, pt_qz k0 j0]
    unfold R11.E11.Final.nsq dist2
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  have wv : w h (qz k j a) (qz k j b) = h (dist2 (qz k j b) (qz k j a)) / dist2 (qz k j b) (qz k j a) := ite_eq_right c
  rw [e _ (sub_ne_zero.2 ab), D, wv, R11.E11.Final.fJ (qz k j a), R11.E11.Final.fJ (qz k j b)]
  have z0 : ∀ q : P, q.2 = 0 → J k q = 0 := fun q z => by unfold J; rw [z, div_zero]
  by_cases za : (qz k j a).2 = 0
  · rw [z0 _ za]; ring
  by_cases zb : (qz k j b).2 = 0
  · rw [z0 _ zb]; ring
  have dp := R16.Y16A.Unif.dist2_pos c
  field_simp
  ring

def La (k : ℝ) (h : ℝ → ℝ) : ℝ := ∫ y in (0:ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y / y * h y
lemma S_lin (B : Finset Z) (f g : ℝ → ℝ) (a b : ℝ) :
    S B k j (fun y => a * f y + b * g y) = a * S B k j f + b * S B k j g := by
  unfold S
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold w; split_ifs <;> ring
lemma T_int (k0 : 0 < k) (k1 : k ≤ 1/2) : IntervalIntegrable (fun y => R5.E5L.Sum.T k y / y) volume 0 ((2 + k) ^ 2) := by
  by_contra h
  have a := intervalIntegral.integral_undef h
  have b : (∫ y in (0:ℝ)..(2 + k) ^ 2, R5.E5L.Sum.T k y / y) = R3.E3L.SmallK.I k := R6.E6LA.Third.first k0 k1
  rw [a] at b
  have c := R4.E4L.Final.eq3_rate k0 k1
  rw [← b] at c
  have k2 : k ^ 2 ≤ 1/4 := by nlinarith
  have := abs_le.1 c
  nlinarith [this.1, this.2]
lemma La_int (k0 : 0 < k) (k1 : k ≤ 1/2) {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 100)) :
    IntervalIntegrable (fun y => R5.E5L.Sum.T k y / y * h y) volume 0 ((2 + k) ^ 2) :=
  (T_int k0 k1).mul_continuousOn (hc.mono (by
    rw [uIcc_of_le (sq_nonneg _)]; exact Icc_subset_Icc le_rfl (by nlinarith)))
/-- **Infinite volume for a continuous kernel.** -/
theorem limit (k0 : 0 < k) (k1 : k ≤ 1/2) {B : ℕ → Finset Z} (hB : ∀ j, 0 < j → Big (B j) (sd k j) j) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc 0 100)) :
    Tendsto (fun j => cs k * S (B j) k j h) atTop (𝓝 (La k h / π ^ 3)) := by
  have p := pi_pos
  have Y0 : (0:ℝ) ≤ (2 + k) ^ 2 := sq_nonneg _
  have Y1 : (2 + k) ^ 2 ≤ 100 := by nlinarith
  have csp : 0 ≤ cs k := by unfold cs; positivity
  have key : ContinuousOn h (Icc 0 100) ∧ Tendsto (fun j => cs k * S (B j) k j h) atTop (𝓝 (La k h / π ^ 3)) := by
    refine dense (R := 100) (by norm_num) (V := fun h => ContinuousOn h (Icc 0 100) ∧
      Tendsto (fun j => cs k * S (B j) k j h) atTop (𝓝 (La k h / π ^ 3))) ⟨continuousOn_const, ?_⟩ ?_ ?_ ?_ hc
    · have t := R16.Y16A.Unif.bare_energy_limit k0 k1 hB
      have e : La k (fun _ => 1) = R14.E14D.Bare.I k := by
        unfold La; simp_rw [mul_one]; exact R6.E6LA.Third.first k0 k1
      rw [e]
      refine t.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with j j0
      exact Ebox_S k0 j0 (hB j j0) fun y y0 => by norm_num
    · intro t t0
      have m0 : 0 < √t := sqrt_pos.2 t0
      refine ⟨continuousOn_id.div (continuousOn_id.add continuousOn_const) fun y hy => (show y + t ≠ 0 by have := hy.1; positivity), ?_⟩
      have l := energy_limit k0 k1 m0 hB
      have e : La k (fun y => y / (y + t)) = R11.E11.Final.resp k (√t) := by
        rw [R11.E11.Final.response_eq k0 k1 m0]
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
        rw [uIoc_of_le Y0] at hy
        have y0 := hy.1
        rw [sq_sqrt t0.le]
        show R5.E5L.Sum.T k y / y * (y / (y + t)) = R5.E5L.Sum.T k y / (y + t)
        field_simp
      rw [e]
      refine l.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with j j0
      exact Ebox_S k0 j0 (hB j j0) fun y y0 => by rw [sq_sqrt t0.le]; field_simp
    · rintro f g a b ⟨fc, ft⟩ ⟨gc, gt⟩
      refine ⟨(continuousOn_const.mul fc).add (continuousOn_const.mul gc), ?_⟩
      have e : La k (fun y => a * f y + b * g y) = a * La k f + b * La k g := by
        unfold La
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((La_int k0 k1 fc).const_mul a) ((La_int k0 k1 gc).const_mul b)]
        exact intervalIntegral.integral_congr fun y _ => by ring
      rw [e]
      have := (ft.const_mul a).add (gt.const_mul b)
      rw [show a * (La k f / π ^ 3) + b * (La k g / π ^ 3) = (a * La k f + b * La k g) / π ^ 3 by ring] at this
      exact this.congr fun j => by rw [S_lin]; ring
    · intro h H
      have hc : ContinuousOn h (Icc 0 100) := by
        refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
        obtain ⟨ε, ε0, he⟩ := Metric.mem_uniformity_dist.1 hu
        obtain ⟨f, ⟨fc, -⟩, hf⟩ := H (ε / 2) (by positivity)
        refine ⟨f, fc, fun y hy => he ?_⟩
        rw [Real.dist_eq]; linarith [hf y hy.1 hy.2]
      refine ⟨hc, Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
      set A := ∫ y in (0:ℝ)..(2 + k) ^ 2, |R5.E5L.Sum.T k y / y| with hA
      have A0 : 0 ≤ A := intervalIntegral.integral_nonneg Y0 fun _ _ => abs_nonneg _
      have Cp : 0 ≤ |cs k * Cb k| := abs_nonneg _
      set Q := 3 * (|cs k * Cb k| + A / π ^ 3 + 1) with hQ
      have Q0 : 0 < Q := by positivity
      obtain ⟨f, ⟨fc, ft⟩, hf⟩ := H (ε / Q) (by positivity)
      have δ0 : 0 < ε / Q := by positivity
      have dl : |La k h - La k f| ≤ ε / Q * A := by
        unfold La
        rw [← intervalIntegral.integral_sub (La_int k0 k1 hc) (La_int k0 k1 fc), ← Real.norm_eq_abs, hA,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.norm_integral_le_of_norm_le Y0 (ae_of_all _ fun y hy => ?_) ((T_int k0 k1).abs.const_mul _)
        rw [← mul_sub, norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hf y hy.1.le (hy.2.trans Y1)) (abs_nonneg _)
      filter_upwards [Metric.tendsto_nhds.1 ft (ε / 3) (by positivity), eventually_gt_atTop 0] with j h1 j0
      have b := bound k0 k1 j0 (hB j j0) (h := fun y => 1 * h y + -1 * f y) δ0.le fun y y0 y1 => by
        rw [one_mul, neg_one_mul, ← sub_eq_add_neg]; exact hf y y0.le y1
      rw [S_lin] at b
      rw [Real.dist_eq] at h1 ⊢
      have b' : |cs k * S (B j) k j h - cs k * S (B j) k j f| ≤ |cs k * Cb k| * (ε / Q) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg csp]
        calc _ ≤ cs k * (Cb k * (ε / Q)) := mul_le_mul_of_nonneg_left (by
              convert b using 2; ring) csp
          _ = cs k * Cb k * (ε / Q) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) δ0.le
      have dl' : |La k h / π ^ 3 - La k f / π ^ 3| ≤ A / π ^ 3 * (ε / Q) := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < π ^ 3), div_le_iff₀ (by positivity)]
        refine dl.trans_eq ?_
        field_simp
      have s : |cs k * Cb k| * (ε / Q) + A / π ^ 3 * (ε / Q) ≤ ε / 3 := by
        have : (|cs k * Cb k| + A / π ^ 3 + 1) * (ε / Q) = ε / 3 := by rw [hQ]; field_simp
        nlinarith
      have x := abs_lt.1 h1
      have y := abs_le.1 b'
      have z := abs_le.1 dl'
      rw [abs_lt]; constructor <;> linarith [x.1, x.2, y.1, y.2, z.1, z.2]
  exact key.2

variable {g : ℝ → ℝ} {L : ℝ}
def wg (g : ℝ → ℝ) (m c : ℝ) (p : P) : ℝ := if p = 0 then c else 4 * π * g (R11.E11.Final.nsq p / m ^ 2) / R11.E11.Final.nsq p
lemma wg_bd (L0 : 0 < L) (gB : ∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) (m c : ℝ) : ∃ V, ∀ a, |wg g m c (pt L a)| ≤ V := by
  obtain ⟨B, hB⟩ := gB
  have p := pi_pos
  have B0 := (abs_nonneg _).trans (hB 0 le_rfl)
  refine ⟨|c| + B * (4 * π / (2 * π / L) ^ 2), fun a => ?_⟩
  have n0 : 0 ≤ R11.E11.Final.nsq (pt L a) := by unfold R11.E11.Final.nsq; positivity
  have e := R16.Y16A.Box.vz_bd0 L0 a
  have v : R12.E12C.Box.vz L 0 a = 4 * π / R11.E11.Final.nsq (pt L a) := by
    unfold R12.E12C.Box.vz R11.E11.Final.v; rw [zero_pow two_ne_zero, add_zero]
  rw [v] at e
  unfold wg
  split_ifs
  · have : 0 ≤ B * (4 * π / (2 * π / L) ^ 2) := by positivity
    linarith
  · have h : 4 * π * g (R11.E11.Final.nsq (pt L a) / m ^ 2) / R11.E11.Final.nsq (pt L a) = g (R11.E11.Final.nsq (pt L a) / m ^ 2) * (4 * π / R11.E11.Final.nsq (pt L a)) := by ring
    rw [h, abs_mul]
    have := mul_le_mul (hB _ (div_nonneg n0 (sq_nonneg m))) e (abs_nonneg _) B0
    linarith [abs_nonneg c]
lemma loc_lim (hg : R14.E14C.Reg.Regulator g) : Tendsto (R14.E14C.Reg.loc g) (𝓝[>] 0) (𝓝 (-1)) := by
  have ds := R14.E14C.Reg.defect_small (g := g) hg
  obtain ⟨mg, ⟨B, hB⟩, -⟩ := hg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by simpa using ds.const_mul (1 / 4))
  have i : IntervalIntegrable (fun y => g (y / m ^ 2)) volume 0 4 := by
    refine (intervalIntegrable_const (c := B)).mono_fun' (mg.comp (measurable_id.div_const _)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun y hy => ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hy
    exact hB _ (div_nonneg hy.1.le (sq_nonneg _))
  have e : R14.E14C.Reg.loc g m - -1 = 1 / 4 * ∫ y in (0:ℝ)..4, (1 - g (y / m ^ 2)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const i, intervalIntegral.integral_const]
    unfold R14.E14C.Reg.loc; norm_num; ring
  rw [e, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4)]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (by norm_num)) (by norm_num)
open R12.E12C.Grad (O O_fst O_snd O_prod fL f_one f_tend)
/-- `81 ν = 12 - 72 K_g + o(1)` at the origin. -/
lemma asym (hg : R14.E14C.Reg.Regulator g) : Tendsto (fun p : ℝ × ℝ => 81 * (-(8 / 9) * ((R14.E14C.Reg.resp g p.1 p.2 / fL p.1 ^ 2 - R14.E14C.Reg.loc g p.2) / p.1 ^ 2))
    - (12 - 72 * R14.E14C.Reg.K g p.1 p.2)) O (𝓝 0) := by
  have f1 := f_one.comp O_fst
  have f2 := f_tend.comp O_fst
  have i := (loc_lim hg).comp O_snd
  have G : Tendsto (fun p : ℝ × ℝ => (1 / fL p.1 ^ 2 - 1) / p.1 ^ 2) O (𝓝 (1 / 6)) := by
    have := ((f2.mul (f1.add_const 1)).neg).div (f1.pow 2) (by norm_num)
    norm_num at this
    refine this.congr' ?_
    filter_upwards [f1.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num), O_fst self_mem_nhdsWithin] with p hp (k0 : 0 < p.1)
    have hp : 1 / 2 < fL p.1 := hp
    have : fL p.1 ≠ 0 := by linarith
    simp only [Pi.div_apply]
    field_simp; ring
  have z : Tendsto (fun p : ℝ × ℝ => R14.E14C.Reg.K g p.1 p.2 * (1 / fL p.1 ^ 2 - 1)) O (𝓝 0) := by
    have a : Tendsto (fun p : ℝ × ℝ => 1 / fL p.1 ^ 2 - 1) O (𝓝 0) := by
      have := ((tendsto_const_nhds (x := (1:ℝ))).div (f1.pow 2) (by norm_num)).sub_const 1
      norm_num at this
      simpa using this
    obtain ⟨B, hB⟩ := hg.2.1
    obtain ⟨δ, δ0, u⟩ := R14.E14C.Reg.uniform (g := g) hg 1 one_pos
    have b : ∀ᶠ p : ℝ × ℝ in O, ‖R14.E14C.Reg.K g p.1 p.2‖ ≤ 2 + B := by
      filter_upwards [O_fst (Ioo_mem_nhdsGT δ0), O_snd (Ioo_mem_nhdsGT δ0)] with p h1 h2
      have B0 := (abs_nonneg _).trans (hB 0 le_rfl)
      have c := R14.E14C.Ends.Phi_mem (a := -B) (b := B) hg.1 (fun s hs => abs_le.1 (hB s hs.le)) (div_pos h1.1 h2.1)
      have d := abs_lt.1 (u p.1 p.2 h1.1 h1.2 h2.1 h2.2)
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [c.1, c.2, d.1, d.2]
    exact Filter.Tendsto.zero_mul_isBoundedUnder_le a (isBoundedUnder_of_eventually_le b) |>.congr fun p => mul_comm _ _
  have all := ((z.add (i.mul G)).const_mul (-72)).sub_const 12
  norm_num at all
  refine all.congr' ?_
  filter_upwards [O_fst self_mem_nhdsWithin] with p (k0 : 0 < p.1)
  have r : R14.E14C.Reg.resp g p.1 p.2 = R14.E14C.Reg.loc g p.2 + R14.E14C.Reg.K g p.1 p.2 * p.1 ^ 2 := by
    have : R14.E14C.Reg.K g p.1 p.2 = (R14.E14C.Reg.resp g p.1 p.2 - R14.E14C.Reg.loc g p.2) / p.1 ^ 2 := rfl
    rw [this]; field_simp; ring
  rw [r]
  simp only [div_eq_mul_inv]
  have k2 : p.1 ^ 2 * (p.1 ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination (72 * R14.E14C.Reg.K g p.1 p.2 * (fL p.1 ^ 2)⁻¹) * k2

def LimitPoint (ν : ℝ → ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k m : ℝ, 0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧ |ν k m - x| < ε
/-- The limits of `ν k m = -(8/9)(resp/f² - loc)/k²`, `f` Lindhard's function: along `k = r m`, and its limit points. -/
theorem nu (gc : ContinuousOn g (Ici 0)) (hg : R14.E14C.Reg.Regulator g) {ν : ℝ → ℝ → ℝ}
    (hν : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → R14.E14C.Reg.resp g k m / fL k ^ 2 - R14.E14C.Reg.loc g m = -(9 / 8) * ν k m * k ^ 2) :
    (∀ r, 0 < r → Tendsto (fun m => ν (r * m) m) (𝓝[>] 0) (𝓝 ((12 - 72 * R14.E14C.Reg.Phi g r) / 81))) ∧
    (∀ x, LimitPoint ν x ↔ x ∈ (fun y => (12 - 72 * y) / 81) '' closure (R14.E14C.Reg.Phi g '' Ioi 0)) ∧
    ((∀ s, 0 < s → g 0 ≤ g s ∧ g s ≤ 1) → ∀ x, LimitPoint ν x ↔ (7 + 3 * g 0) / 81 ≤ x ∧ x ≤ 10 / 81) := by
  have sm : ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k ∧ k < 1 / 2 := Ioo_mem_nhdsGT (by norm_num)
  have H : Tendsto (fun q : ℝ × ℝ => 81 * ν q.1 q.2 - (12 - 72 * R14.E14C.Reg.K g q.1 q.2)) O (𝓝 0) := by
    refine (asym hg).congr' ?_
    filter_upwards [O_fst sm, O_snd self_mem_nhdsWithin] with q h1 (m0 : 0 < q.2)
    have h' := hν q.1 q.2 h1.1 h1.2.le m0
    have k0 := h1.1
    rw [h']; field_simp
  have near : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ k m : ℝ, 0 < k → k < δ → 0 < m → m < δ →
      |81 * ν k m - (12 - 72 * R14.E14C.Reg.K g k m)| < ε := by
    intro ε ε0
    have h := H.eventually (Metric.ball_mem_nhds (0:ℝ) ε0)
    rw [O_prod] at h
    obtain ⟨A, hA, B, hB, hh⟩ := Filter.eventually_prod_iff.1 h
    obtain ⟨a, a0, ha⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hA
    obtain ⟨b, b0, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hB
    refine ⟨min a b, lt_min a0 b0, fun k m k0 kd m0 md => ?_⟩
    simpa [Real.dist_eq] using hh (ha ⟨k0, kd.trans_le (min_le_left _ _)⟩) (hb ⟨m0, md.trans_le (min_le_right _ _)⟩)
  have lp : ∀ x, LimitPoint ν x ↔ R14.E14C.Reg.LimitPoint g ((12 - 81 * x) / 72) := fun x => by
    constructor <;> intro h ε ε0 δ δ0 <;> obtain ⟨d, d0, hd⟩ := near (36 * ε) (by linarith) <;>
      obtain ⟨k, m, k0, kd, m0, md, hx⟩ := h (ε / 4) (by linarith) (min δ d) (lt_min δ0 d0) <;>
      refine ⟨k, m, k0, kd.trans_le (min_le_left _ _), m0, md.trans_le (min_le_left _ _), ?_⟩ <;>
      have a := abs_lt.1 (hd k m k0 (kd.trans_le (min_le_right _ _)) m0 (md.trans_le (min_le_right _ _))) <;>
      have b := abs_lt.1 hx <;> rw [abs_lt] <;> constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine ⟨fun r r0 => ?_, fun x => ?_, fun h x => ?_⟩
  · have t : Tendsto (fun m : ℝ => (r * m, m)) (𝓝[>] 0) O := by
      rw [O_prod]
      refine Tendsto.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) tendsto_id
      · have : Tendsto (fun m : ℝ => r * m) (𝓝 0) (𝓝 (r * 0)) := Continuous.tendsto (by fun_prop) 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with m hm using mul_pos r0 hm
    have a := H.comp t
    have b := R14.E14C.Reg.ray_limit (g := g) hg r0
    have s := (a.add ((b.const_mul 72).const_sub 12)).div_const 81
    rw [zero_add] at s
    refine s.congr fun m => ?_
    simp only [Function.comp]; ring
  · rw [lp, R14.E14C.Reg.limit_points (g := g) hg]
    constructor
    · intro hx; exact ⟨_, hx, by ring⟩
    · rintro ⟨y, hy, rfl⟩
      convert hy using 1
      ring
  · have h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      ((gc 0 (Set.mem_Ici.2 le_rfl)).tendsto).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    rw [lp, R14.E14C.Ends.limit_points_between (g := g) hg h0 h]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
end R17.Z17A.Lim
end
#print axioms R17.Z17A.Lim.dense
#print axioms R17.Z17A.Lim.limit
#print axioms R17.Z17A.Lim.nu