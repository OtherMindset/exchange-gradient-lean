import LongTable.P_mybif6x8_c45b92
import LongTable.P_mybompg9_7zssf1

/-!
Exchange gradient, Z17A file 1 of 4 (supporting). `complete`: with all plane waves, for every bounded even
interaction `v` on the momentum lattice of the box, the `ε²` coefficient of the exchange energy per volume of
lowest determinants exists and is a finite sum over any big set `B` of plane waves; the value `v 0` does not
occur in it, since its factor is `0`. Follows myb5ouut-63rmcb and mybif6x8-c45b92, where `v` is Yukawa.
The second part has lattice estimates for file 2: `sum_J4`, `sum_N3` (two sums bounded independently of the box) and
`column` (a shift by `s` sites changes the occupation of at most `2|s|` sites of a column).
-/
open Filter Topology Real
noncomputable section
set_option maxHeartbeats 800000
namespace R17.Z17A.Lat
open scoped ComplexConjugate
open R12.E12C.Box (Z pt sh ez oz fz dz ph Big Sc Vc g1 g2 oc oc_oz pair g1_conj g1_symm g1_val shift sh_ne2 oz_vals)
section
open Finset
variable {B : Finset Z} {L : ℝ} {M : ℤ}
local notation "𝔤" => g1 (fun a : B => ez L a) (Vc B M) (Sc B L)
local notation "𝔥" => g2 (fun a : B => ez L a) (Vc B M) (Sc B L)
def wv (v : Z → ℝ) (a b c d : B) : ℝ:=if (a : Z) - c = b - d then v (a - c) else 0
lemma term2 (v : Z → ℝ) (M0 : 0<M) (hB : Big B L M) : ∑ a : B,∑ b : B,∑ c : B,∑ d : B,(wv v a b c d : ℂ)*(𝔤 a b*conj (𝔤 c d)) = ((2*∑ x ∈ B,∑ y ∈ B,v (x - y)*(ph L M x*ph L M y) : ℝ) : ℂ):=by
 let w : Z → Z → Z → Z → ℂ:=fun a b c d=>if a - c = b - d then (v (a - c) : ℂ) else 0
 have hw : ∀ a b c d : B,(wv v a b c d : ℂ) = w a b c d:=by
  intro a b c d; unfold wv; simp only [w]; split <;> simp
 have s1 : ∀ a b : B,∑ c : B,∑ d : B,(wv v a b c d : ℂ)*(𝔤 a b*conj (𝔤 c d)) = 𝔤 a b*∑ y ∈ B,(ph L M y : ℂ)*(w a b y (y+sh M)+w a b (y+sh M) y):=by
  intro a b
  rw [←pair M0 hB (fun c d=>w a b c d),mul_sum]
  refine sum_congr rfl fun c _=>?_
  rw [mul_sum]
  refine sum_congr rfl fun d _=>?_
  rw [g1_conj M0,hw]; ring
 simp_rw [s1]
 rw [pair M0 hB fun a b=>∑ y ∈ B,(ph L M y : ℂ)*(w a b y (y+sh M)+w a b (y+sh M) y)]
 push_cast
 rw [mul_sum]
 refine sum_congr rfl fun x _=>?_
 rw [←sum_add_distrib,mul_sum,mul_sum]
 refine sum_congr rfl fun y _=>?_
 have m2 : ∀ {p q : Z},p.2.2 ≠ q.2.2 → p ≠ q:=fun h e=>h (by rw [e])
 have w1 : w x (x+sh M) y (y+sh M) = v (x - y):=by
  simp only [w]; rw [ite_eq_left (by abel)]
 have w2 : w x (x+sh M) (y+sh M) y = 0:=by
  simp only [w]; rw [ite_eq_right (m2 (by simp [sh]; omega))]
 have w3 : w (x+sh M) x y (y+sh M) = 0:=by
  simp only [w]; rw [ite_eq_right (m2 (by simp [sh]; omega))]
 have w4 : w (x+sh M) x (y+sh M) y = v (x - y):=by
  simp only [w]; rw [ite_eq_left (by abel)]; congr 2; abel
 rw [w1,w2,w3,w4]; ring
lemma term1 {v : Z → ℝ} (ev : ∀ a,v (-a) = v a) (M0 : 0<M) (hB : Big B L M) : ∑ a : B,∑ c : B,((wv v a a c c*oc (Sc B L) a : ℝ) : ℂ)*(𝔥 c+conj (𝔥 c)) = ((-(2*∑ x ∈ B,∑ y ∈ B,v (x - y)*(ph L M x^2*(fz L M x*fz L M y))) : ℝ) : ℂ):=by
 set Φ : Z → ℝ:=fun c=>∑ y ∈ B,v (y - c)*oz L y with hΦ
 have gc : ∀ c : B,conj (𝔥 c) = 𝔥 c:=by
  intro c; unfold g2
  rw [map_mul,map_sum,Complex.conj_ofReal]
  congr 1
  exact sum_congr rfl fun d _=>by rw [map_mul,g1_conj M0,g1_conj M0]
 have s1 : ∀ c : B,∑ a : B,((wv v a a c c*oc (Sc B L) a : ℝ) : ℂ) = (Φ c : ℂ):=by
  intro c
  rw [←Complex.ofReal_sum,hΦ]
  congr 1
  simp only [wv,ite_true]
  exact sum_coe_sort B fun y=>v (y - c)*oz L y
 rw [sum_comm]
 simp_rw [←sum_mul,s1,gc]
 have s2 : ∀ c : B,(Φ c : ℂ)*(𝔥 c+𝔥 c) = ∑ d : B,𝔤 c d*(((if (d : Z) = c+sh M then (ph L M c : ℂ) else 0)+if (c : Z) = d+sh M then (ph L M d : ℂ) else 0)*((2*Φ c*(1 - 2*oz L c) : ℝ) : ℂ)):=by
  intro c; unfold g2
  rw [oc_oz,←two_mul,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun d _=>?_
  rw [g1_symm M0 d c,←g1_val M0]; push_cast; ring
 simp_rw [s2]
 rw [pair M0 hB fun c d=>((if d = c+sh M then (ph L M c : ℂ) else 0)+if c = d+sh M then (ph L M d : ℂ) else 0)*((2*Φ c*(1 - 2*oz L c) : ℝ) : ℂ),mul_sum,←sum_neg_distrib,Complex.ofReal_sum]
 refine sum_congr rfl fun x _=>?_
 rw [ite_eq_left rfl,ite_eq_right (sh_ne2 M0 rfl),←Complex.ofReal_zero,←Complex.ofReal_add,←Complex.ofReal_add,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_mul]
 congr 1
 have d : Φ x - Φ (x+sh M) = ∑ y ∈ B,v (x - y)*fz L M y:=by
  have e : Φ (x+sh M) = ∑ y ∈ B,v (y - x)*oz L (y+sh M):=by
   rw [←shift hB fun y=>v (y - x)]
   exact sum_congr rfl fun y _=>by congr 2; abel
  rw [e,hΦ,←sum_sub_distrib]
  refine sum_congr rfl fun y _=>?_
  rw [←ev (x - y),neg_sub]; unfold fz; ring
 have s3 : ∑ y ∈ B,v (x - y)*(ph L M x^2*(fz L M x*fz L M y)) = ph L M x^2*fz L M x*(Φ x - Φ (x+sh M)):=by
  rw [d,mul_sum]; exact sum_congr rfl fun y _=>by ring
 rw [s3]
 have k : ph L M x^2*((1 - 2*oz L x)*Φ x+(1 - 2*oz L (x+sh M))*Φ (x+sh M)) = -(ph L M x^2*fz L M x*(Φ x - Φ (x+sh M))):=by
  unfold ph fz
  rcases oz_vals (L:=L) x with h | h <;> rcases oz_vals (L:=L) (x+sh M) with h' | h' <;> rw [h,h'] <;> ring
 linear_combination 2*k
end
open R13.E13B
open R13.E13B.Orb hiding g1 g2 oc
open R13.E13B.Lat hiding RB ql_sum complete
open R11.E11.Final (nsq n en up)
variable {L : ℝ} {M : ℕ} {B : Finset Z}
/-- The value of the second-order form in a finite set of plane waves. -/
def RB (B : Finset Z) (L : ℝ) (v : Z → ℝ) (M : ℕ) : ℂ :=
  (∑ a : B, ∑ c : B, ((wv v a a c c * R12.E12C.Box.oc (Sc B L) a : ℝ) : ℂ) *
      (R12.E12C.Box.g2 (fun a : B => ez L a) (Vc B M) (Sc B L) c + conj (R12.E12C.Box.g2 (fun a : B => ez L a) (Vc B M) (Sc B L) c)))
    + ∑ a : B, ∑ b : B, ∑ c : B, ∑ d : B, (wv v a b c d : ℂ) *
      (R12.E12C.Box.g1 (fun a : B => ez L a) (Vc B M) (Sc B L) a b * conj (R12.E12C.Box.g1 (fun a : B => ez L a) (Vc B M) (Sc B L) c d))
lemma ql_sum {v : Z → ℝ} (ev : ∀ a, v (-a) = v a) (L0 : 0 < L) (hB : Big B L M) : ∑' p, ql (ez L) (sh (M:ℤ)) (Sf L0) (v) p = RB B L v M := by
  classical
  rw [tsum_eq_sum (s := B ×ˢ (B ×ˢ B)) fun p hp => by
    by_contra k
    apply hp
    unfold ql at k
    have k := right_ne_zero_of_mul k
    by_cases x : Orb.g1 (ez L) (sh (M:ℤ)) (Sf L0) p.1 p.2.1 * conj (Orb.g1 (ez L) (sh (M:ℤ)) (Sf L0) p.2.2 (p.2.1 - p.1 + p.2.2)) = 0
    · rw [x, add_zero] at k
      by_cases y : p.1 = p.2.1
      · rw [ite_eq_left y] at k
        have : p.1 ∈ B ∧ p.2.2 ∈ B := by
          by_cases z : (Orb.oc (Sf L0) p.1 : ℂ) * conj (Orb.g2 (ez L) (sh (M:ℤ)) (Sf L0) p.2.2) = 0
          · rw [z, zero_add] at k
            exact ⟨g2_supp L0 hB (left_ne_zero_of_mul k), oc_supp L0 hB (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul k))⟩
          · exact ⟨oc_supp L0 hB (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul z)),
              g2_supp L0 hB fun q => right_ne_zero_of_mul z (by rw [q, map_zero])⟩
        exact Finset.mem_product.2 ⟨this.1, Finset.mem_product.2 ⟨y ▸ this.1, this.2⟩⟩
      · rw [ite_eq_right y] at k; exact absurd rfl k
    · have a := g1_supp L0 hB (left_ne_zero_of_mul x)
      have b := g1_supp L0 hB (a := p.2.2) fun q => right_ne_zero_of_mul x (by rw [q, map_zero])
      exact Finset.mem_product.2 ⟨a.1, Finset.mem_product.2 ⟨a.2, b.1⟩⟩]
  rw [Finset.sum_product, ← Finset.sum_coe_sort B]
  simp_rw [Finset.sum_product, ← Finset.sum_coe_sort B]
  unfold ql RB
  simp only [mul_add, Finset.sum_add_distrib]
  have dg : ∀ a c : B, wv v a a c c = v ((a:Z) - c) := fun a c => by
    unfold wv; rw [ite_eq_left rfl]
  congr 1
  · have r : ∀ a : B, ∑ b : B, ∑ c : B, (v ((a:Z) - c) : ℂ) * (if (a:Z) = b then
        (Orb.oc (Sf L0) a : ℂ) * conj (Orb.g2 (ez L) (sh (M:ℤ)) (Sf L0) c) + Orb.g2 (ez L) (sh (M:ℤ)) (Sf L0) a * Orb.oc (Sf L0) c else 0)
        = ∑ c : B, (v ((a:Z) - c) : ℂ) * ((Orb.oc (Sf L0) a : ℂ) * conj (Orb.g2 (ez L) (sh (M:ℤ)) (Sf L0) c) + Orb.g2 (ez L) (sh (M:ℤ)) (Sf L0) a * Orb.oc (Sf L0) c) := fun a => by
      rw [Finset.sum_eq_single a (fun b _ hb => by
        have : (a:Z) ≠ b := fun h => hb (Subtype.ext h.symm)
        simp [this]) (fun h => absurd (Finset.mem_univ a) h)]
      simp
    simp only [r, mul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [dg, g2_box L0 hB, oc_eq, ← ev, neg_sub, R12.E12C.Box.oc_oz]; push_cast; ring
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [dg, g2_box L0 hB, oc_eq, R12.E12C.Box.oc_oz]; push_cast; ring
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    have iff : ∀ d : B, (a:Z) - c = b - d ↔ (d:Z) = b - a + c := fun d => by
      constructor <;> intro h
      · have : (d:Z) = b - ((b:Z) - d) := by abel
        rw [this, ← h]; abel
      · rw [h]; abel
    by_cases k : (b:Z) - a + c ∈ B
    · rw [Finset.sum_eq_single (⟨_, k⟩ : B) (fun d _ hd => by
        unfold wv
        rw [ite_eq_right fun h => hd (Subtype.ext ((iff d).1 h))]; simp) (fun h => absurd (Finset.mem_univ _) h)]
      unfold wv
      rw [ite_eq_left ((iff _).2 rfl), ← g1_box L0, ← g1_box L0]
    · have z : Orb.g1 (ez L) (sh (M:ℤ)) (Sf L0) c ((b:Z) - a + c) = 0 := by by_contra q; exact k (g1_supp L0 hB q).2
      rw [z, Finset.sum_eq_zero fun d _ => by
        unfold wv
        rw [ite_eq_right fun h => k ((iff d).1 h ▸ d.2)]; simp]
      simp
/-- The finite sum. -/
def FS (B : Finset Z) (L : ℝ) (v : Z → ℝ) (M : ℕ) : ℝ := 2 * ∑ x ∈ B, ∑ y ∈ B, (1 / L ^ 3) ^ 2 *
  (v (x - y) * (fz L M x * fz L M y) * (1 / dz L M x) * (1 / dz L M x - 1 / dz L M y))
lemma RB_val {v : Z → ℝ} (ev : ∀ a, v (-a) = v a) (M0 : 0 < M) (hB : Big B L M) :
    -(1 / L ^ 3) ^ 2 * (RB B L v M).re = FS B L v M := by
  have M1 : (0:ℤ) < M := Int.natCast_pos.2 M0
  unfold RB FS
  rw [term1 ev M1 hB, term2 v M1 hB, ← Complex.ofReal_add, Complex.ofReal_re]
  have al : ∀ c X Y : ℝ, -c * (-(2 * X) + 2 * Y) = 2 * (c * X - c * Y) := by intros; ring
  rw [al]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have c : fz L M x ^ 3 = fz L M x := by
    unfold fz
    rcases oz_vals (L := L) x with h | h <;> rcases oz_vals (L := L) (x + sh M) with h' | h' <;> rw [h, h'] <;> norm_num
  unfold ph
  simp only [div_eq_mul_inv, one_mul]
  linear_combination ((L ^ 3)⁻¹ ^ 2 * v (x - y) * (dz L M x)⁻¹ ^ 2 * fz L M y) * c
/-- **All plane waves, any bounded even interaction.** -/
theorem complete {v : Z → ℝ} (ev : ∀ a, v (-a) = v a) {V : ℝ} (hV : ∀ a, |v a| ≤ V) (L0 : 0 < L) (M0 : 0 < M)
    (hB : Big B L M) {N : ℕ} (hN : N = (Sf L0).card) {φ : ℝ → Fin N → Z → ℂ}
    (h : ∀ ε, Gr (ez L) (sh (M:ℤ)) ε (φ ε)) :
    Tendsto (fun ε => (-(1 / L ^ 3) ^ 2 * (∑' p, qt v (dm (φ ε)) p).re
        - -(1 / L ^ 3) ^ 2 * (∑' p, qt v (dm (φ 0)) p).re) / ε ^ 2) (𝓝[≠] 0) (𝓝 (FS B L v M)) := by
  subst hN
  obtain ⟨μ, g, c, W, K, H⟩ := hyp L0 M0
  have x := exch H (w_sum L0) h hV
  rw [ql_sum ev L0 hB] at x
  have r := ((Complex.continuous_re.tendsto _).comp x).const_mul (-(1 / L ^ 3) ^ 2)
  rw [RB_val ev M0 hB] at r
  refine r.congr fun ε => ?_
  simp only [Function.comp]
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.sub_re]; ring
end R17.Z17A.Lat
end

noncomputable section
open MeasureTheory Set Filter Topology Real
set_option maxHeartbeats 800000
namespace R17.Z17A.Bound
open R11.E11.Final (P fJ)
open R11.E11.Geo (J dist2 fk occ)
open R12.E12C.Box (Z Big)
open R12.E12C.Limit
open R16.Y16A.Unif (g g_nn pair_bd N N_nn C1 C1_nn C2 C2_nn sum_J sum_N dist2_norm dist2_pos supp_norm spacing haarP gd)
variable {k : ℝ} {j : ℕ}

/-! ### Powers below the second of the dominating function -/
lemma ps_int {p : ℝ} (p0 : 0 < p) (p2 : p < 2) (A : ℝ) : Integrable fun t => ps A t ^ p := by
  set φ : ℝ → ℝ := (Ioc 0 A).indicator fun t => t ^ (-(p / 2) : ℝ)
  have h : Integrable φ := (integrable_indicator_iff measurableSet_Ioc).2
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := A) (by linarith)).1)
  refine (h.add h.comp_neg).congr (ae_of_all _ fun t => ?_)
  have r : ps A t ^ p = if |t| ≤ A then |t| ^ (-(p / 2) : ℝ) else 0 := by
    unfold ps; split_ifs
    · rw [← rpow_mul (abs_nonneg t)]; congr 1; ring
    · rw [zero_rpow p0.ne']
  show φ t + φ (-t) = ps A t ^ p
  rw [r]
  simp only [φ, indicator, mem_Ioc]
  rcases lt_trichotomy t 0 with s | s | s
  · rw [abs_of_neg s, ite_eq_right (by intro h; linarith [h.1]), zero_add]
    simp only [neg_pos, s, true_and]
  · subst s
    have : (-(p / 2) : ℝ) ≠ 0 := by linarith
    simp [zero_rpow this]
  · rw [abs_of_pos s, ite_eq_right (c := 0 < -t ∧ _) (by intro h; linarith [h.1]), add_zero]
    simp only [s, true_and]
open R11.E11.Geo (Ps Ps_meas Ps_map) in
lemma DD_int {p : ℝ} (p0 : 0 < p) (p2 : p < 2) (k : ℝ) : Integrable fun x => DD k x ^ p := by
  have a : Integrable (fun w : ℝ × ℝ => ps 4 w.1 ^ p * ps 23 (w.2 - (1 - k^2/4)) ^ p)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ)))) :=
    (ps_int p0 p2 4).mul_prod (((ps_int p0 p2 23).comp_sub_right (1 - k^2/4)).restrict)
  have b : Integrable (fun w : ℝ × ℝ => ps 4 w.1 ^ p * ps 23 (w.2 - (1 - k^2/4)) ^ p) (Measure.map Ps volume) := by
    rw [Ps_map]; exact a.smul_measure ENNReal.ofReal_ne_top
  refine ((b.comp_measurable Ps_meas).const_mul (8 ^ p)).congr (ae_of_all _ fun x => ?_)
  have := ps_nonneg 4 (Ps x).1
  have := ps_nonneg 23 ((Ps x).2 - (1 - k^2/4))
  show 8 ^ p * (ps 4 (Ps x).1 ^ p * ps 23 ((Ps x).2 - (1 - k^2/4)) ^ p) = DD k x ^ p
  unfold DD
  rw [mul_rpow (by norm_num) (by positivity), mul_rpow (by positivity) (by positivity)]
def C4 (k : ℝ) : ℝ := ∫ x, DD k x ^ (59/32 : ℝ)
lemma sum_J4 (k0 : 0 < k) (k1 : k ≤ 1/2) (j0 : 0 < j) {B : Finset Z} (hB : Big B (sd k j) j) :
    dl k j ^ 3 * ∑ a ∈ B, |J k (qz k j a)| ^ (59/32 : ℝ) ≤ C4 k := by
  rw [← sum_int k0 j0 B (fun a => |J k (qz k j a)| ^ (59/32 : ℝ)) fun a h => mem_of_fk k0 j0 hB (J_ne fun z => h (by
    rw [z, abs_zero, zero_rpow (by norm_num)]))]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (DD_int (by norm_num) (by norm_num) k) ?_
  filter_upwards [J_dom k0 k1] with x hx
  exact rpow_le_rpow (abs_nonneg _) (hx j j0) (by norm_num)

/-! ### The inverse power around any lattice point -/
def W (x : P) : ℝ := 2 ^ (21/8 : ℝ) * if ‖x‖ < 11 then ‖x‖ ^ (-(21/8) : ℝ) else 0
lemma W_int : Integrable W := by
  have := haarP
  refine Integrable.const_mul ?_ _
  refine (integrable_fun_norm_addHaar (volume : Measure P)
    (f := fun t : ℝ => if t < 11 then t ^ (-(21/8) : ℝ) else 0)).2 ?_
  have d : Module.finrank ℝ P = 3 := by simp [P]
  rw [d]
  have i : IntegrableOn (fun t : ℝ => t ^ (-(5/8) : ℝ)) (Ioc 0 11) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 11) (by norm_num)).1
  have i := (integrable_indicator_iff measurableSet_Ioc).2 i
  refine (i.integrableOn (s := Ioi 0)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (Measure.ae_ne volume (11:ℝ))] with t (t0 : 0 < t) t6
  simp only [indicator, mem_Ioc, t0, true_and, smul_eq_mul]
  by_cases h : t < 11
  · rw [ite_eq_left h.le, ite_eq_left h, ← rpow_natCast, ← rpow_add t0]; norm_num
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (lt_of_le_of_ne h' t6)), mul_zero]
def C3 : ℝ := ∫ x, W x
lemma W_nn (x : P) : 0 ≤ W x := by unfold W; split_ifs <;> positivity
lemma C3_nn : 0 ≤ C3 := MeasureTheory.integral_nonneg W_nn
lemma sum_N3 (k0 : 0 < k) (j0 : 0 < j) (S : Finset Z) (a : Z) :
    dl k j ^ 3 * ∑ b ∈ S, (if ‖qz k j a - qz k j b‖ ≤ 5 then N (qz k j a) (qz k j b) else 0) ≤ C3 := by
  classical
  set G : Z → ℝ := fun b => if b ∈ S ∧ ‖qz k j a - qz k j b‖ ≤ 5 then N (qz k j a) (qz k j b) else 0 with hG
  have e0 : ∑ b ∈ S, (if ‖qz k j a - qz k j b‖ ≤ 5 then N (qz k j a) (qz k j b) else 0) = ∑ b ∈ S, G b :=
    Finset.sum_congr rfl fun b hb => by simp only [hG, hb, true_and]
  rw [e0, ← sum_int k0 j0 S G fun b h => by by_contra c; exact h (ite_eq_right fun x => c x.1)]
  have e : C3 = ∫ x, W (x - qz k j a) := (integral_sub_right_eq_self W _).symm
  rw [e]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (W_int.comp_sub_right _) ?_
  · show (0:ℝ) ≤ G (rr k j x)
    simp only [hG]; split_ifs
    · exact N_nn _ _
    · rfl
  have ne : ∀ᵐ x : P, x ≠ qz k j a := by
    have h : ∀ᵐ x : P, x.2 ≠ (qz k j a).2 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume _)
    exact h.mono fun x h e => h (by rw [e])
  filter_upwards [ne] with x hx
  show G (rr k j x) ≤ W (x - qz k j a)
  simp only [hG]
  split_ifs with z
  swap
  · exact W_nn _
  unfold N
  split_ifs with h
  · exact W_nn _
  have u := z.2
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
  have p : 0 < ‖x - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  unfold W
  rw [ite_eq_left (by linarith)]
  have r := rpow_le_rpow_of_nonpos (z := -(21/8)) (by positivity : 0 < ‖x - q‖ / 2) (by linarith : ‖x - q‖ / 2 ≤ ‖q - y‖) (by norm_num)
  refine r.trans_eq ?_
  rw [div_rpow p.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]

/-! ### Counting: the occupation and its vertical shift -/
/-- Occupied sites of a column. -/
def U (d α ρ : ℝ) (n : ℤ) : ℝ := if (d * n + α) ^ 2 < ρ then 1 else 0
lemma U_conv {d α ρ : ℝ} (d0 : 0 < d) {a b c : ℤ} (ab : a ≤ b) (bc : b ≤ c) (ha : (d * a + α) ^ 2 < ρ)
    (hc : (d * c + α) ^ 2 < ρ) : (d * b + α) ^ 2 < ρ := by
  have h1 : d * a + α ≤ d * b + α := by
    have : (a:ℝ) ≤ b := by exact_mod_cast ab
    nlinarith
  have h2 : d * b + α ≤ d * c + α := by
    have : (b:ℝ) ≤ c := by exact_mod_cast bc
    nlinarith
  rcases le_total 0 (d * b + α) with s | s <;> nlinarith
lemma card_diam {A : Finset ℤ} {s : ℤ} (s0 : s ≠ 0) (h : ∀ a ∈ A, ∀ b ∈ A, a < b → b - a < |s|) :
    (A.card : ℝ) ≤ |(s:ℝ)| := by
  rcases A.eq_empty_or_nonempty with e | ne
  · rw [e]; simp
  have sub : A ⊆ Finset.Ico (A.min' ne) (A.min' ne + |s|) := fun b hb => by
    have l := A.min'_le b hb
    refine Finset.mem_Ico.2 ⟨l, ?_⟩
    rcases l.eq_or_lt with e | l
    · have := abs_pos.2 s0; omega
    · have := h _ (A.min'_mem ne) b hb l; omega
  have c := Finset.card_le_card sub
  rw [Int.card_Ico, add_sub_cancel_left] at c
  have c' : (A.card : ℤ) ≤ |s| := by have := abs_nonneg s; omega
  rw [← Int.cast_abs]; exact_mod_cast c'
/-- A shift by `s` sites changes at most `2|s|` sites of a column. -/
lemma column {d : ℝ} (d0 : 0 < d) (α ρ : ℝ) (s : ℤ) (T : Finset ℤ) :
    ∑ n ∈ T, |U d α ρ n - U d α ρ (n - s)| ≤ 2 * |(s:ℝ)| := by
  classical
  by_cases s0 : s = 0
  · subst s0; simp
  set Q : ℤ → Prop := fun n => (d * n + α) ^ 2 < ρ with hQ
  have cv : ∀ a b c : ℤ, a ≤ b → b ≤ c → Q a → Q c → Q b := fun a b c x y => U_conv d0 x y
  have e : ∀ n, |U d α ρ n - U d α ρ (n - s)| = (if Q n ∧ ¬ Q (n - s) then 1 else 0) + if ¬ Q n ∧ Q (n - s) then 1 else 0 := fun n => by
    show |(if Q n then (1:ℝ) else 0) - (if Q (n - s) then 1 else 0)| = _
    by_cases x : Q n <;> by_cases y : Q (n - s) <;> simp [x, y]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have a1 := card_diam (A := T.filter fun n => Q n ∧ ¬ Q (n - s)) s0 fun a ha b hb ab => by
    have ha := (Finset.mem_filter.1 ha).2
    have hb := (Finset.mem_filter.1 hb).2
    by_contra n
    rcases lt_or_gt_of_ne s0 with l | l
    · rw [abs_of_neg l] at n
      exact ha.2 (cv a _ b (by omega) (by omega) ha.1 hb.1)
    · rw [abs_of_pos l] at n
      exact hb.2 (cv a _ b (by omega) (by omega) ha.1 hb.1)
  have a2 := card_diam (A := T.filter fun n => ¬ Q n ∧ Q (n - s)) s0 fun a ha b hb ab => by
    have ha := (Finset.mem_filter.1 ha).2
    have hb := (Finset.mem_filter.1 hb).2
    by_contra n
    rcases lt_or_gt_of_ne s0 with l | l
    · rw [abs_of_neg l] at n
      exact hb.1 (cv (a - s) _ (b - s) (by omega) (by omega) ha.2 hb.2)
    · rw [abs_of_pos l] at n
      exact ha.1 (cv (a - s) _ (b - s) (by omega) (by omega) ha.2 hb.2)
  linarith
lemma count {d : ℝ} (d0 : 0 < d) (d1 : d ≤ 1) (T : Finset ℤ) :
    d * ∑ n ∈ T, (if (d * (n:ℝ)) ^ 2 < 1 then (1:ℝ) else 0) ≤ 3 := by
  classical
  rw [Finset.sum_boole]
  have sub : (T.filter fun n : ℤ => (d * (n:ℝ)) ^ 2 < 1) ⊆ Finset.Icc (-⌊1 / d⌋) ⌊1 / d⌋ := fun n hn => by
    have h := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (Finset.mem_filter.1 hn).2)
    have x : (n:ℝ) ≤ 1 / d := by rw [le_div_iff₀ d0]; linarith
    have y : ((-n : ℤ):ℝ) ≤ 1 / d := by rw [le_div_iff₀ d0]; push_cast; linarith
    have := Int.le_floor.2 x
    have := Int.le_floor.2 y
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have c := Finset.card_le_card sub
  have f0 : 0 ≤ ⌊1 / d⌋ := Int.floor_nonneg.2 (by positivity)
  rw [Int.card_Icc] at c
  have c' : ((T.filter fun n : ℤ => (d * (n:ℝ)) ^ 2 < 1).card : ℤ) ≤ 2 * ⌊1 / d⌋ + 1 := by omega
  have c'' : ((T.filter fun n : ℤ => (d * (n:ℝ)) ^ 2 < 1).card : ℝ) ≤ 2 * (⌊1 / d⌋ : ℝ) + 1 := by exact_mod_cast c'
  have fl := Int.floor_le (1 / d)
  have : d * (1 / d) = 1 := by field_simp
  nlinarith
/-- Reflection of the lattice at the height of the site `a`. -/
def sg (a b : Z) : Z := (b.1, b.2.1, 2 * a.2.2 - b.2.2)
lemma sg_sg (a b : Z) : sg a (sg a b) = b := by unfold sg; ext <;> simp
lemma sg_qz (a b : Z) : qz k j (sg a b) = ((qz k j b).1, 2 * (qz k j a).2 - (qz k j b).2) := by
  unfold qz sg; ext <;> simp; ring
lemma occ_U (b : Z) (c : ℝ) (x : ℝ) (n : ℤ) (h : x ^ 2 = (dl k j * n + c) ^ 2) :
    occ ((qz k j b).1, x) = U (dl k j) c (1 - (dl k j * b.1) ^ 2 - (dl k j * b.2.1) ^ 2) n := by
  unfold occ U qz
  simp only
  congr 1
  rw [h]
  exact propext ⟨fun h => by linarith, fun h => by linarith⟩
end R17.Z17A.Bound
end

#print axioms R17.Z17A.Lat.complete
#print axioms R17.Z17A.Bound.sum_J4
#print axioms R17.Z17A.Bound.sum_N3
#print axioms R17.Z17A.Bound.column