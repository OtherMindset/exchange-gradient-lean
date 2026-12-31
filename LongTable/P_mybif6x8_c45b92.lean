import LongTable.P_mybib5n5_wj3216
import LongTable.P_myb5v7uu_m61s2n
/-!
Exchange gradient, E13B file 4 of 5 (supporting). The momentum lattice of a periodic box satisfies the hypotheses of
files 1 to 3 (`hyp`, `w_sum`); the limits found there are the sums over any finite set of plane waves that contains the
Fermi sphere and its translates by `± k` (`complete`). Finite sets: myb5v7uu-m61s2n. Reader's form: file 5.
-/
open Filter Topology Real
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
namespace R13.E13B.Lat
open R12.E12C.Box (Z pt sh ez oz vz fz dz ph Sc Vc Vc_herm Big dev)
open R11.E11.Final (nsq n en up)
open R13.E13B.Orb
variable {L m : ℝ} {M : ℕ}
/-! ### The lattice of the box satisfies the hypotheses -/
lemma ez_eq (L : ℝ) (a : Z) : ez L a = (2 * π / L) ^ 2 / 2 * ((a.1:ℝ) ^ 2 + (a.2.1:ℝ) ^ 2 + (a.2.2:ℝ) ^ 2) := by
  unfold ez en nsq pt; ring
lemma ez_nn (a : Z) : 0 ≤ ez L a := by rw [ez_eq]; positivity
lemma ez_fin (L0 : 0 < L) (R : ℝ) : {a : Z | ez L a ≤ R}.Finite := by
  have p := pi_pos
  set q := (2 * π / L) ^ 2 / 2 with hq
  have q0 : 0 < q := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (R / q)
  refine (Finset.finite_toSet (Finset.Icc (-(N:ℤ)) N ×ˢ (Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-(N:ℤ)) N))).subset ?_
  intro a (ha : ez L a ≤ R)
  rw [ez_eq, ← hq, mul_comm, ← le_div_iff₀ q0] at ha
  have b : ∀ t : ℤ, (t:ℝ) ^ 2 ≤ N → t ∈ Finset.Icc (-(N:ℤ)) N := fun t ht => by
    have ht : t ^ 2 ≤ (N:ℤ) := by exact_mod_cast ht
    exact Finset.mem_Icc.2 ⟨by nlinarith, by nlinarith⟩
  have x := sq_nonneg (a.1:ℝ)
  have y := sq_nonneg (a.2.1:ℝ)
  have z := sq_nonneg (a.2.2:ℝ)
  exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨b _ (by linarith), Finset.mem_product.2 ⟨b _ (by linarith), b _ (by linarith)⟩⟩)
/-- The filled plane waves. -/
def Sf (L0 : 0 < L) : Finset Z := (Set.Finite.subset (ez_fin L0 (1 / 2)) (show {a : Z | nsq (pt L a) < 1} ⊆ _ from fun a (h : nsq (pt L a) < 1) => by
    show en _ ≤ _; unfold en; linarith)).toFinset
lemma mem_Sf (L0 : 0 < L) (a : Z) : a ∈ Sf L0 ↔ nsq (pt L a) < 1 := by unfold Sf; simp
lemma card_Sf (L0 : 0 < L) : Nat.card {a : Z // nsq (pt L a) < 1} = (Sf L0).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => (mem_Sf L0 a).symm)
def wt (L : ℝ) (a : Z) : ℝ := 1 + ez L a
lemma f_sum {q : ℝ} (q0 : 0 < q) : Summable fun t : ℤ => (1 + q * (t:ℝ) ^ 2) ^ (-(2/3) : ℝ) := by
  have h := (Real.summable_abs_int_rpow (b := 4/3) (by norm_num)).mul_left (q ^ (-(2/3) : ℝ))
  refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_) (h.add (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable)
  by_cases t0 : t = 0
  · subst t0; simp
  · rw [ite_eq_right t0, add_zero]
    have a0 : 0 < |(t:ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 t0)
    have : (|(t:ℝ)|) ^ (-(4/3) : ℝ) = ((t:ℝ) ^ 2) ^ (-(2/3) : ℝ) := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul a0.le]; norm_num
    rw [this, ← Real.mul_rpow q0.le (sq_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (by rw [← sq_abs]; positivity) (by linarith) (by norm_num)
lemma w_sum (L0 : 0 < L) : Summable (hw (wt L)) := by
  have p := pi_pos
  set q := (2 * π / L) ^ 2 / 2 with hq
  have q0 : 0 < q := by positivity
  have nn : ∀ t : ℤ, 0 ≤ (1 + q * (t:ℝ) ^ 2) ^ (-(2/3) : ℝ) := fun t => by positivity
  refine Summable.of_nonneg_of_le (fun _ => hw_nn _) (fun a => ?_) ((f_sum q0).mul_of_nonneg
    ((f_sum q0).mul_of_nonneg (f_sum q0) nn nn) nn fun _ => mul_nonneg (nn _) (nn _))
  have w1 : 0 < wt L a := by unfold wt; linarith [ez_nn (L := L) a]
  have x : 0 ≤ q * (a.1:ℝ) ^ 2 := by positivity
  have y : 0 ≤ q * (a.2.1:ℝ) ^ 2 := by positivity
  have z : 0 ≤ q * (a.2.2:ℝ) ^ 2 := by positivity
  have w2 : wt L a = 1 + q * (a.1:ℝ) ^ 2 + q * (a.2.1:ℝ) ^ 2 + q * (a.2.2:ℝ) ^ 2 := by unfold wt; rw [ez_eq, ← hq]; ring
  rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  have : hw (wt L) a = ((wt L a) ^ 3) ^ (-(2/3) : ℝ) := by
    unfold hw
    rw [← Real.rpow_natCast (wt L a) 3, ← Real.rpow_mul w1.le, one_div, ← Real.rpow_natCast (wt L a) 2, ← Real.rpow_neg w1.le]
    norm_num
  rw [this]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
  rw [w2]
  generalize q * (a.1:ℝ) ^ 2 = X at *
  generalize q * (a.2.1:ℝ) ^ 2 = Y at *
  generalize q * (a.2.2:ℝ) ^ 2 = T at *
  have h1 : 1 + X ≤ 1 + X + Y + T := by linarith
  have h2 : 1 + Y ≤ 1 + X + Y + T := by linarith
  have h3 : 1 + T ≤ 1 + X + Y + T := by linarith
  calc _ ≤ (1 + X + Y + T) * ((1 + X + Y + T) * (1 + X + Y + T)) := by gcongr
    _ = _ := by ring
lemma hyp (L0 : 0 < L) (M0 : 0 < M) : ∃ μ g c W K, Hyp (ez L) (sh M) (Sf L0) (wt L) μ g c W K := by
  have M1 : (0:ℤ) < M := Int.natCast_pos.2 M0
  have : ∃ t, 0 ≤ t ∧ t < (1/2 : ℝ) ∧ ∀ a ∈ Sf L0, ez L a ≤ t := by
    classical
    refine ⟨(insert (0:ℝ) ((Sf L0).image (ez L))).max' (Finset.insert_nonempty _ _),
      Finset.le_max' _ _ (Finset.mem_insert_self _ _), ?_, fun a h => Finset.le_max' _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))⟩
    rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      have := (mem_Sf L0 a).1 ha
      unfold ez en; linarith
  obtain ⟨t, t0, t1, ht⟩ := this
  have out : ∀ a ∉ Sf L0, 1 / 2 ≤ ez L a := fun a h => by
    have : 1 ≤ nsq (pt L a) := not_lt.1 fun h' => h ((mem_Sf L0 a).2 h')
    unfold ez en; linarith
  have sq : ∀ x y : ℤ, ((x + y : ℤ) : ℝ) = x + y := fun x y => by push_cast; ring
  refine ⟨(t + 1/2) / 2, (1/2 - t) / 2, 2 / 3 * (1/2 - t), 3 / 2, 2 + (2 * π / L * M) ^ 2, by linarith, fun a h => by linarith [ht a h],
    fun a h => by linarith [out a h], ?_, ?_, fun a => by unfold wt; linarith [ez_nn (L := L) a],
    fun a h => by unfold wt; linarith [ht a h], fun a => ⟨?_, ?_⟩, by linarith, fun a ha b hb => ?_⟩
  · intro h
    have := congrArg (fun z : Z => z.2.2) h
    simp [sh] at this; omega
  · intro h
    have := congrArg (fun z : Z => z.2.2) h
    simp [sh] at this; omega
  · unfold wt; rw [ez_eq, ez_eq]
    simp only [sh, Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    generalize 2 * π / L = κ
    have := sq_nonneg (κ * (a.2.2 + 2 * M : ℝ))
    have h1 := sq_nonneg (κ * (a.1:ℝ))
    have h2 := sq_nonneg (κ * (a.2.1:ℝ))
    have h3 : 0 ≤ (κ * M) ^ 2 * (κ ^ 2 / 2 * ((a.1:ℝ) ^ 2 + (a.2.1:ℝ) ^ 2 + ((a.2.2:ℝ) + M) ^ 2)) := by positivity
    nlinarith
  · unfold wt; rw [ez_eq, ez_eq]
    simp only [sh, Prod.fst_sub, Prod.snd_sub, sub_zero]
    push_cast
    generalize 2 * π / L = κ
    have := sq_nonneg (κ * (a.2.2 - 2 * M : ℝ))
    have h1 := sq_nonneg (κ * (a.1:ℝ))
    have h2 := sq_nonneg (κ * (a.2.1:ℝ))
    have h3 : 0 ≤ (κ * M) ^ 2 * (κ ^ 2 / 2 * ((a.1:ℝ) ^ 2 + (a.2.1:ℝ) ^ 2 + ((a.2.2:ℝ) - M) ^ 2)) := by positivity
    nlinarith
  · unfold wt; nlinarith [ht a ha, out b hb]
lemma vz_bd (m0 : 0 < m) (a : Z) : |vz L m a| ≤ 4 * π / m ^ 2 := by
  have p := pi_pos
  unfold vz R11.E11.Final.v
  have : 0 ≤ nsq (pt L a) := by unfold nsq; positivity
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-! ### The limits are those of a finite set of plane waves -/
variable {B : Finset Z}
lemma oc_eq (L0 : 0 < L) (a : Z) : Orb.oc (Sf L0) a = oz L a := by
  unfold Orb.oc oz n; simp only [mem_Sf]
lemma g1_supp (L0 : 0 < L) (hB : Big B L M) {a b : Z} (h : Orb.g1 (ez L) (sh (M:ℤ)) (Sf L0) a b ≠ 0) : a ∈ B ∧ b ∈ B := by
  unfold Orb.g1 at h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  have x : b = a + sh M ∨ a = b + sh M := by by_contra k; exact h1 (ite_eq_right k)
  have y : nsq (pt L a) < 1 ∨ nsq (pt L b) < 1 := by
    by_contra k
    rw [not_or] at k
    apply h2
    rw [oc_eq, oc_eq]; unfold oz n; rw [ite_eq_right k.1, ite_eq_right k.2]; simp
  rcases x with rfl | rfl <;> rcases y with y | y
  · exact ⟨(hB _ y).1, (hB _ y).2.1⟩
  · exact ⟨by have := (hB _ y).2.2; rwa [add_sub_cancel_right] at this, (hB _ y).1⟩
  · exact ⟨(hB _ y).1, by have := (hB _ y).2.2; rwa [add_sub_cancel_right] at this⟩
  · exact ⟨(hB _ y).2.1, (hB _ y).1⟩
lemma g1_box (L0 : 0 < L) (a b : B) : Orb.g1 (ez L) (sh (M:ℤ)) (Sf L0) a b = R12.E12C.Box.g1 (fun a : B => ez L a) (Vc B M) (Sc B L) a b := by
  unfold Orb.g1 R12.E12C.Box.g1 Vc
  rw [oc_eq, oc_eq, Matrix.of_apply]
  congr 1
  split_ifs <;> rfl
lemma g2_box (L0 : 0 < L) (hB : Big B L M) (a : B) : Orb.g2 (ez L) (sh (M:ℤ)) (Sf L0) a = R12.E12C.Box.g2 (fun a : B => ez L a) (Vc B M) (Sc B L) a := by
  unfold Orb.g2 R12.E12C.Box.g2
  rw [oc_eq]
  congr 1
  rw [tsum_eq_sum (s := B) fun c hc => by
    by_contra k; exact hc (g1_supp L0 hB (left_ne_zero_of_mul k)).2, ← Finset.sum_coe_sort B]
  exact Finset.sum_congr rfl fun c _ => by rw [g1_box, g1_box]
lemma g2_supp (L0 : 0 < L) (hB : Big B L M) {a : Z} (h : Orb.g2 (ez L) (sh (M:ℤ)) (Sf L0) a ≠ 0) : a ∈ B := by
  by_contra k
  apply h
  unfold Orb.g2
  have : ∀ c, Orb.g1 (ez L) (sh (M:ℤ)) (Sf L0) a c * Orb.g1 (ez L) (sh (M:ℤ)) (Sf L0) c a = 0 := fun c => by
    by_contra q; exact k (g1_supp L0 hB (left_ne_zero_of_mul q)).1
  simp [this]
lemma oc_supp (L0 : 0 < L) (hB : Big B L M) {a : Z} (h : Orb.oc (Sf L0) a ≠ 0) : a ∈ B := by
  by_contra k
  exact h (oc_out fun q => k (hB a ((mem_Sf L0 a).1 q)).1)
/-- The value of the second-order form in a finite set of plane waves. -/
def RB (B : Finset Z) (L m : ℝ) (M : ℕ) : ℂ :=
  (∑ a : B, ∑ c : B, ((R12.E12C.Box.ww L m a a c c * R12.E12C.Box.oc (Sc B L) a : ℝ) : ℂ) *
      (R12.E12C.Box.g2 (fun a : B => ez L a) (Vc B M) (Sc B L) c + conj (R12.E12C.Box.g2 (fun a : B => ez L a) (Vc B M) (Sc B L) c)))
    + ∑ a : B, ∑ b : B, ∑ c : B, ∑ d : B, (R12.E12C.Box.ww L m a b c d : ℂ) *
      (R12.E12C.Box.g1 (fun a : B => ez L a) (Vc B M) (Sc B L) a b * conj (R12.E12C.Box.g1 (fun a : B => ez L a) (Vc B M) (Sc B L) c d))
lemma ql_sum (L0 : 0 < L) (hB : Big B L M) : ∑' p, ql (ez L) (sh (M:ℤ)) (Sf L0) (vz L m) p = RB B L m M := by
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
  have dg : ∀ a c : B, R12.E12C.Box.ww L m a a c c = vz L m ((a:Z) - c) := fun a c => by
    unfold R12.E12C.Box.ww; rw [ite_eq_left rfl]
  congr 1
  · have r : ∀ a : B, ∑ b : B, ∑ c : B, (vz L m ((a:Z) - c) : ℂ) * (if (a:Z) = b then
        (Orb.oc (Sf L0) a : ℂ) * conj (Orb.g2 (ez L) (sh (M:ℤ)) (Sf L0) c) + Orb.g2 (ez L) (sh (M:ℤ)) (Sf L0) a * Orb.oc (Sf L0) c else 0)
        = ∑ c : B, (vz L m ((a:Z) - c) : ℂ) * ((Orb.oc (Sf L0) a : ℂ) * conj (Orb.g2 (ez L) (sh (M:ℤ)) (Sf L0) c) + Orb.g2 (ez L) (sh (M:ℤ)) (Sf L0) a * Orb.oc (Sf L0) c) := fun a => by
      rw [Finset.sum_eq_single a (fun b _ hb => by
        have : (a:Z) ≠ b := fun h => hb (Subtype.ext h.symm)
        simp [this]) (fun h => absurd (Finset.mem_univ a) h)]
      simp
    simp only [r, mul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [dg, g2_box L0 hB, oc_eq, ← R12.E12C.Box.vz_neg, neg_sub, R12.E12C.Box.oc_oz]; push_cast; ring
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
        unfold R12.E12C.Box.ww
        rw [ite_eq_right fun h => hd (Subtype.ext ((iff d).1 h))]; simp) (fun h => absurd (Finset.mem_univ _) h)]
      unfold R12.E12C.Box.ww
      rw [ite_eq_left ((iff _).2 rfl), ← g1_box L0, ← g1_box L0]
    · have z : Orb.g1 (ez L) (sh (M:ℤ)) (Sf L0) c ((b:Z) - a + c) = 0 := by by_contra q; exact k (g1_supp L0 hB q).2
      rw [z, Finset.sum_eq_zero fun d _ => by
        unfold R12.E12C.Box.ww
        rw [ite_eq_right fun h => k ((iff d).1 h ▸ d.2)]; simp]
      simp
/-- The exchange coefficient of a big finite set, from the two ways to compute it. -/
lemma RB_val (M0 : 0 < M) (hB : Big B L M) : -(1 / L ^ 3) ^ 2 * (RB B L m M).re
    = 2 * ∑ p ∈ B, ∑ p' ∈ B, (1 / L ^ 3) ^ 2 * (R11.E11.Final.Ig (2 * π * ((M:ℤ):ℝ) / L) m 0 (pt L p) (pt L p')).re := by
  choose γ h using fun ε => R12.E12C.Box.ground_exists (R12.E12C.Box.Hc B L M ε) (Sc B L)
  have x := R12.E12C.Box.exchange_second (m := m) (Int.natCast_pos.2 M0) hB h
  obtain ⟨μ, g, g0, h1, h2⟩ := R12.E12C.Box.gap B L
  have h : ∀ ε, R12.E12C.Box.IsGround (R12.E12C.Box.Hm (fun a : B => ez L a) (Vc B M) ε) (Finset.univ.filter (Sc B L)).card (γ ε) := h
  have γ0 : γ 0 = R12.E12C.Box.P0 (Sc B L) := by
    ext a b
    have := dev g0 h1 h2 (h 0) a b
    rw [abs_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have q := R12.E12C.Box.Q_lim Vc_herm g0 h1 h2 h (w := R12.E12C.Box.ww L m) (fun a c d cd => by
    unfold R12.E12C.Box.ww; rw [ite_eq_right]; intro z; exact cd (Subtype.ext (sub_right_injective z))) (fun a b c d => by
    unfold R12.E12C.Box.ww
    by_cases z : (a : Z) - c = b - d
    · rw [ite_eq_left z, ite_eq_left (by rw [← neg_sub (a : Z), z, neg_sub]), ← R12.E12C.Box.vz_neg, neg_sub]
    · rw [ite_eq_right z, ite_eq_right (fun z' => z (by rw [← neg_sub (c : Z), z', neg_sub]))])
  have r := ((Complex.continuous_re.tendsto _).comp q).const_mul (-(1 / L ^ 3) ^ 2)
  refine tendsto_nhds_unique (r.congr fun ε => ?_) x
  rw [R12.E12C.Box.Ex_eq, R12.E12C.Box.Ex_eq, γ0]
  simp only [Function.comp]
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.sub_re]; ring
lemma dens_val (L0 : 0 < L) (hB : Big B L M) : 2 / (L:ℂ) ^ 3 * ∑' a, Orb.g1 (ez L) (sh (M:ℤ)) (Sf L0) a (a + sh M)
    = ((2 * ∑ p ∈ B, 1 / L ^ 3 * ((n (pt L p) - n (up (2 * π * ((M:ℤ):ℝ) / L) (pt L p)))
      / (en (pt L p) - en (up (2 * π * ((M:ℤ):ℝ) / L) (pt L p)))) : ℝ) : ℂ) := by
  rw [tsum_eq_sum (s := B) fun a ha => by by_contra k; exact ha (g1_supp L0 hB k).1]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold Orb.g1
  have q := R12.E12C.Box.pt_up (L := L) (M := M) a
  push_cast at q
  rw [ite_eq_left (Or.inl rfl), oc_eq, oc_eq, q]
  unfold oz ez; push_cast; ring
/-- **The complete basis has the coefficients of every big finite set.** -/
theorem complete (L0 : 0 < L) (M0 : 0 < M) (m0 : 0 < m) (hB : Big B L M) {N : ℕ} (hN : N = (Sf L0).card)
    {φ : ℝ → Fin N → Z → ℂ} (h : ∀ ε, Gr (ez L) (sh (M:ℤ)) ε (φ ε)) :
    Tendsto (fun ε => (-(1 / L ^ 3) ^ 2 * (∑' p, qt (vz L m) (dm (φ ε)) p).re
        - -(1 / L ^ 3) ^ 2 * (∑' p, qt (vz L m) (dm (φ 0)) p).re) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (2 * ∑ p ∈ B, ∑ p' ∈ B, (1 / L ^ 3) ^ 2 * (R11.E11.Final.Ig (2 * π * ((M:ℤ):ℝ) / L) m 0 (pt L p) (pt L p')).re)) ∧
    Tendsto (fun ε : ℝ => 2 / (L:ℂ) ^ 3 * (∑' a, dm (φ ε) a (a + sh M)) / ε) (𝓝[≠] 0)
      (𝓝 ((2 * ∑ p ∈ B, 1 / L ^ 3 * ((n (pt L p) - n (up (2 * π * ((M:ℤ):ℝ) / L) (pt L p)))
        / (en (pt L p) - en (up (2 * π * ((M:ℤ):ℝ) / L) (pt L p)))) : ℝ) : ℂ)) ∧
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), Summable (qt (vz L m) (dm (φ ε))) := by
  subst hN
  obtain ⟨μ, g, c, W, K, H⟩ := hyp L0 M0
  have hs := w_sum L0
  refine ⟨?_, ?_, exch_sm H hs h (vz_bd m0)⟩
  · have x := exch H hs h (vz_bd (L := L) m0)
    rw [ql_sum L0 hB] at x
    have r := ((Complex.continuous_re.tendsto _).comp x).const_mul (-(1 / L ^ 3) ^ 2)
    rw [RB_val M0 hB] at r
    refine r.congr fun ε => ?_
    simp only [Function.comp]
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.sub_re]; ring
  · have x := (dens H hs h).const_mul (2 / (L:ℂ) ^ 3)
    rw [dens_val L0 hB] at x
    exact x.congr fun ε => by rw [mul_div_assoc]
end R13.E13B.Lat
#print axioms R13.E13B.Lat.complete