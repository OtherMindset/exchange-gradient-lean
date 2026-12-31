import LongTable.P_mybpvrxe_novtz6

/-!
Exchange gradient, Z17A file 2 of 4 (supporting). For a function `h` of the squared momentum transfer let
`S B k j h` be the lattice double sum of the box coefficient with kernel `h(|q-y|²)/|q-y|²`, `0` at `q = y`.
`bound`: `|S B k j h| ≤ C M` when `|h| ≤ M` on `(0,100]`, with `C` independent of the box, of `B` and of `h`.
The factor `1/q_z` is controlled by reflecting the lattice at the height of `q`: no smoothness of `h` is used.
-/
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

lemma mass (k0 : 0 < k) (k1 : k ≤ 1/2) (j0 : 0 < j) (a : Z) (S : Finset Z) :
    dl k j ^ 3 * ∑ b ∈ S, |fk k (qz k j b) + fk k (qz k j (sg a b))| ≤ 72 * |(qz k j a).2| := by
  classical
  have d0 := dl_pos k0 j0
  have d1 := dl_le k0 k1 j0
  set d := dl k j with hd
  have jd : d * j = k := by rw [hd]; unfold dl; field_simp
  set s : ℤ := 2 * a.2.2 + j with hs
  have za : 2 * (qz k j a).2 = d * s := by rw [hs]; unfold qz; push_cast; rw [← hd]; linarith
  set ρ : ℤ → ℤ → ℝ := fun m n => 1 - (d * m) ^ 2 - (d * n) ^ 2
  have pt : ∀ b : Z, |fk k (qz k j b) + fk k (qz k j (sg a b))| ≤
      |U d 0 (ρ b.1 b.2.1) b.2.2 - U d 0 (ρ b.1 b.2.1) (b.2.2 - s)| + |U d k (ρ b.1 b.2.1) b.2.2 - U d k (ρ b.1 b.2.1) (b.2.2 - s)| := fun b => by
    have zb : (qz k j b).2 = d * b.2.2 + k / 2 := rfl
    have e1 : fk k (qz k j b) = U d 0 (ρ b.1 b.2.1) b.2.2 - U d k (ρ b.1 b.2.1) b.2.2 := by
      unfold fk
      rw [occ_U b 0 _ b.2.2 (by rw [zb]; ring), occ_U b k _ b.2.2 (by rw [zb]; ring)]
    have e2 : fk k (qz k j (sg a b)) = U d k (ρ b.1 b.2.1) (b.2.2 - s) - U d 0 (ρ b.1 b.2.1) (b.2.2 - s) := by
      unfold fk
      rw [sg_qz]
      simp only
      rw [occ_U b k _ (b.2.2 - s) (by rw [zb, za, ← hd]; push_cast; ring), occ_U b 0 _ (b.2.2 - s) (by rw [zb, za, ← hd]; push_cast; ring)]
    rw [e1, e2]
    refine le_trans (le_of_eq ?_) (abs_sub _ _)
    congr 1; ring
  set T1 := S.image fun b : Z => b.1
  set T2 := S.image fun b : Z => b.2.1
  set T3 := S.image fun b : Z => b.2.2
  have sub : S ⊆ T1 ×ˢ (T2 ×ˢ T3) := fun b hb => Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hb,
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hb, Finset.mem_image_of_mem _ hb⟩⟩
  have col : ∀ m n : ℤ, ∑ l ∈ T3, |fk k (qz k j (m, n, l)) + fk k (qz k j (sg a (m, n, l)))| ≤
      (if (d * (m:ℝ)) ^ 2 < 1 then (1:ℝ) else 0) * ((if (d * (n:ℝ)) ^ 2 < 1 then (1:ℝ) else 0) * (4 * |(s:ℝ)|)) := fun m n => by
    refine (Finset.sum_le_sum fun l _ => pt (m, n, l)).trans ?_
    rw [Finset.sum_add_distrib]
    by_cases c : (d * (m:ℝ)) ^ 2 < 1 ∧ (d * (n:ℝ)) ^ 2 < 1
    · rw [ite_eq_left c.1, ite_eq_left c.2]
      have := column d0 0 (ρ m n) s T3
      have := column d0 k (ρ m n) s T3
      linarith
    · have r : ρ m n ≤ 0 := by
        have := sq_nonneg (d * (m:ℝ))
        have := sq_nonneg (d * (n:ℝ))
        show 1 - (d * (m:ℝ)) ^ 2 - (d * (n:ℝ)) ^ 2 ≤ 0
        by_contra h
        exact c ⟨by linarith, by linarith⟩
      have z : ∀ α (l : ℤ), U d α (ρ m n) l = 0 := fun α l => ite_eq_right (not_lt.2 (r.trans (sq_nonneg _)))
      simp only [z, sub_zero, abs_zero, Finset.sum_const_zero, add_zero]
      split_ifs <;> positivity
  have tot : ∑ b ∈ S, |fk k (qz k j b) + fk k (qz k j (sg a b))| ≤
      (∑ m ∈ T1, if (d * (m:ℝ)) ^ 2 < 1 then (1:ℝ) else 0) * ((∑ n ∈ T2, if (d * (n:ℝ)) ^ 2 < 1 then (1:ℝ) else 0) * (4 * |(s:ℝ)|)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => abs_nonneg _).trans ?_
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => col m n
  have n1 := count d0 (by linarith) T1
  have n2 := count d0 (by linarith) T2
  set N1 := ∑ m ∈ T1, if (d * (m:ℝ)) ^ 2 < 1 then (1:ℝ) else 0
  set N2 := ∑ n ∈ T2, if (d * (n:ℝ)) ^ 2 < 1 then (1:ℝ) else 0
  have N10 : 0 ≤ N1 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have N20 : 0 ≤ N2 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have zs : d * |(s:ℝ)| = 2 * |(qz k j a).2| := by
    rw [← abs_two, ← abs_mul, za, abs_mul, abs_of_pos d0]
  calc _ ≤ d ^ 3 * (N1 * (N2 * (4 * |(s:ℝ)|))) := mul_le_mul_of_nonneg_left tot (by positivity)
    _ = (d * N1) * (d * N2) * (4 * (d * |(s:ℝ)|)) := by ring
    _ ≤ 3 * 3 * (4 * (d * |(s:ℝ)|)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul n1 n2 (by positivity) (by norm_num)) (by positivity)
    _ = _ := by rw [zs]; ring

/-! ### The bound -/
/-- The kernel `h(|q-y|²)/|q-y|²`, `0` at coincident points. -/
def w (h : ℝ → ℝ) (q y : P) : ℝ := if q = y then 0 else h (dist2 y q) / dist2 y q
lemma dist2_le {q y : P} {r : ℝ} (h : ‖q - y‖ ≤ r) : dist2 y q ≤ 3 * r ^ 2 := by
  have r0 := (norm_nonneg _).trans h
  rw [Prod.norm_def, Prod.norm_def] at h
  have h1 := abs_le.1 (((le_max_left _ _).trans (le_max_left _ _)).trans h)
  have h2 := abs_le.1 (((le_max_right _ _).trans (le_max_left _ _)).trans h)
  have h3 := abs_le.1 ((le_max_right _ _).trans h)
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 h3
  unfold dist2
  nlinarith [sq_le_sq' h1.1 h1.2, sq_le_sq' h2.1 h2.2, sq_le_sq' h3.1 h3.2]
lemma w_abs {h : ℝ → ℝ} {M : ℝ} (hM : ∀ y, 0 < y → y ≤ 100 → |h y| ≤ M) {q y : P} (n : ‖q - y‖ ≤ 5) :
    q ≠ y → |w h q y| ≤ M * (1 / dist2 y q) := fun e => by
  have p := dist2_pos e
  unfold w
  rw [ite_eq_right e, abs_div, abs_of_pos p, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_right (hM _ p ((dist2_le n).trans (by norm_num))) (by positivity)
lemma split_pow {t D n : ℝ} (t0 : 0 < t) (n0 : 0 < n) (h : n ^ 2 ≤ D) :
    1 / D ≤ t ^ (-(1/2) : ℝ) + t ^ (5/32 : ℝ) * n ^ (-(21/8) : ℝ) := by
  have k : 1 / D ≤ n ^ (-2 : ℝ) := by
    rw [rpow_neg n0.le, ← one_div, rpow_two]
    exact one_div_le_one_div_of_le (by positivity) h
  refine k.trans ?_
  rcases le_total (t ^ (1/4 : ℝ)) n with c | c
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc _ ≤ (t ^ (1/4 : ℝ)) ^ (-2 : ℝ) := rpow_le_rpow_of_nonpos (by positivity) c (by norm_num)
      _ = _ := by rw [← rpow_mul t0.le]; norm_num
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc n ^ (-2 : ℝ) = n ^ (5/8 : ℝ) * n ^ (-(21/8) : ℝ) := by rw [← rpow_add n0]; norm_num
      _ ≤ (t ^ (1/4 : ℝ)) ^ (5/8 : ℝ) * n ^ (-(21/8) : ℝ) := by gcongr
      _ = _ := by rw [← rpow_mul t0.le]; norm_num
/-- The potential of the occupation difference is small near the plane of height `0`. -/
lemma row (k0 : 0 < k) (k1 : k ≤ 1/2) (j0 : 0 < j) {B : Finset Z} (hB : Big B (sd k j) j) {h : ℝ → ℝ} {M : ℝ}
    (M0 : 0 ≤ M) (hM : ∀ y, 0 < y → y ≤ 100 → |h y| ≤ M) {a : Z} (ha : J k (qz k j a) ≠ 0) :
    |dl k j ^ 3 * ∑ b ∈ B, fk k (qz k j b) * w h (qz k j a) (qz k j b)|
      ≤ M * (|(qz k j a).2| ^ (5/32 : ℝ) * (72 + C3)) := by
  classical
  have d0 := dl_pos k0 j0
  set q := qz k j a with hq
  have z2 : q.2 ≠ 0 := fun z => ha (by unfold J; rw [z, div_zero])
  set t := |q.2| with ht
  have t0 : 0 < t := abs_pos.2 z2
  obtain ⟨qa, qb, qc, -⟩ := supp k0 k1 (J_ne ha)
  have t1 : t ≤ 5/4 := qc
  set S := B ∪ B.image (sg a) with hS
  have inv : ∀ b ∈ S, sg a b ∈ S := fun b hb => by
    rcases Finset.mem_union.1 hb with x | x
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ x)
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 x
      rw [sg_sg]; exact Finset.mem_union_left _ hc
  have ws : ∀ b, w h q (qz k j (sg a b)) = w h q (qz k j b) := fun b => by
    have e1 : dist2 (qz k j (sg a b)) q = dist2 (qz k j b) q := by rw [sg_qz]; unfold dist2; simp only; ring
    unfold w
    rw [e1]
    by_cases c : q = qz k j b
    · rw [ite_eq_left c, ite_eq_left (by
        rw [sg_qz, ← hq, ← c]; ext <;> simp; ring)]
    · rw [ite_eq_right c, ite_eq_right fun c' => (dist2_pos c).ne' (by
        rw [← e1, ← c']; unfold dist2; ring)]
  have f1 : ∑ b ∈ B, fk k (qz k j b) * w h q (qz k j b) = ∑ b ∈ S, fk k (qz k j b) * w h q (qz k j b) :=
    Finset.sum_subset Finset.subset_union_left fun b _ hb => by
      rw [not_not.1 (mt (mem_of_fk k0 j0 hB) hb), zero_mul]
  have f2 : ∑ b ∈ S, fk k (qz k j b) * w h q (qz k j b) = ∑ b ∈ S, fk k (qz k j (sg a b)) * w h q (qz k j b) :=
    Finset.sum_nbij' (sg a) (sg a) inv inv (fun b _ => sg_sg a b) (fun b _ => sg_sg a b) fun b _ => by
      rw [sg_sg, ws]
  have f3 : 2 * ∑ b ∈ B, fk k (qz k j b) * w h q (qz k j b)
      = ∑ b ∈ S, (fk k (qz k j b) + fk k (qz k j (sg a b))) * w h q (qz k j b) := by
    rw [f1, two_mul]
    nth_rewrite 2 [f2]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  set D : Z → ℝ := fun b => fk k (qz k j b) + fk k (qz k j (sg a b)) with hD
  have D2 : ∀ b, |D b| ≤ 2 := fun b => (abs_add_le _ _).trans (by linarith [fk_abs k (qz k j b), fk_abs k (qz k j (sg a b))])
  have pw : ∀ b, |D b * w h q (qz k j b)| ≤ M * (t ^ (-(1/2) : ℝ) * |D b|
      + 2 * t ^ (5/32 : ℝ) * (if ‖q - qz k j b‖ ≤ 5 then N q (qz k j b) else 0)) := fun b => by
    have r0 : 0 ≤ (if ‖q - qz k j b‖ ≤ 5 then N q (qz k j b) else 0) := by
      split_ifs
      · exact N_nn _ _
      · rfl
    by_cases z : D b = 0
    · rw [z, zero_mul, abs_zero]; positivity
    by_cases c : q = qz k j b
    · have : w h q (qz k j b) = 0 := ite_eq_left c
      rw [this, mul_zero, abs_zero]; positivity
    have nb : ‖q - qz k j b‖ ≤ 5 := by
      have key : (qz k j b).1.1 ^ 2 < 1 ∧ (qz k j b).1.2 ^ 2 < 1 ∧ |(qz k j b).2| ≤ 15/4 := by
        by_cases y : fk k (qz k j b) = 0
        · have y' : fk k (qz k j (sg a b)) ≠ 0 := fun y' => z (by simp only [hD, y, y', add_zero])
          obtain ⟨x1, x2, x3, -⟩ := supp k0 k1 y'
          rw [sg_qz] at x1 x2 x3
          refine ⟨x1, x2, ?_⟩
          have x3 := abs_le.1 x3
          have qc := abs_le.1 qc
          rw [abs_le]; constructor <;> linarith [x3.1, x3.2, qc.1, qc.2]
        · obtain ⟨x1, x2, x3, -⟩ := supp k0 k1 y
          exact ⟨x1, x2, x3.trans (by norm_num)⟩
      have g1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 key.1)
      have g2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 key.2.1)
      have g3 := abs_le.1 key.2.2
      have h1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 qa)
      have h2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 qb)
      have h3 := abs_le.1 qc
      rw [Prod.norm_def, Prod.norm_def]
      refine max_le (max_le ?_ ?_) ?_ <;> rw [Real.norm_eq_abs] <;> refine abs_le.2 ⟨?_, ?_⟩ <;>
        simp only [Prod.fst_sub, Prod.snd_sub] <;> linarith
    have n0 : 0 < ‖q - qz k j b‖ := norm_pos_iff.2 (sub_ne_zero.2 c)
    have sp := split_pow t0 n0 (dist2_norm q (qz k j b))
    have Nv : N q (qz k j b) = ‖q - qz k j b‖ ^ (-(21/8) : ℝ) := ite_eq_right c
    rw [ite_eq_left nb, Nv, abs_mul]
    have wa := w_abs hM nb c
    have x0 : 0 ≤ t ^ (5/32 : ℝ) * ‖q - qz k j b‖ ^ (-(21/8) : ℝ) := by positivity
    calc _ ≤ |D b| * (M * (t ^ (-(1/2) : ℝ) + t ^ (5/32 : ℝ) * ‖q - qz k j b‖ ^ (-(21/8) : ℝ))) :=
          mul_le_mul_of_nonneg_left (wa.trans (mul_le_mul_of_nonneg_left sp M0)) (abs_nonneg _)
      _ = M * (t ^ (-(1/2) : ℝ) * |D b| + |D b| * (t ^ (5/32 : ℝ) * ‖q - qz k j b‖ ^ (-(21/8) : ℝ))) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ M0
        have := mul_le_mul_of_nonneg_right (D2 b) x0
        linarith
  have m1 := mass k0 k1 j0 a S
  have m2 := sum_N3 k0 j0 S a
  rw [← hq] at m1 m2
  have two : |2 * (dl k j ^ 3 * ∑ b ∈ B, fk k (qz k j b) * w h q (qz k j b))| ≤
      M * (t ^ (-(1/2) : ℝ) * (72 * t) + 2 * t ^ (5/32 : ℝ) * C3) := by
    rw [mul_left_comm, f3, abs_mul, abs_of_pos (by positivity : 0 < dl k j ^ 3)]
    calc _ ≤ dl k j ^ 3 * ∑ b ∈ S, M * (t ^ (-(1/2) : ℝ) * |D b|
          + 2 * t ^ (5/32 : ℝ) * (if ‖q - qz k j b‖ ≤ 5 then N q (qz k j b) else 0)) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => pw b)) (by positivity)
      _ = M * (t ^ (-(1/2) : ℝ) * (dl k j ^ 3 * ∑ b ∈ S, |D b|)
          + 2 * t ^ (5/32 : ℝ) * (dl k j ^ 3 * ∑ b ∈ S, (if ‖q - qz k j b‖ ≤ 5 then N q (qz k j b) else 0))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ _ := by gcongr
  rw [abs_mul, abs_two] at two
  have e : t ^ (-(1/2) : ℝ) * (72 * t) = 72 * (t ^ (5/32 : ℝ) * t ^ (11/32 : ℝ)) := by
    rw [← rpow_add t0]
    nth_rewrite 2 [← rpow_one t]
    rw [mul_left_comm, ← rpow_add t0]; norm_num
  have u : t ^ (11/32 : ℝ) ≤ 2 := by
    calc _ ≤ (2:ℝ) ^ (11/32 : ℝ) := by gcongr; linarith
      _ ≤ (2:ℝ) ^ (1:ℝ) := by gcongr <;> norm_num
      _ = 2 := rpow_one 2
  have v0 : 0 < t ^ (5/32 : ℝ) := by positivity
  have fin : t ^ (-(1/2) : ℝ) * (72 * t) + 2 * t ^ (5/32 : ℝ) * C3 ≤ 2 * (t ^ (5/32 : ℝ) * (72 + C3)) := by
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left u v0.le]
  have := mul_le_mul_of_nonneg_left fin M0
  linarith
lemma pairs {m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1/2) (m0 : 0 < m) (j0 : 0 < j) {B : Finset Z} (hB : Big B (sd k j) j) :
    dl k j ^ 3 * ∑ a ∈ B, dl k j ^ 3 * ∑ b ∈ B, |J k (qz k j a)| * |J k (qz k j b)| * g m (qz k j a) (qz k j b)
      ≤ m ^ (1/4 : ℝ) * (2 * (C1 k * C2) + C1 k ^ 2) := by
  have d0 := dl_pos k0 j0
  set d := dl k j ^ 3 with hd
  have d3 : 0 < d := by positivity
  set A : Z → ℝ := fun a => |J k (qz k j a)| with hA
  have A0 : ∀ a, 0 ≤ A a := fun a => abs_nonneg _
  set m4 := m ^ (1/4 : ℝ) with hm4
  have m40 : 0 < m4 := by positivity
  set S1 := ∑ a ∈ B, A a ^ (7/4 : ℝ) with hS1
  have S10 : 0 ≤ S1 := Finset.sum_nonneg fun a _ => by have := A0 a; positivity
  have b1 : d * S1 ≤ C1 k := sum_J k0 k1 j0 hB
  set N' : Z → Z → ℝ := fun a b => if J k (qz k j b) = 0 then 0 else N (qz k j a) (qz k j b) with hN'
  have Nsym : ∀ q y : P, N q y = N y q := fun q y => by
    unfold N; rw [norm_sub_rev]
    by_cases h : q = y
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have b2 : ∀ a, A a ^ (7/4 : ℝ) * (d * ∑ b ∈ B, N' a b) ≤ A a ^ (7/4 : ℝ) * C2 := fun a => by
    have a0 := A0 a
    by_cases z : J k (qz k j a) = 0
    · have : A a = 0 := by simp [hA, z]
      rw [this, zero_rpow (by norm_num), zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (sum_N k0 k1 j0 hB z) (by positivity)
  have pr : ∀ a b, A a * A b * g m (qz k j a) (qz k j b) ≤
      m4 * (A a ^ (7/4 : ℝ) * N' a b + A b ^ (7/4 : ℝ) * N' b a + A a ^ (7/4 : ℝ) * A b ^ (7/4 : ℝ)) := fun a b => by
    have a0 := A0 a
    have b0 := A0 b
    by_cases za : J k (qz k j a) = 0
    · have : A a = 0 := by simp [hA, za]
      have e : N' b a = 0 := ite_eq_left za
      rw [this, e, zero_rpow (by norm_num)]; simp
    by_cases zb : J k (qz k j b) = 0
    · have : A b = 0 := by simp [hA, zb]
      have e : N' a b = 0 := ite_eq_left zb
      rw [this, e, zero_rpow (by norm_num)]; simp
    have e1 : N' a b = N (qz k j a) (qz k j b) := ite_eq_right zb
    have e2 : N' b a = N (qz k j a) (qz k j b) := (ite_eq_right za).trans (Nsym _ _)
    rw [e1, e2]
    exact pair_bd m0 _ _ a0 b0
  have tot : d * ∑ a ∈ B, d * ∑ b ∈ B, A a * A b * g m (qz k j a) (qz k j b) ≤ m4 * (2 * (C1 k * C2) + C1 k ^ 2) := by
    have s1 : d * ∑ a ∈ B, d * ∑ b ∈ B, A a * A b * g m (qz k j a) (qz k j b) ≤
        d * ∑ a ∈ B, d * ∑ b ∈ B, m4 * (A a ^ (7/4 : ℝ) * N' a b + A b ^ (7/4 : ℝ) * N' b a + A a ^ (7/4 : ℝ) * A b ^ (7/4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun b _ => pr a b) d3.le) d3.le
    set X := ∑ a ∈ B, A a ^ (7/4 : ℝ) * (d * ∑ b ∈ B, N' a b) with hX
    have s2 : d * ∑ a ∈ B, d * ∑ b ∈ B, m4 * (A a ^ (7/4 : ℝ) * N' a b + A b ^ (7/4 : ℝ) * N' b a + A a ^ (7/4 : ℝ) * A b ^ (7/4 : ℝ))
        = m4 * (d * X + d * X + (d * S1) * (d * S1)) := by
      have x1 : ∑ a ∈ B, ∑ b ∈ B, A a ^ (7/4 : ℝ) * N' a b * d = X := by
        rw [hX]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      have x2 : ∑ a ∈ B, ∑ b ∈ B, A b ^ (7/4 : ℝ) * N' b a * d = X := by rw [Finset.sum_comm, x1]
      have x3 : ∑ a ∈ B, ∑ b ∈ B, A a ^ (7/4 : ℝ) * A b ^ (7/4 : ℝ) = S1 * S1 := by rw [hS1, Finset.sum_mul_sum]
      have x4 : ∑ a ∈ B, d * ∑ b ∈ B, m4 * (A a ^ (7/4 : ℝ) * N' a b + A b ^ (7/4 : ℝ) * N' b a + A a ^ (7/4 : ℝ) * A b ^ (7/4 : ℝ))
          = m4 * (∑ a ∈ B, ∑ b ∈ B, A a ^ (7/4 : ℝ) * N' a b * d + ∑ a ∈ B, ∑ b ∈ B, A b ^ (7/4 : ℝ) * N' b a * d
            + d * ∑ a ∈ B, ∑ b ∈ B, A a ^ (7/4 : ℝ) * A b ^ (7/4 : ℝ)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [x4, x1, x2, x3]; ring
    have s3 : d * X ≤ C1 k * C2 := by
      have : X ≤ S1 * C2 := by rw [hX, hS1, Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => b2 a
      calc _ ≤ d * (S1 * C2) := mul_le_mul_of_nonneg_left this d3.le
        _ = d * S1 * C2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right b1 C2_nn
    have s4 : (d * S1) * (d * S1) ≤ C1 k ^ 2 := by
      rw [sq]; exact mul_le_mul b1 b1 (by positivity) (C1_nn k)
    rw [s2] at s1
    exact s1.trans (mul_le_mul_of_nonneg_left (by linarith) m40.le)
  exact tot
/-- The lattice double sum of the box coefficient with kernel `w h`. -/
def S (B : Finset Z) (k : ℝ) (j : ℕ) (h : ℝ → ℝ) : ℝ := dl k j ^ 3 * ∑ a ∈ B, dl k j ^ 3 * ∑ b ∈ B,
  J k (qz k j a) * J k (qz k j b) * ((qz k j b).2 / (qz k j a).2 - 1) * w h (qz k j a) (qz k j b)
def Cb (k : ℝ) : ℝ := C4 k * (72 + C3) + 2 * (10 ^ (1/4 : ℝ) * (2 * (C1 k * C2) + C1 k ^ 2))
/-- **The double sum is bounded by the size of `h`, uniformly in the box.** -/
theorem bound (k0 : 0 < k) (k1 : k ≤ 1/2) (j0 : 0 < j) {B : Finset Z} (hB : Big B (sd k j) j) {h : ℝ → ℝ} {M : ℝ}
    (M0 : 0 ≤ M) (hM : ∀ y, 0 < y → y ≤ 100 → |h y| ≤ M) : |S B k j h| ≤ Cb k * M := by
  have d0 := dl_pos k0 j0
  have d3 : 0 < dl k j ^ 3 := by positivity
  have pa : ∀ a ∈ B, |dl k j ^ 3 * ∑ b ∈ B, J k (qz k j a) * J k (qz k j b) * ((qz k j b).2 / (qz k j a).2 - 1)
      * w h (qz k j a) (qz k j b)| ≤ M * (72 + C3) * |J k (qz k j a)| ^ (59/32 : ℝ)
        + 2 * M * (dl k j ^ 3 * ∑ b ∈ B, |J k (qz k j a)| * |J k (qz k j b)| * g 10 (qz k j a) (qz k j b)) := fun a _ => by
    have c3 := C3_nn
    have s0 : 0 ≤ ∑ b ∈ B, |J k (qz k j a)| * |J k (qz k j b)| * g 10 (qz k j a) (qz k j b) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (by positivity) (g_nn _ _ _)
    by_cases ha : J k (qz k j a) = 0
    · have : ∀ b, J k (qz k j a) * J k (qz k j b) * ((qz k j b).2 / (qz k j a).2 - 1) * w h (qz k j a) (qz k j b) = 0 :=
        fun b => by rw [ha]; ring
      simp_rw [this]
      rw [Finset.sum_const_zero, mul_zero, abs_zero]; positivity
    have R := row k0 k1 j0 hB M0 hM ha
    set q := qz k j a with hq
    have z2 : q.2 ≠ 0 := fun z => ha (by unfold J; rw [z, div_zero])
    have t0 : 0 < |q.2| := abs_pos.2 z2
    have e : dl k j ^ 3 * ∑ b ∈ B, J k q * J k (qz k j b) * ((qz k j b).2 / q.2 - 1) * w h q (qz k j b)
        = J k q / q.2 * (dl k j ^ 3 * ∑ b ∈ B, fk k (qz k j b) * w h q (qz k j b))
          - dl k j ^ 3 * ∑ b ∈ B, J k q * J k (qz k j b) * w h q (qz k j b) := by
      rw [mul_left_comm (J k q / q.2), ← mul_sub]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [fJ (qz k j b)]; ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_div]
      have f1 : |fk k q| = 1 := by
        have n := J_ne ha
        unfold fk occ at n ⊢
        split_ifs at n ⊢ <;> simp at n ⊢
      have J1 : |J k q| = |q.2|⁻¹ := by unfold J; rw [abs_div, f1, one_div]
      calc _ ≤ |J k q| / |q.2| * (M * (|q.2| ^ (5/32 : ℝ) * (72 + C3))) := mul_le_mul_of_nonneg_left R (by positivity)
        _ = M * (72 + C3) * (|q.2| ^ (-1 : ℝ) * |q.2| ^ (-1 : ℝ) * |q.2| ^ (5/32 : ℝ)) := by
          rw [J1, rpow_neg_one]; ring
        _ = _ := by
          rw [J1, ← rpow_neg_one, ← rpow_mul t0.le, ← rpow_add t0, ← rpow_add t0]; norm_num
    · rw [abs_mul, abs_of_pos d3, mul_left_comm (2 * M)]
      refine mul_le_mul_of_nonneg_left ?_ d3.le
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul, abs_mul]
      by_cases hb : J k (qz k j b) = 0
      · rw [hb, abs_zero]; simp
      by_cases c : q = qz k j b
      · have : w h q (qz k j b) = 0 := ite_eq_left c
        rw [this, abs_zero, mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (g_nn _ _ _))
      have n : ‖q - qz k j b‖ ≤ 5 / 2 := (norm_sub_le _ _).trans (by linarith [supp_norm k0 k1 ha, supp_norm k0 k1 hb])
      have p := dist2_pos c
      have p2 := dist2_le n
      have gv : g 10 q (qz k j b) = 1 / dist2 (qz k j b) q - 1 / (dist2 (qz k j b) q + 10 ^ 2) := ite_eq_right c
      have k2 : 1 / dist2 (qz k j b) q ≤ 2 * g 10 q (qz k j b) := by
        rw [gv]
        have : 2 * (1 / (dist2 (qz k j b) q + 10 ^ 2)) ≤ 1 / dist2 (qz k j b) q := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) p]; linarith
        linarith
      calc _ ≤ |J k q| * |J k (qz k j b)| * (M * (2 * g 10 q (qz k j b))) :=
            mul_le_mul_of_nonneg_left ((w_abs hM (n.trans (by norm_num)) c).trans (mul_le_mul_of_nonneg_left k2 M0)) (by positivity)
        _ = _ := by ring
  have c3 := C3_nn
  have s4 := sum_J4 k0 k1 j0 hB
  have s5 := pairs (m := 10) k0 k1 (by norm_num) j0 hB
  unfold S
  rw [abs_mul, abs_of_pos d3]
  calc _ ≤ dl k j ^ 3 * ∑ a ∈ B, (M * (72 + C3) * |J k (qz k j a)| ^ (59/32 : ℝ)
        + 2 * M * (dl k j ^ 3 * ∑ b ∈ B, |J k (qz k j a)| * |J k (qz k j b)| * g 10 (qz k j a) (qz k j b))) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum pa)) d3.le
    _ = M * (72 + C3) * (dl k j ^ 3 * ∑ a ∈ B, |J k (qz k j a)| ^ (59/32 : ℝ))
        + 2 * M * (dl k j ^ 3 * ∑ a ∈ B, dl k j ^ 3 * ∑ b ∈ B, |J k (qz k j a)| * |J k (qz k j b)| * g 10 (qz k j a) (qz k j b)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ M * (72 + C3) * C4 k + 2 * M * (10 ^ (1/4 : ℝ) * (2 * (C1 k * C2) + C1 k ^ 2)) := by gcongr
    _ = _ := by unfold Cb; ring
end R17.Z17A.Bound
end
#print axioms R17.Z17A.Bound.mass
#print axioms R17.Z17A.Bound.bound