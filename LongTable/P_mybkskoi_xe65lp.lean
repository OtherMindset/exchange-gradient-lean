import LongTable.P_mybkqbxl_pnq9uj

/-!
Exchange gradient, regulator family, file 4 of 4: which intervals occur as the set of limit points.

`Regulator` and `LimitPoint` are those of file 2 (namespace R14.E14C.Reg), restated in the section
"Reader's form" below.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open R14.E14C.Est R14.E14C.Reg R14.E14C.Ends

noncomputable section

set_option maxHeartbeats 800000

namespace R14.E14C.Range

/-! ### Reader's form: what the names of file 2 stand for. First the density `T`, written out. -/

def ell (k : ℝ) : ℝ := log ((2 + k) / (2 - k))

def G (s Q : ℝ) : ℝ := 1 / 4 * max 0 (min 1 ((s + Q) ^ 2) - (s - Q) ^ 2)

def TA (k Q : ℝ) : ℝ :=
  1 / k ^ 2 * (k * ell k * G 1 Q
    + (∫ s in (1 - k)..(1 + k), 2 * k * (G s Q - G 1 Q) / (1 - s ^ 2))
    - (∫ s in (1 - k)..(1:ℝ), G s Q / (s + k / 2))
    + ∫ s in (1:ℝ)..(1 + k), G s Q / (s - k / 2))

def R (k x : ℝ) : ℝ := √(1 - (k / 2) ^ 2 + x ^ 2)

def kap (k x x' Q : ℝ) : ℝ :=
  max 0 (min (R k x + |x - x'|) (R k x' + Q) - max (R k x - |x - x'|) |R k x' - Q|)
    / (2 * |x - x'|)

def TB (k Q : ℝ) : ℝ :=
  -(1 / (2 * k ^ 2)) * ∫ x in (-(k / 2))..(k / 2), ∫ x' in (-(k / 2))..(k / 2), kap k x x' Q

/-- The density of the static first-order exchange response, in `y = q²`. -/
def T (k y : ℝ) : ℝ := TA k (√y) + TB k (√y)

theorem T_eq (k y : ℝ) : Reg.T k y = T k y := rfl

theorem regulator_iff (g : ℝ → ℝ) : Regulator g ↔
    (Measurable g ∧ (∃ B : ℝ, ∀ s, 0 ≤ s → |g s| ≤ B) ∧ Tendsto g atTop (𝓝 1) ∧
      ∀ ε > (0 : ℝ), ∃ S > (0 : ℝ), ∀ s s' : ℝ, S ≤ s → s ≤ s' →
        |g s' - g s| ≤ ε * (s' / s - 1)) := Iff.rfl

theorem K_def (g : ℝ → ℝ) (k m : ℝ) : K g k m
    = ((∫ y in (0 : ℝ)..(2 + k) ^ 2, T k y * g (y / m ^ 2) / y)
        - -(1 / 4) * ∫ y in (0 : ℝ)..4, g (y / m ^ 2)) / k ^ 2 := rfl

theorem limitPoint_iff (g : ℝ → ℝ) (x : ℝ) : LimitPoint g x ↔
    ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k m : ℝ, 0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧ |K g k m - x| < ε :=
  Iff.rfl

/-- A limit point is one of the two end values or is attained by `Phi g`. -/
lemma attained {g : ℝ → ℝ} (hg : Regulator g) {g0 : ℝ} (h0 : Tendsto g (𝓝[>] 0) (𝓝 g0)) {x : ℝ}
    (hx : LimitPoint g x) : x = 1 / 36 ∨ x = 5 / 72 - g0 / 24 ∨ ∃ c, 0 < c ∧ Phi g c = x := by
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2, n3⟩ := hn
  obtain ⟨a, b⟩ := Phi_ends hg h0
  rw [limit_points hg] at hx
  set r := |x - 1 / 36| / 2 with hr
  set s := |x - (5 / 72 - g0 / 24)| / 2 with hs
  have r0 : 0 < r := half_pos (abs_pos.2 (sub_ne_zero.2 n1))
  have s0 : 0 < s := half_pos (abs_pos.2 (sub_ne_zero.2 n2))
  obtain ⟨u, hu⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 a r r0)
  obtain ⟨v, v0, hv⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (Metric.tendsto_nhds.1 b s s0)
  have v0' : 0 < v := v0
  obtain ⟨mg, ⟨B, hB⟩, -⟩ := hg
  have cpt : IsCompact (Phi g '' Icc (v / 2) (max u v)) := isCompact_Icc.image_of_continuousOn
    ((Phi_cont mg hB).mono fun c hc => lt_of_lt_of_le (half_pos v0') hc.1)
  have cl : IsClosed (Phi g '' Icc (v / 2) (max u v) ∪ (Metric.closedBall (1 / 36) r ∪
      Metric.closedBall (5 / 72 - g0 / 24) s)) :=
    cpt.isClosed.union (Metric.isClosed_closedBall.union Metric.isClosed_closedBall)
  have := closure_minimal ?_ cl hx
  · rcases this with ⟨c, hc, e⟩ | h | h
    · exact n3 c (lt_of_lt_of_le (half_pos v0') hc.1) e
    · rw [Metric.mem_closedBall, Real.dist_eq] at h; linarith
    · rw [Metric.mem_closedBall, Real.dist_eq] at h; linarith
  · rintro _ ⟨c, c0, rfl⟩
    rcases lt_or_ge c (v / 2) with h | h
    · have d : dist (Phi g c) (5 / 72 - g0 / 24) < s := hv ⟨c0, by linarith⟩
      exact Or.inr (Or.inr (Metric.mem_closedBall.2 d.le))
    · rcases le_total u c with h' | h'
      · exact Or.inr (Or.inl (hu c h').le)
      · exact Or.inl ⟨c, ⟨h, h'.trans (le_max_left _ _)⟩, rfl⟩

/-- A regulator equal to `1` from some point on, with limit `g0` at `0+` and limit points `[p, q]`. -/
def Good (g : ℝ → ℝ) (g0 p q : ℝ) : Prop :=
  Regulator g ∧ Tendsto g (𝓝[>] 0) (𝓝 g0) ∧ (∃ S : ℝ, ∀ s, S ≤ s → g s = 1) ∧
    ∀ x, LimitPoint g x ↔ p ≤ x ∧ x ≤ q

lemma phi_bdd {g : ℝ → ℝ} (hg : Regulator g) {p q c : ℝ}
    (h : ∀ x, LimitPoint g x ↔ p ≤ x ∧ x ≤ q) (c0 : 0 < c) : p ≤ Phi g c ∧ Phi g c ≤ q :=
  (h _).1 ((limit_points hg _).2 (subset_closure ⟨c, c0, rfl⟩))

def bump (S s : ℝ) : ℝ := if S < s ∧ s ≤ 4 * S then 1 else 0

lemma bump_meas (S : ℝ) : Measurable (bump S) :=
  Measurable.ite (measurableSet_Ioi.inter measurableSet_Iic) measurable_const measurable_const

lemma bump_mem (S s : ℝ) : 0 ≤ bump S s ∧ bump S s ≤ 1 := by
  unfold bump; split_ifs <;> norm_num

def wt (S c : ℝ) : ℝ := 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * bump S (c ^ 2 * t ^ 2)

lemma cub_int (a b : ℝ) : IntervalIntegrable (fun t : ℝ => (1 - t) ^ 3) volume a b :=
  (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ 3).intervalIntegrable _ _

lemma scaled_int {f : ℝ → ℝ} {H : ℝ} (m : Measurable f) (b : ∀ s, 0 ≤ s → |f s| ≤ H) (c : ℝ) :
    IntervalIntegrable (fun t => (1 - t) ^ 3 * f (c ^ 2 * t ^ 2)) volume 0 1 :=
  prod_int le_rfl zero_le_one (cub_int 0 1) (η := fun t => f (c ^ 2 * t ^ 2)) (H := H)
    (m.comp ((measurable_id.pow_const 2).const_mul _)) (fun t _ => b _ (by positivity))

lemma bump_abs (S s : ℝ) : |bump S s| ≤ 1 := by
  rw [abs_of_nonneg (bump_mem S s).1]; exact (bump_mem S s).2

lemma wt_mem (S c : ℝ) : 0 ≤ wt S c ∧ wt S c ≤ 1 := by
  have i := scaled_int (bump_meas S) (fun s _ => bump_abs S s) c
  have pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t) ^ 3 := fun t ht =>
    pow_nonneg (by linarith [ht.2]) 3
  have l := intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun t ht =>
    mul_nonneg (pos t ht) (bump_mem S (c ^ 2 * t ^ 2)).1
  have u := intervalIntegral.integral_mono_on zero_le_one i (cub_int 0 1) fun t ht =>
    mul_le_of_le_one_right (pos t ht) (bump_mem S (c ^ 2 * t ^ 2)).2
  rw [R3.E3L.Ray.cube] at u
  unfold wt
  constructor <;> linarith

lemma wt_zero {S c : ℝ} (h : c ^ 2 ≤ S) : wt S c = 0 := by
  have : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * bump S (c ^ 2 * t ^ 2)) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have : c ^ 2 * t ^ 2 ≤ S :=
      (mul_le_of_le_one_right (sq_nonneg c) (pow_le_one₀ ht.1 ht.2)).trans h
    simp only [bump, ite_eq_right (fun h : S < c ^ 2 * t ^ 2 ∧ c ^ 2 * t ^ 2 ≤ 4 * S =>
      absurd h.1 (not_lt.2 this)), mul_zero]
  unfold wt; rw [this, intervalIntegral.integral_zero, mul_zero]

lemma wt_pos {S : ℝ} (S0 : 0 < S) : 0 < wt S (2 * √S) := by
  have i := scaled_int (bump_meas S) (fun s _ => bump_abs S s) (2 * √S)
  have e : ∀ t : ℝ, (2 * √S) ^ 2 * t ^ 2 = 4 * S * t ^ 2 := fun t => by
    rw [mul_pow, sq_sqrt S0.le]; ring
  have i1 := i.mono_set (c := 0) (d := 1 / 2) (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl (by norm_num))
  have i2 := i.mono_set (c := 1 / 2) (d := 1) (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc (by norm_num) le_rfl)
  have l : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), (1 - t) ^ 3 * bump S ((2 * √S) ^ 2 * t ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      mul_nonneg (pow_nonneg (by linarith [ht.2]) 3) (bump_mem _ _).1
  have r : (∫ t in (1 / 2 : ℝ)..1, (1 - t) ^ 3 * bump S ((2 * √S) ^ 2 * t ^ 2)) = 1 / 64 := by
    have : (∫ t in (1 / 2 : ℝ)..1, (1 - t) ^ 3 * bump S ((2 * √S) ^ 2 * t ^ 2))
        = ∫ t in (1 / 2 : ℝ)..1, (1 - t) ^ 3 := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
      rw [uIoc_of_le (by norm_num)] at ht
      have a : 1 / 4 < t ^ 2 := by nlinarith [ht.1]
      have b : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have q : S < 4 * S * t ^ 2 ∧ 4 * S * t ^ 2 ≤ 4 * S := by constructor <;> nlinarith
      rw [e]; simp only [bump, ite_eq_left q, mul_one]
    rw [this, intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 3), integral_pow]
    norm_num
  have t := integral_add_adjacent_intervals i1 i2
  unfold wt
  rw [← t, r]; linarith

/-- Push the upper end up to `q'`, keeping the lower end. -/
lemma push {g : ℝ → ℝ} {g0 p q q' : ℝ} (h : Good g g0 p q) (hq : q ≤ q') :
    ∃ g', Good g' g0 p q' := by
  obtain ⟨hg, h0, ⟨S0, hS⟩, L⟩ := h
  obtain ⟨-, ⟨B, hB⟩, -⟩ := id hg
  have mg := hg.1
  have pq : p ≤ q := by
    have := (L _).1 (interval hg h0).1
    exact this.1.trans this.2
  -- a point where the lower end is attained, if it is not an end value
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, p = 1 / 36 ∨ p = 5 / 72 - g0 / 24 ∨ (0 < c1 ∧ Phi g c1 = p) := by
    rcases attained hg h0 ((L p).2 ⟨le_rfl, pq⟩) with a | a | ⟨c, a⟩
    · exact ⟨0, Or.inl a⟩
    · exact ⟨0, Or.inr (Or.inl a)⟩
    · exact ⟨c, Or.inr (Or.inr a)⟩
  set S := max 1 (max S0 (c1 ^ 2)) with hSS
  have S1 : 1 ≤ S := le_max_left _ _
  have Spos : 0 < S := by linarith
  have SS0 : S0 ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have Sc : c1 ^ 2 ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  -- the family
  set f : ℝ → ℝ → ℝ := fun γ s => g s - γ * bump S s with hf
  have mf : ∀ γ, Measurable (f γ) := fun γ => mg.sub ((bump_meas S).const_mul γ)
  have bf : ∀ γ s, 0 ≤ s → |f γ s| ≤ B + |γ| := by
    intro γ s hs
    refine (abs_sub _ _).trans (add_le_add (hB s hs) ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (bump_abs _ _)
  have far : ∀ γ s, 5 * S ≤ s → f γ s = 1 := by
    intro γ s hs
    simp only [hf, bump, ite_eq_right (fun h : S < s ∧ s ≤ 4 * S => by linarith [h.2]),
      hS s (by linarith), mul_zero, sub_zero]
  have near : ∀ γ, Tendsto (f γ) (𝓝[>] 0) (𝓝 g0) := by
    intro γ
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Spos] with s hs
    simp only [hf, bump, ite_eq_right (fun h : S < s ∧ s ≤ 4 * S => by linarith [h.1, hs.2]),
      mul_zero, sub_zero]
  have rf : ∀ γ, Regulator (f γ) := fun γ =>
    regulator_of_eventually_one (mf γ) ⟨_, bf γ⟩ (far γ)
  have ph : ∀ γ c, Phi (f γ) c = Phi g c + γ * wt S c := by
    intro γ c
    have i1 := scaled_int (f := fun s => 1 - g s) (H := 1 + B) (measurable_const.sub mg)
      (fun s hs => (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add le_rfl (hB s hs))) c
    have i2 := scaled_int (bump_meas S) (fun s _ => bump_abs S s) c
    have e : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - f γ (c ^ 2 * t ^ 2)))
        = (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - g (c ^ 2 * t ^ 2)))
          + γ * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * bump S (c ^ 2 * t ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 (i2.const_mul γ)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hf]; ring
    unfold Phi wt
    rw [e]; ring
  -- the supremum as a function of `γ`
  set A : ℝ → Set ℝ := fun γ => (fun c => Phi g c + γ * wt S c) '' Ioi 0 with hA
  have ne : ∀ γ, (A γ).Nonempty := fun γ => ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩
  have wb : ∀ γ c, |γ * wt S c| ≤ |γ| := fun γ c => by
    rw [abs_mul, abs_of_nonneg (wt_mem S c).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (wt_mem S c).2
  have bd : ∀ γ, BddAbove (A γ) := by
    intro γ
    refine ⟨q + |γ|, ?_⟩
    rintro _ ⟨c, c0, rfl⟩
    exact add_le_add (phi_bdd hg L c0).2 ((le_abs_self _).trans (wb γ c))
  have lip : ∀ γ γ', sSup (A γ) ≤ sSup (A γ') + |γ - γ'| := by
    intro γ γ'
    refine csSup_le (ne γ) ?_
    rintro _ ⟨c, c0, rfl⟩
    have a := le_csSup (bd γ') ⟨c, c0, rfl⟩
    have b := (le_abs_self _).trans (wb (γ - γ') c)
    simp only at a ⊢
    linarith
  have cont : Continuous fun γ => sSup (A γ) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun γ γ' => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    have a := lip γ γ'
    have b := lip γ' γ
    rw [abs_sub_comm] at b
    constructor <;> linarith
  have w0 := wt_pos Spos
  have c20 : 0 < 2 * √S := by positivity
  set Γ := (q' - p) / wt S (2 * √S) with hΓ
  have Γ0 : 0 ≤ Γ := div_nonneg (by linarith) w0.le
  have lo : sSup (A 0) ≤ q' := by
    refine csSup_le (ne 0) ?_
    rintro _ ⟨c, c0, rfl⟩
    have := (phi_bdd hg L c0).2
    simp only [zero_mul, add_zero]; linarith
  have hi : q' ≤ sSup (A Γ) := by
    refine le_trans ?_ (le_csSup (bd Γ) ⟨2 * √S, c20, rfl⟩)
    have a := (phi_bdd hg L c20).1
    have b : Γ * wt S (2 * √S) = q' - p := div_mul_cancel₀ _ w0.ne'
    simp only; linarith
  obtain ⟨γ, hγ, e⟩ := intermediate_value_Icc Γ0 cont.continuousOn ⟨lo, hi⟩
  have e : sSup (A γ) = q' := e
  have im : Phi (f γ) '' Ioi 0 = A γ := image_congr fun c _ => ph γ c
  have I := interval (rf γ) (near γ)
  have up : LimitPoint (f γ) q' := by
    rw [limit_points (rf γ), im, ← e]; exact csSup_mem_closure (ne γ) (bd γ)
  have dn : LimitPoint (f γ) p := by
    rcases hc1 with a | a | ⟨c0, a⟩
    · rw [a]; exact I.1
    · rw [a]; exact I.2.1
    · rw [limit_points (rf γ)]
      exact subset_closure ⟨c1, c0, by rw [ph, wt_zero Sc, mul_zero, add_zero, a]⟩
  refine ⟨f γ, rf γ, near γ, ⟨_, far γ⟩, fun x => ⟨fun hx => ?_, fun hx => I.2.2 p x q' dn up hx.1 hx.2⟩⟩
  rw [limit_points (rf γ), im] at hx
  refine closure_minimal ?_ isClosed_Icc hx
  rintro y ⟨c, c0, rfl⟩
  refine ⟨?_, e ▸ le_csSup (bd γ) ⟨c, c0, rfl⟩⟩
  have := (phi_bdd hg L c0).1
  have := mul_nonneg hγ.1 (wt_mem S c).1
  simp only; linarith

/-- The reflection `g ↦ 2 - g` reflects the limit points in `1/36`. -/
lemma reflect {g : ℝ → ℝ} {g0 p q : ℝ} (h : Good g g0 p q) :
    Good (fun s => 2 - g s) (2 - g0) (1 / 18 - q) (1 / 18 - p) := by
  obtain ⟨hg, h0, ⟨S, hS⟩, L⟩ := h
  obtain ⟨-, ⟨B, hB⟩, -⟩ := id hg
  have far : ∀ s, S ≤ s → 2 - g s = 1 := fun s hs => by rw [hS s hs]; norm_num
  have r : Regulator fun s => 2 - g s := regulator_of_eventually_one (measurable_const.sub hg.1)
    ⟨2 + B, fun s hs => (abs_sub _ _).trans (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact add_le_add le_rfl (hB s hs))⟩ far
  have ph : ∀ c, Phi (fun s => 2 - g s) c = 1 / 18 - Phi g c := by
    intro c
    have : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - (2 - g (c ^ 2 * t ^ 2))))
        = -∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - g (c ^ 2 * t ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ => by ring
    unfold Phi; rw [this]; ring
  refine ⟨r, h0.const_sub 2, ⟨S, far⟩, fun x => ?_⟩
  have key : LimitPoint (fun s => 2 - g s) x ↔ LimitPoint g (1 / 18 - x) := by
    rw [limit_points r, limit_points hg, Metric.mem_closure_iff, Metric.mem_closure_iff]
    simp only [exists_mem_image, ph]
    refine forall₂_congr fun ε _ => exists_congr fun c => and_congr_right fun _ => ?_
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm]
    rw [show 1 / 18 - Phi g c - x = 1 / 18 - x - Phi g c by ring]
  rw [key, L]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- The sharp step from `g0` to `1`. -/
lemma start (g0 : ℝ) : Good (fun s => if s ≤ 1 then g0 else 1) g0
    (min (1 / 36) (5 / 72 - g0 / 24)) (max (1 / 36) (5 / 72 - g0 / 24)) := by
  have m : Measurable fun s : ℝ => if s ≤ 1 then g0 else 1 :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have far : ∀ s : ℝ, 2 ≤ s → (if s ≤ 1 then g0 else 1) = 1 := fun s hs =>
    ite_eq_right (by linarith)
  have r := regulator_of_eventually_one m ⟨max |g0| 1, fun s _ => by
    split_ifs
    · exact le_max_left _ _
    · rw [abs_one]; exact le_max_right _ _⟩ far
  have z : Tendsto (fun s : ℝ => if s ≤ 1 then g0 else 1) (𝓝[>] 0) (𝓝 g0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    rw [ite_eq_left hs.2.le]
  obtain ⟨a, b, c⟩ := interval r z
  refine ⟨r, z, ⟨2, far⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have := enclosure r (a := min g0 1) (b := max g0 1) (fun s _ => by
      split_ifs
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨min_le_right _ _, le_max_right _ _⟩) hx
    rcases le_total g0 1 with h | h
    · rw [min_eq_left h, max_eq_right h] at this
      exact ⟨(min_le_left _ _).trans (by linarith), le_trans this.2 (le_max_right _ _)⟩
    · rw [min_eq_right h, max_eq_left h] at this
      exact ⟨(min_le_right _ _).trans this.1, le_trans (by linarith) (le_max_left _ _)⟩
  · rcases le_total (1 / 36) (5 / 72 - g0 / 24) with h | h
    · rw [min_eq_left h, max_eq_right h] at hx; exact c _ x _ a b hx.1 hx.2
    · rw [min_eq_right h, max_eq_left h] at hx; exact c _ x _ b a hx.1 hx.2

/-- **Which intervals occur.** For real `g0`, `p`, `q`: some regulator with limit `g0` at `0+` has
limit points exactly `[p, q]` if and only if `1/36` and `5/72 - g0/24` both lie in `[p, q]`. -/
theorem which_intervals (g0 p q : ℝ) :
    (∃ g : ℝ → ℝ, Regulator g ∧ Tendsto g (𝓝[>] 0) (𝓝 g0) ∧
        ∀ x : ℝ, LimitPoint g x ↔ p ≤ x ∧ x ≤ q) ↔
      (p ≤ 1 / 36 ∧ 1 / 36 ≤ q) ∧ (p ≤ 5 / 72 - g0 / 24 ∧ 5 / 72 - g0 / 24 ≤ q) := by
  constructor
  · rintro ⟨g, hg, h0, L⟩
    obtain ⟨a, b, -⟩ := interval hg h0
    exact ⟨(L _).1 a, (L _).1 b⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    obtain ⟨g1, h1⟩ := push (start g0) (max_le b d)
    obtain ⟨g2, h2⟩ := push (reflect h1) (q' := 1 / 18 - p) (by linarith [le_min a c])
    have h3 := reflect h2
    rw [sub_sub_cancel, sub_sub_cancel, sub_sub_cancel] at h3
    exact ⟨_, h3.1, h3.2.1, h3.2.2.2⟩

/-- With `g(0+) = 0` the limit points can be any interval containing `[1/36, 5/72]`: here `[0, 1]`, so
`g` must leave `[0, 1]`. -/
theorem which_intervals_instance : ∃ g : ℝ → ℝ, Regulator g ∧ Tendsto g (𝓝[>] 0) (𝓝 0) ∧
    ∀ x : ℝ, LimitPoint g x ↔ 0 ≤ x ∧ x ≤ 1 :=
  (which_intervals 0 0 1).2 (by norm_num)

end R14.E14C.Range

#print axioms R14.E14C.Range.which_intervals