import LongTable.P_my95cybd_yvxdem

/-!
Request R5 at the exchange-gradient table (item bare-integral).
One-dimensional analysis of expressions taken from the posts: the closed form
of Qian's `L(u)` (request R4) and the residue at `z = 0` of
`G = α² L(α²) - β² L(β²)`.  The reduction of Qian's multiple integral to these
expressions is a paper derivation and is not checked here.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open ExgReq (lam Lf)

noncomputable section

namespace E2Res

/-- `G(z,w) = (z+w)² L((z+w)²) - (z-w)² L((z-w)²)`, `L` taken at `λ(z), λ(w)`. -/
def G (a b z w : ℝ) : ℝ :=
  (z + w) ^ 2 * Lf (lam a b z) (lam a b w) ((z + w) ^ 2)
    - (z - w) ^ 2 * Lf (lam a b z) (lam a b w) ((z - w) ^ 2)

def Qf (l1 l2 u : ℝ) : ℝ := sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u)

/-- The `x`-derivative of `x² L(x²)`. -/
def dF (a b x z s : ℝ) : ℝ :=
  2 * x * (Lf (lam a b z) (lam a b s) (x ^ 2)
    + (Qf (lam a b z) (lam a b s) (x ^ 2) - lam a b z - lam a b s - x ^ 2) / 2)

/-- The stated residue `lim G(z,s)/z`. -/
def Res (a b s : ℝ) : ℝ :=
  2 * s * (4 * |s| - 2 * s ^ 2 - 2 * (a * b + lam a b s) * (1 + log |s|)
    + 2 * a * b * log (if 0 < s then b else a)
    + 2 * lam a b s * log (if 0 < s then a + s else b - s))

lemma logs_pos {l1 l2 u : ℝ} (h1 : 0 < l1) (h2 : 0 ≤ l2) (hu : 0 < u) :
    0 < Qf l1 l2 u + l2 - l1 + u ∧ 0 < Qf l1 l2 u + l1 - l2 + u := by
  have rad : 0 ≤ u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u := by positivity
  have Q0 : 0 ≤ Qf l1 l2 u := sqrt_nonneg _
  have Q2 : Qf l1 l2 u ^ 2 = u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u := sq_sqrt rad
  constructor
  · have : |l1 - l2 - u| < |Qf l1 l2 u| :=
      sq_lt_sq.1 (by rw [Q2]; nlinarith [mul_pos hu h1])
    rw [abs_of_nonneg Q0] at this
    linarith [le_abs_self (l1 - l2 - u)]
  · rcases lt_or_eq_of_le h2 with h | h
    · have : |l2 - l1 - u| < |Qf l1 l2 u| :=
        sq_lt_sq.1 (by rw [Q2]; nlinarith [mul_pos hu h])
      rw [abs_of_nonneg Q0] at this
      linarith [le_abs_self (l2 - l1 - u)]
    · subst h; linarith

lemma lam_pos {a b s : ℝ} (h1 : -a < s) (h2 : s < b) : 0 < lam a b s :=
  mul_pos (by linarith) (by linarith)

lemma lam_nonneg {a b s : ℝ} (h1 : -a ≤ s) (h2 : s ≤ b) : 0 ≤ lam a b s :=
  mul_nonneg (by linarith) (by linarith)

lemma dF_contAt {a b x z s : ℝ} (hx : x ≠ 0) (hz : 0 < lam a b z) (hs : 0 ≤ lam a b s) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => dF a b p.1 p.2.1 p.2.2) (x, z, s) := by
  have hu : 0 < x ^ 2 := by positivity
  obtain ⟨A, B⟩ := logs_pos hz hs hu
  have cl1 : Continuous fun p : ℝ × ℝ × ℝ => lam a b p.2.1 := by unfold lam; fun_prop
  have cl2 : Continuous fun p : ℝ × ℝ × ℝ => lam a b p.2.2 := by unfold lam; fun_prop
  have cu : Continuous fun p : ℝ × ℝ × ℝ => p.1 ^ 2 := by fun_prop
  have cQ : Continuous fun p : ℝ × ℝ × ℝ =>
      Qf (lam a b p.2.1) (lam a b p.2.2) (p.1 ^ 2) := by
    unfold Qf; exact Continuous.sqrt (by fun_prop)
  have c2u : ContinuousAt (fun p : ℝ × ℝ × ℝ => log (2 * p.1 ^ 2)) (x, z, s) :=
    ContinuousAt.log (by fun_prop) (by simpa using hx)
  have cA : ContinuousAt (fun p : ℝ × ℝ × ℝ => log (Qf (lam a b p.2.1) (lam a b p.2.2) (p.1 ^ 2)
      + lam a b p.2.2 - lam a b p.2.1 + p.1 ^ 2)) (x, z, s) :=
    ContinuousAt.log (((cQ.add cl2).sub cl1).add cu).continuousAt A.ne'
  have cB : ContinuousAt (fun p : ℝ × ℝ × ℝ => log (Qf (lam a b p.2.1) (lam a b p.2.2) (p.1 ^ 2)
      + lam a b p.2.1 - lam a b p.2.2 + p.1 ^ 2)) (x, z, s) :=
    ContinuousAt.log (((cQ.add cl1).sub cl2).add cu).continuousAt B.ne'
  have cL : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      Lf (lam a b p.2.1) (lam a b p.2.2) (p.1 ^ 2)) (x, z, s) :=
    (((cQ.continuousAt.sub ((cl1.add cl2).continuousAt.mul
        (continuousAt_const.add (continuousAt_const.mul c2u)))).sub cu.continuousAt).div_const 2
      |>.add (cl1.continuousAt.mul cA)).add (cl2.continuousAt.mul cB)
  exact (continuousAt_const.mul continuous_fst.continuousAt).mul
    (cL.add ((((cQ.sub cl1).sub cl2).sub cu).continuousAt.div_const 2))

/-- `G(z,s) = ∫_{-1}^{1} z ∂(x² L(x²))(s + t z) dt`. -/
lemma G_eq_integral {a b z s : ℝ} (hz : 0 < lam a b z) (hs : 0 < lam a b s)
    (h : |z| < |s|) :
    G a b z s = z * ∫ t in (-1 : ℝ)..1, dF a b (s + t * z) z s := by
  have ne : ∀ t ∈ uIcc (-1 : ℝ) 1, s + t * z ≠ 0 := by
    intro t ht h0
    rw [uIcc_of_le (by norm_num)] at ht
    have e : s = -(t * z) := by linarith
    have : |s| ≤ |z| := by
      rw [e, abs_neg, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg z) (abs_le.2 ⟨ht.1, ht.2⟩)
    linarith
  set F := fun x : ℝ => x ^ 2 * Lf (lam a b z) (lam a b s) (x ^ 2) with hF
  have der : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t => F (s + t * z)) (z * dF a b (s + t * z) z s) t := by
    intro t ht
    have x0 := ne t ht
    have hu : 0 < (s + t * z) ^ 2 := by positivity
    have d1 : HasDerivAt F (dF a b (s + t * z) z s) (s + t * z) := by
      have p : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (s + t * z)) (s + t * z) := by
        simpa using hasDerivAt_pow 2 (s + t * z)
      have c := HasDerivAt.comp (s + t * z) (h := fun x : ℝ => x ^ 2) (ExgReq.R4 hz hs hu) p
      have := p.mul c
      refine this.congr_deriv ?_
      unfold dF Qf
      simp only [Function.comp_apply]
      field_simp
    have d2 : HasDerivAt (fun t : ℝ => s + t * z) z t := by
      simpa using ((hasDerivAt_id t).mul_const z).const_add s
    have := d1.comp t d2
    rw [mul_comm] at this
    exact this
  have cont : ContinuousOn (fun t => z * dF a b (s + t * z) z s) (uIcc (-1 : ℝ) 1) := by
    intro t ht
    have h1 := dF_contAt (ne t ht) hz hs.le
    have h2 : ContinuousAt (fun t : ℝ => (s + t * z, z, s)) t := by fun_prop
    exact ((ContinuousAt.comp (f := fun t : ℝ => (s + t * z, z, s)) h1 h2).const_mul
      z).continuousWithinAt
  have key := integral_eq_sub_of_hasDerivAt der cont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at key
  rw [key]
  unfold G
  have e1 : (z - s) ^ 2 = (s + -1 * z) ^ 2 := by ring
  have e2 : (z + s) ^ 2 = (s + 1 * z) ^ 2 := by ring
  rw [e1, e2]

lemma two_dF_zero {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 2)
    (h1 : -a ≤ s) (h2 : s ≤ b) (s0 : s ≠ 0) : 2 * dF a b s 0 s = Res a b s := by
  obtain ⟨m, hm⟩ : ∃ m, m = |s| := ⟨_, rfl⟩
  have m0 : 0 < m := hm ▸ abs_pos.2 s0
  have s2 : s ^ 2 = m ^ 2 := by rw [hm, sq_abs]
  have hb' : b = 2 - a := by linarith
  have l0 : lam a b 0 = a * b := by unfold lam; ring
  have Q : Qf (a * b) (lam a b s) (s ^ 2) = 2 * m := by
    have : (s ^ 2) ^ 2 + (a * b - lam a b s) ^ 2 + 2 * (a * b + lam a b s) * s ^ 2
        = (2 * m) ^ 2 := by
      have := ExgReq.R1 hab 0 s
      rw [l0] at this
      have e : (0 - s) ^ 2 = s ^ 2 := by ring
      rw [e] at this
      linear_combination this + 4 * s2
    unfold Qf
    rw [this, sqrt_sq (by linarith)]
  set c := if 0 < s then b else a with hc
  set d := if 0 < s then a + s else b - s with hd
  have c0 : 0 < c := by rw [hc]; split <;> assumption
  have d0 : 0 < d := by
    rw [hd]; split
    · linarith
    · rename_i h
      have : s < 0 := lt_of_le_of_ne (not_lt.1 h) s0
      linarith
  have A : 2 * m + lam a b s - a * b + s ^ 2 = 2 * c * m := by
    rcases lt_or_gt_of_ne s0 with h | h
    · have : m = -s := by rw [hm, abs_of_neg h]
      rw [hc, if_neg (by linarith), this, hb']; unfold lam; ring
    · have : m = s := by rw [hm, abs_of_pos h]
      rw [hc, if_pos h, this, hb']; unfold lam; ring
  have B : 2 * m + a * b - lam a b s + s ^ 2 = 2 * d * m := by
    rcases lt_or_gt_of_ne s0 with h | h
    · have : m = -s := by rw [hm, abs_of_neg h]
      rw [hd, if_neg (by linarith), this, hb']; unfold lam; ring
    · have : m = s := by rw [hm, abs_of_pos h]
      rw [hd, if_pos h, this, hb']; unfold lam; ring
  have lg : ∀ y : ℝ, 0 < y → log (2 * y * m) = log 2 + log y + log m := by
    intro y y0
    rw [log_mul (by positivity) m0.ne', log_mul (by norm_num) y0.ne']
  have l2 : log (2 * s ^ 2) = log 2 + 2 * log m := by
    rw [s2, log_mul (by norm_num) (by positivity), log_pow]; norm_num
  unfold dF Lf Res
  rw [← hc, ← hd, ← hm, l0]
  change 2 * (2 * s * ((Qf (a * b) (lam a b s) (s ^ 2) - (a * b + lam a b s) * (1 + 2 * log (2 * s ^ 2))
      - s ^ 2) / 2
    + a * b * log (Qf (a * b) (lam a b s) (s ^ 2) + lam a b s - a * b + s ^ 2)
    + lam a b s * log (Qf (a * b) (lam a b s) (s ^ 2) + a * b - lam a b s + s ^ 2)
    + (Qf (a * b) (lam a b s) (s ^ 2) - a * b - lam a b s - s ^ 2) / 2)) = _
  rw [Q, A, B, lg c c0, lg d d0, l2]
  ring

/-- **R5.** The residue at `z = 0`, two-sided. -/
theorem R5 {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 2)
    (h1 : -a < s) (h2 : s < b) (s0 : s ≠ 0) :
    Tendsto (fun z => G a b z s / z) (𝓝[≠] 0) (𝓝 (Res a b s)) := by
  set δ := min (|s| / 2) (min (a / 2) (b / 2)) with hδ
  have δ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have δs : δ ≤ |s| / 2 := min_le_left _ _
  have δa : δ ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have δb : δ ≤ b / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set cz := fun z : ℝ => max (-δ) (min δ z) with hcz
  set ct := fun t : ℝ => max (-1) (min 1 t) with hct
  have czle : ∀ z, |cz z| ≤ δ := fun z =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have ctle : ∀ t, |ct t| ≤ 1 := fun t =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have lz : ∀ z, 0 < lam a b (cz z) := fun z => by
    have := abs_le.1 (czle z)
    exact lam_pos (by linarith [this.1]) (by linarith [this.2])
  have cont : Continuous (Function.uncurry fun z t : ℝ =>
      dF a b (s + ct t * cz z) (cz z) s) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have x0 : s + ct p.2 * cz p.1 ≠ 0 := by
      intro h
      have e : s = -(ct p.2 * cz p.1) := by linarith
      have : |s| ≤ δ := by
        rw [e, abs_neg, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (ctle _)).trans (czle _)
      linarith [abs_pos.2 s0]
    have h2' : ContinuousAt (fun p : ℝ × ℝ => (s + ct p.2 * cz p.1, cz p.1, s)) p := by
      simp only [hcz, hct]; fun_prop
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => (s + ct p.2 * cz p.1, cz p.1, s))
      (dF_contAt x0 (lz p.1) (lam_nonneg h1.le h2.le)) h2'
  have cH := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) cont (-1) 1
  have val : (∫ t in (-1 : ℝ)..1, dF a b (s + ct t * cz 0) (cz 0) s) = Res a b s := by
    have e : cz 0 = 0 := by simp [hcz, δ0.le]
    simp only [e, mul_zero, add_zero]
    rw [intervalIntegral.integral_const, smul_eq_mul, ← two_dF_zero ha hb hab h1.le h2.le s0]
    norm_num
  have lim := (cH.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [val] at lim
  refine lim.congr' ?_
  have near : ∀ᶠ z in 𝓝[≠] (0 : ℝ), z ∈ Ioo (-δ) δ :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) δ0)
  filter_upwards [near, self_mem_nhdsWithin] with z hz z0
  have z0' : z ≠ 0 := z0
  have e : cz z = z := by simp [hcz, hz.1.le, hz.2.le]
  have zs : |z| < |s| := (abs_lt.2 hz).trans_le (by linarith [abs_nonneg s])
  have hl : 0 < lam a b z := e ▸ lz z
  rw [G_eq_integral hl (lam_pos h1 h2) zs, mul_div_cancel_left₀ _ z0']
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  have : ct t = t := by simp [hct, ht.1, ht.2]
  simp only [this, e]

/-- A concrete case with a known answer (also shows the hypotheses of `R5`
can be met): `k = 1`, `s = 1`. -/
theorem R5_instance :
    Tendsto (fun z => G (1 / 2) (3 / 2) z 1 / z) (𝓝[≠] 0) (𝓝 (6 * log (3 / 2) - 2)) := by
  have h := R5 (a := 1 / 2) (b := 3 / 2) (s := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_ne_zero
  have e : Res (1 / 2) (3 / 2) 1 = 6 * log (3 / 2) - 2 := by
    unfold Res lam
    norm_num
    ring
  rwa [e] at h

end E2Res

#print axioms E2Res.G_eq_integral
#print axioms E2Res.R5
#print axioms E2Res.R5_instance