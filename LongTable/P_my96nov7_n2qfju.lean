import LongTable.P_my96ipra_qso394

/-!
Requests R8 (corner form) and R9 (scaling) at the exchange-gradient table.
One- and two-variable analysis of expressions taken from the posts; the
reduction of Qian's multiple integral to them is not checked here.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real
open ExgReq (lam Lf)

noncomputable section

namespace E2Res

/-- `L` rewritten so that the two large logarithms are combined. -/
lemma Lf_alt {l1 l2 u : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) (hu : 0 < u) :
    Lf l1 l2 u = (Qf l1 l2 u - u - (l1 + l2)) / 2
      + (l1 + l2) / 2 * (log (u + l1 + l2 + Qf l1 l2 u) - log (2 * u))
      + (l1 - l2) / 2 * (log (Qf l1 l2 u + l2 - l1 + u) - log (Qf l1 l2 u + l1 - l2 + u)) := by
  obtain ⟨A, B⟩ := logs_pos h1 h2.le hu
  have rad : 0 ≤ u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u := by positivity
  have Q2 : Qf l1 l2 u ^ 2 = u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u := sq_sqrt rad
  have Q0 : 0 ≤ Qf l1 l2 u := sqrt_nonneg _
  have prod : (Qf l1 l2 u + l2 - l1 + u) * (Qf l1 l2 u + l1 - l2 + u)
      = 2 * u * (u + l1 + l2 + Qf l1 l2 u) := by linear_combination Q2
  have s : log (Qf l1 l2 u + l2 - l1 + u) + log (Qf l1 l2 u + l1 - l2 + u)
      = log (2 * u) + log (u + l1 + l2 + Qf l1 l2 u) := by
    rw [← log_mul A.ne' B.ne', prod, log_mul (by positivity) (by positivity)]
  unfold Lf
  change (Qf l1 l2 u - (l1 + l2) * (1 + 2 * log (2 * u)) - u) / 2
    + l1 * log (Qf l1 l2 u + l2 - l1 + u) + l2 * log (Qf l1 l2 u + l1 - l2 + u) = _
  linear_combination ((l1 + l2) / 2) * s

/-- `L(e²c²) + ab log(e²c²) → ab (log(ab) - 1)` with `λ, λ'` at `ep, eq`. -/
lemma corner_L {a b c p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 2) (hc : c ≠ 0) :
    Tendsto (fun e => Lf (lam a b (e * p)) (lam a b (e * q)) ((e * c) ^ 2)
        + a * b * log ((e * c) ^ 2)) (𝓝[>] 0) (𝓝 (a * b * (log (a * b) - 1))) := by
  have hab0 : 0 < a * b := mul_pos ha hb
  have l0 : ∀ r : ℝ, Tendsto (fun e => lam a b (e * r)) (𝓝[>] 0) (𝓝 (a * b)) := by
    intro r
    have : Continuous fun e => lam a b (e * r) := by unfold lam; fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [lam] using h
  have u0 : Tendsto (fun e : ℝ => (e * c) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have cc : Continuous fun e : ℝ => (e * c) ^ 2 := by fun_prop
    have h := (cc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  have Q0 : Tendsto (fun e => Qf (lam a b (e * p)) (lam a b (e * q)) ((e * c) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (((u0.pow 2).add (((l0 p).sub (l0 q)).pow 2)).add
      ((((l0 p).add (l0 q)).const_mul 2).mul u0)).sqrt
    simpa [Qf] using h
  have ee : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have elog : Tendsto (fun e : ℝ => e * log e) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  have pos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ 0 < lam a b (e * p) ∧ 0 < lam a b (e * q) :=
    by
    have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := eventually_mem_nhdsWithin
    exact h1.and (((l0 p).eventually (lt_mem_nhds hab0)).and ((l0 q).eventually (lt_mem_nhds hab0)))
  -- `e log(e²c²) → 0`
  have elu : Tendsto (fun e : ℝ => e * log ((e * c) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := (elog.const_mul 2).add (ee.const_mul (2 * log c))
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with e he
    have e0 : e ≠ 0 := (show 0 < e from he).ne'
    rw [log_pow, log_mul e0 hc]
    push_cast; ring
  set S := fun e => lam a b (e * p) + lam a b (e * q) with hS
  have St : Tendsto S (𝓝[>] 0) (𝓝 (a * b + a * b)) := (l0 p).add (l0 q)
  have lS : Tendsto (fun e => log (S e)) (𝓝[>] 0) (𝓝 (log (a * b + a * b))) :=
    St.log (by positivity)
  set A := fun e => Qf (lam a b (e * p)) (lam a b (e * q)) ((e * c) ^ 2)
    + lam a b (e * q) - lam a b (e * p) + (e * c) ^ 2 with hA
  set B := fun e => Qf (lam a b (e * p)) (lam a b (e * q)) ((e * c) ^ 2)
    + lam a b (e * p) - lam a b (e * q) + (e * c) ^ 2 with hB
  have At : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Q0.add (l0 q)).sub (l0 p)).add u0
  have Bt : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Q0.add (l0 p)).sub (l0 q)).add u0
  -- `e log A → 0` and `e log B → 0`, from `A B ≥ 2 u S`
  have low : Tendsto (fun e => e * (log 2 + log ((e * c) ^ 2) + log (S e))) (𝓝[>] 0) (𝓝 0) := by
    have h := ((ee.mul_const (log 2)).add elu).add (ee.mul lS)
    simp only [zero_mul, add_zero] at h
    exact h.congr fun e => by ring
  have key : ∀ X Y : ℝ → ℝ, Tendsto X (𝓝[>] 0) (𝓝 0) → Tendsto Y (𝓝[>] 0) (𝓝 0) →
      (∀ e, 0 < e → 0 < lam a b (e * p) → 0 < lam a b (e * q) →
        0 < X e ∧ 0 < Y e ∧ 2 * (e * c) ^ 2 * S e ≤ X e * Y e) →
      Tendsto (fun e => e * log (X e)) (𝓝[>] 0) (𝓝 0) := by
    intro X Y Xt Yt h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
    · filter_upwards [pos, Yt.eventually (gt_mem_nhds one_pos)] with e he y1
      obtain ⟨X0, Y0, XY⟩ := h e he.1 he.2.1 he.2.2
      have S0 : 0 < S e := add_pos he.2.1 he.2.2
      have u : 0 < (e * c) ^ 2 := by
        have := mul_ne_zero he.1.ne' hc
        positivity
      have : 2 * (e * c) ^ 2 * S e ≤ X e :=
        XY.trans (mul_le_of_le_one_right X0.le y1.le)
      have l := log_le_log (by positivity) this
      rw [log_mul (by positivity) S0.ne', log_mul two_ne_zero u.ne'] at l
      exact mul_le_mul_of_nonneg_left l he.1.le
    · filter_upwards [pos, Xt.eventually (gt_mem_nhds one_pos)] with e he x1
      obtain ⟨X0, _, _⟩ := h e he.1 he.2.1 he.2.2
      exact mul_nonpos_of_nonneg_of_nonpos he.1.le (log_nonpos X0.le x1.le)
  have AB : ∀ e, 0 < e → 0 < lam a b (e * p) → 0 < lam a b (e * q) →
      0 < A e ∧ 0 < B e ∧ 2 * (e * c) ^ 2 * S e ≤ A e * B e := by
    intro e e0 h1 h2
    have u : 0 < (e * c) ^ 2 := by
      have := mul_ne_zero e0.ne' hc
      positivity
    obtain ⟨x, y⟩ := logs_pos h1 h2.le u
    refine ⟨x, y, ?_⟩
    have rad : 0 ≤ ((e * c) ^ 2) ^ 2 + (lam a b (e * p) - lam a b (e * q)) ^ 2
        + 2 * (lam a b (e * p) + lam a b (e * q)) * (e * c) ^ 2 := by positivity
    have Q2 := sq_sqrt rad
    have Qn : 0 ≤ Qf (lam a b (e * p)) (lam a b (e * q)) ((e * c) ^ 2) := sqrt_nonneg _
    have prod : A e * B e = 2 * (e * c) ^ 2 * ((e * c) ^ 2 + S e
        + Qf (lam a b (e * p)) (lam a b (e * q)) ((e * c) ^ 2)) := by
      simp only [hA, hB, hS, Qf]
      linear_combination Q2
    rw [prod]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have eA := key A B At Bt AB
  have eB := key B A Bt At fun e e0 h1 h2 => by
    obtain ⟨x, y, z⟩ := AB e e0 h1 h2
    exact ⟨y, x, by rwa [mul_comm (B e)]⟩
  -- assemble
  set m := fun e : ℝ => ((b - a) * (p + q) - e * (p ^ 2 + q ^ 2)) / 2 with hm
  set d := fun e : ℝ => (p - q) * ((b - a) - e * (p + q)) / 2 with hd
  have mt : Tendsto m (𝓝[>] 0) (𝓝 (m 0)) :=
    ((by rw [hm]; fun_prop : Continuous m).tendsto 0).mono_left nhdsWithin_le_nhds
  have dt : Tendsto d (𝓝[>] 0) (𝓝 (d 0)) :=
    ((by rw [hd]; fun_prop : Continuous d).tendsto 0).mono_left nhdsWithin_le_nhds
  have T1 := ((Q0.sub u0).sub St).div_const 2
  have T2 := (St.div_const 2).mul ((((u0.add St).add Q0).log
    (by rw [zero_add, add_zero]; positivity)).sub_const (log 2))
  have T3 := mt.mul elu
  have T4 := dt.mul (eA.sub eB)
  have T := ((T1.add T2).sub T3).add T4
  have v : (0 - 0 - (a * b + a * b)) / 2
        + (a * b + a * b) / 2 * (log (0 + (a * b + a * b) + 0) - log 2)
        - m 0 * 0 + d 0 * (0 - 0) = a * b * (log (a * b) - 1) := by
    have : log (a * b + a * b) = log 2 + log (a * b) := by
      rw [← two_mul, log_mul two_ne_zero hab0.ne']
    rw [zero_add, add_zero, this]
    ring
  rw [v] at T
  refine T.congr' ?_
  filter_upwards [pos] with e he
  obtain ⟨e0, h1, h2⟩ := he
  have u : 0 < (e * c) ^ 2 := by
    have := mul_ne_zero e0.ne' hc
    positivity
  have hb' : b = 2 - a := by linarith
  have Sm : S e / 2 - a * b = e * m e := by
    simp only [hS, hm, lam]; rw [hb']; ring
  have dm : (lam a b (e * p) - lam a b (e * q)) / 2 = e * d e := by
    simp only [hd, lam]; ring
  have esum : (e * c) ^ 2 + (lam a b (e * p) + lam a b (e * q))
      = (e * c) ^ 2 + lam a b (e * p) + lam a b (e * q) := by ring
  rw [Lf_alt h1 h2 u, log_mul two_ne_zero u.ne', dm]
  simp only [hA, hB, hS] at Sm ⊢
  rw [esum]
  linear_combination (log ((e * c) ^ 2)) * Sm

/-- **R8.** The corner form of `G`. Only `p ± q ≠ 0` is needed. -/
theorem R8 {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 2)
    (hp : p + q ≠ 0) (hm : p - q ≠ 0) :
    Tendsto (fun e => G a b (e * p) (e * q) / e ^ 2
      - a * b * (4 * (log (a * b) - 1) * p * q
        - (p + q) ^ 2 * log (e ^ 2 * (p + q) ^ 2)
        + (p - q) ^ 2 * log (e ^ 2 * (p - q) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
  have h := ((corner_L (p := p) (q := q) ha hb hab hp).const_mul ((p + q) ^ 2)).sub
    ((corner_L (p := p) (q := q) ha hb hab hm).const_mul ((p - q) ^ 2))
  have h' := h.sub_const (a * b * (log (a * b) - 1) * (4 * p * q))
  have z : (p + q) ^ 2 * (a * b * (log (a * b) - 1)) - (p - q) ^ 2 * (a * b * (log (a * b) - 1))
      - a * b * (log (a * b) - 1) * (4 * p * q) = 0 := by ring
  rw [z] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with e he
  have e0 : e ≠ 0 := (show 0 < e from he).ne'
  unfold G
  have s1 : (e * p + e * q) ^ 2 = (e * (p + q)) ^ 2 := by ring
  have s2 : (e * p - e * q) ^ 2 = (e * (p - q)) ^ 2 := by ring
  have s3 : e ^ 2 * (p + q) ^ 2 = (e * (p + q)) ^ 2 := by ring
  have s4 : e ^ 2 * (p - q) ^ 2 = (e * (p - q)) ^ 2 := by ring
  rw [s1, s2, s3, s4]
  field_simp
  ring

/-! ### R9: scaling -/

def H (z w : ℝ) : ℝ :=
  ((z + w) ^ 2 * log ((z + w) ^ 2) - (z - w) ^ 2 * log ((z - w) ^ 2)) / (z * w) ^ 2

lemma H_scale {e x y : ℝ} (e0 : e ≠ 0) (x0 : x ≠ 0) (y0 : y ≠ 0) :
    H (e * x) (e * y) = (e ^ 2)⁻¹ * (H x y + 8 * log e * (x⁻¹ * y⁻¹)) := by
  have key : ∀ t : ℝ, (e * t) ^ 2 * log ((e * t) ^ 2)
      = e ^ 2 * (t ^ 2 * log (t ^ 2) + 2 * log e * t ^ 2) := by
    intro t
    rcases eq_or_ne t 0 with h | h
    · simp [h]
    · rw [mul_pow, log_mul (pow_ne_zero 2 e0) (pow_ne_zero 2 h), log_pow e]
      push_cast; ring
  unfold H
  rw [← mul_add, ← mul_sub, key, key]
  field_simp
  ring

/-- **R9.** Scaling of the corner integral. -/
theorem R9 {r e : ℝ} (hr : 1 < r) (he : 0 < e) :
    (∫ z in e..r * e, ∫ w in e..r * e, H z w)
      = (∫ z in (1 : ℝ)..r, ∫ w in (1 : ℝ)..r, H z w) + 8 * log e * log r ^ 2 := by
  have r0 : 0 < r := one_pos.trans hr
  have pos : ∀ x ∈ uIcc 1 r, x ≠ 0 := fun x hx => by
    rw [uIcc_of_le hr.le] at hx
    exact (one_pos.trans_le hx.1).ne'
  set cl := fun x : ℝ => max 1 x with hcl
  have cl0 : ∀ x, cl x ≠ 0 := fun x => (one_pos.trans_le (le_max_left _ _)).ne'
  have clx : ∀ x ∈ uIcc 1 r, cl x = x := fun x hx => by
    rw [uIcc_of_le hr.le] at hx
    exact max_eq_right hx.1
  have cH : Continuous (Function.uncurry fun x y => H (cl x) (cl y)) := by
    have c1 : Continuous fun p : ℝ × ℝ => cl p.1 := by simp only [hcl]; fun_prop
    have c2 : Continuous fun p : ℝ × ℝ => cl p.2 := by simp only [hcl]; fun_prop
    exact Continuous.div ((continuous_mul_log.comp ((c1.add c2).pow 2)).sub
      (continuous_mul_log.comp ((c1.sub c2).pow 2))) ((c1.mul c2).pow 2)
      fun p => pow_ne_zero 2 (mul_ne_zero (cl0 _) (cl0 _))
  have iinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 1 r :=
    intervalIntegrable_inv pos continuousOn_id
  have vinv : ∫ x in (1 : ℝ)..r, x⁻¹ = log r := by
    rw [integral_inv_of_pos one_pos r0, div_one]
  have iH : ∀ x ∈ uIcc 1 r, IntervalIntegrable (fun y => H x y) volume 1 r := by
    intro x hx
    have c : Continuous fun y => H (cl x) (cl y) :=
      cH.comp (by fun_prop : Continuous fun y : ℝ => (x, y))
    refine (c.intervalIntegrable _ _).congr fun y hy => ?_
    rw [clx x hx, clx y (uIoc_subset_uIcc hy)]
  have iI : IntervalIntegrable (fun x => ∫ y in (1 : ℝ)..r, H x y) volume 1 r := by
    have c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) cH 1 r
    refine (c.intervalIntegrable _ _).congr fun x hx => ?_
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [clx x (uIoc_subset_uIcc hx), clx y hy]
  have scale : ∀ f : ℝ → ℝ, (∫ z in e..r * e, f z) = e * ∫ x in (1 : ℝ)..r, f (e * x) := by
    intro f
    have := intervalIntegral.mul_integral_comp_mul_left (a := 1) (b := r) (f := f) e
    rw [mul_one, mul_comm e r] at this
    exact this.symm
  have inner : ∀ x ∈ uIcc 1 r, (∫ w in e..r * e, H (e * x) w)
      = e⁻¹ * ((∫ y in (1 : ℝ)..r, H x y) + 8 * log e * log r * x⁻¹) := by
    intro x hx
    have c : (∫ y in (1 : ℝ)..r, H (e * x) (e * y))
        = ∫ y in (1 : ℝ)..r, (e ^ 2)⁻¹ * (H x y + 8 * log e * (x⁻¹ * y⁻¹)) :=
      intervalIntegral.integral_congr fun y hy => H_scale he.ne' (pos x hx) (pos y hy)
    have a : (fun y : ℝ => 8 * log e * (x⁻¹ * y⁻¹)) = fun y => (8 * log e * x⁻¹) * y⁻¹ := by
      funext y; ring
    rw [scale, c, intervalIntegral.integral_const_mul,
      integral_add (iH x hx) (by rw [a]; exact iinv.const_mul _), a,
      intervalIntegral.integral_const_mul, vinv]
    field_simp
  have outer : (∫ x in (1 : ℝ)..r, ∫ w in e..r * e, H (e * x) w)
      = e⁻¹ * ∫ x in (1 : ℝ)..r, ((∫ y in (1 : ℝ)..r, H x y) + 8 * log e * log r * x⁻¹) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr inner
  rw [scale, outer, integral_add iI (iinv.const_mul _), intervalIntegral.integral_const_mul,
    vinv, ← mul_assoc, mul_inv_cancel₀ he.ne', one_mul]
  ring

/-- A concrete case of `R8` (`k = 1`, `p = 1`, `q = 2`); its hypotheses are met. -/
theorem R8_instance :
    Tendsto (fun e => G (1 / 2) (3 / 2) (e * 1) (e * 2) / e ^ 2
      - 1 / 2 * (3 / 2) * (4 * (log (1 / 2 * (3 / 2)) - 1) * 1 * 2
        - (1 + 2) ^ 2 * log (e ^ 2 * (1 + 2) ^ 2)
        + (1 - 2) ^ 2 * log (e ^ 2 * (1 - 2) ^ 2))) (𝓝[>] 0) (𝓝 0) :=
  R8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end E2Res

#print axioms E2Res.R8
#print axioms E2Res.R9
#print axioms E2Res.R8_instance