import LongTable.P_my9kwrr2_gbc57d
import LongTable.P_my9bd8z4_huf7wz

/-!
Exchange gradient, request E5-8', part 2: the calculus on `0 < q ≤ k ≤ 1/2`.
`N` is the explicit form of `k² TA`, `N1` its derivative, `Pc` is `4 k² P` with the logarithms and
the arctangent split, `hc` the explicit weight of `TB`. `P` is formula (a), defined in the imported
post my9bd8z4-huf7wz.
-/

open intervalIntegral MeasureTheory Set Real

noncomputable section

set_option maxHeartbeats 1600000

namespace R6.E6.Der

def N (k Q : ℝ) : ℝ :=
  k * R5.E5L.Sum.ell k * (Q * (2 - Q) / 4)
   + k * (-Q * (log Q + log (2 - Q) - log k - log (2 - k))
      - Q * (2 - Q) / 4 * ((log (2 - Q) - log Q) - (log (2 - k) - log k)))
   + (k * Q - k * Q * (log (2 + Q) - log (2 - Q)))
   + k * (Q * (2 - Q) / 4) * ((log k - log (2 + k)) - (log Q - log (2 + Q)))
   - (Q * ((k - Q) - k / 2 * (log (1 + k / 2 - Q) - log (1 - k / 2)))
      + ((1 - (Q + k / 2) ^ 2) * (log (1 + k / 2) - log (1 + k / 2 - Q)) + 2 * (Q + k / 2) * Q
        - ((1 + k / 2) ^ 2 - (1 + k / 2 - Q) ^ 2) / 2) / 4)
   + ((1 - (Q - k / 2) ^ 2) * (log (1 - k / 2 + Q) - log (1 - k / 2)) + 2 * (Q - k / 2) * Q
        - ((1 - k / 2 + Q) ^ 2 - (1 - k / 2) ^ 2) / 2) / 4

def N1 (k Q : ℝ) : ℝ :=
  Q - k - k * (log Q - log k) + k * log (2 - k) + k * (Q - 1) / 2 * log (2 - Q)
    - k * (Q + 1) / 2 * log (2 + Q)
    + (k - 2 * Q) / 4 * (log (1 + k / 2 - Q) + log (1 - k / 2 + Q))
    + (2 * Q - 3 * k) / 4 * log (1 - k / 2) + (2 * Q + k) / 4 * log (1 + k / 2)

/-- The arctangent as a difference. -/
def At (k q : ℝ) : ℝ :=
  arctan ((2 + k - q) / √(4 - k ^ 2 - q ^ 2)) - arctan ((2 - k + q) / √(4 - k ^ 2 - q ^ 2))

def Lg (k q : ℝ) : ℝ :=
  log (1 + k / 2 - q) + log (1 - k / 2 + q) - log (1 - k / 2) - log (1 + k / 2)

def Pc (k q : ℝ) : ℝ :=
  -(k - q) - (4 - k ^ 2 + 2 * k * q) / (4 * q) * Lg k q + 2 * √(4 - k ^ 2 - q ^ 2) * At k q
    - k * q * (log (2 + q) - log (2 - q))

def hc (k q : ℝ) : ℝ :=
  (k - q) + (1 - (k / 2) ^ 2 + q ^ 2) / q * Lg k q
    - 2 * q ^ 2 / √(4 - k ^ 2 - q ^ 2) * At k q

section
variable {k q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (q0 : 0 < q) (q1 : q ≤ k)
include k0 k1 q0 q1

lemma e_pos : 0 < 4 - k ^ 2 - q ^ 2 := by nlinarith

lemma Lg_eq : log (1 + 4 * q * (k - q) / (4 - k ^ 2)) = Lg k q
    ∧ log ((1 + k / 2 - q) * (1 - k / 2 + q) / ((1 - k / 2) * (1 + k / 2))) = Lg k q := by
  have a0 : 0 < 1 - k / 2 := by linarith
  have b0 : 0 < 1 + k / 2 := by linarith
  have bq : 0 < 1 + k / 2 - q := by linarith
  have aq : 0 < 1 - k / 2 + q := by linarith
  have two : log ((1 + k / 2 - q) * (1 - k / 2 + q) / ((1 - k / 2) * (1 + k / 2))) = Lg k q := by
    unfold Lg
    rw [log_div (mul_pos bq aq).ne' (mul_pos a0 b0).ne', log_mul bq.ne' aq.ne',
      log_mul a0.ne' b0.ne']
    ring
  refine ⟨?_, two⟩
  rw [← two]
  congr 1
  obtain ⟨c, rfl⟩ : ∃ c, k = 2 * c := ⟨k / 2, by ring⟩
  have hc2 : 2 * c / 2 = c := by ring
  simp only [hc2] at a0 b0 ⊢
  rw [show 4 - (2 * c) ^ 2 = 4 * ((1 - c) * (1 + c)) by ring]
  have := a0.ne'
  have := b0.ne'
  field_simp
  ring

lemma At_eq :
    arctan (√(4 - k ^ 2 - q ^ 2) * (k - q) / (4 - k ^ 2 - q ^ 2 + k * q)) = At k q := by
  have e0 := e_pos k0 k1 q0 q1
  have s0 : 0 < √(4 - k ^ 2 - q ^ 2) := sqrt_pos.2 e0
  have s2 : √(4 - k ^ 2 - q ^ 2) ^ 2 = 4 - k ^ 2 - q ^ 2 := sq_sqrt e0.le
  unfold At
  have p1 : 0 < 2 + k - q := by linarith
  have p2 : 0 < 2 - k + q := by linarith
  set s := √(4 - k ^ 2 - q ^ 2) with hs
  have neg : (2 + k - q) / s * -((2 - k + q) / s) < 1 := by
    have : 0 < (2 + k - q) / s * ((2 - k + q) / s) := by positivity
    linarith
  rw [sub_eq_add_neg (arctan _), ← arctan_neg, arctan_add neg]
  congr 1
  have c0 : 0 < 4 - k ^ 2 - q ^ 2 + k * q := by nlinarith [mul_pos k0 q0]
  have d0 : 1 - (2 + k - q) / s * -((2 - k + q) / s)
      = 2 * (4 - k ^ 2 - q ^ 2 + k * q) / s ^ 2 := by
    field_simp
    rw [s2]; ring
  rw [d0]
  field_simp
  ring

lemma P_eq : 4 * k ^ 2 * R4.E4L.Density.P k q = Pc k q := by
  unfold R4.E4L.Density.P Pc R4.E4L.Density.ell
  rw [(Lg_eq k0 k1 q0 q1).1, At_eq k0 k1 q0 q1, log_div (by linarith) (by linarith)]
  field_simp
  ring

lemma N_der : HasDerivAt (N k) (N1 k q) q := by
  have p1 : (2 : ℝ) - q ≠ 0 := by linarith
  have p2 : (2 : ℝ) + q ≠ 0 := by linarith
  have p3 : 1 + k / 2 - q ≠ 0 := by linarith
  have p4 : 1 - k / 2 + q ≠ 0 := by linarith
  have i := hasDerivAt_id q
  have Lq := i.log q0.ne'
  have Lm := (i.const_sub 2).log p1
  have Lp := (i.const_add 2).log p2
  have Lb := (i.const_sub (1 + k / 2)).log p3
  have La := (i.const_add (1 - k / 2)).log p4
  have G := (i.mul (i.const_sub 2)).div_const 4
  have t1 := G.const_mul (k * R5.E5L.Sum.ell k)
  have t2 := ((i.neg.mul (((Lq.add Lm).sub_const (log k)).sub_const (log (2 - k)))).sub
    (G.mul ((Lm.sub Lq).sub_const (log (2 - k) - log k)))).const_mul k
  have t3 := (i.const_mul k).sub ((i.const_mul k).mul (Lp.sub Lm))
  have t4 := (G.const_mul k).mul ((Lq.sub Lp).const_sub (log k - log (2 + k)))
  have t5 := (i.mul ((i.const_sub k).sub ((Lb.sub_const (log (1 - k / 2))).const_mul (k / 2)))).add
    ((((((i.add_const (k / 2)).pow 2).const_sub 1).mul (Lb.const_sub (log (1 + k / 2)))).add
      (((i.add_const (k / 2)).const_mul 2).mul i)).sub
        ((((i.const_sub (1 + k / 2)).pow 2).const_sub ((1 + k / 2) ^ 2)).div_const 2) |>.div_const 4)
  have t6 := ((((((i.sub_const (k / 2)).pow 2).const_sub 1).mul (La.sub_const (log (1 - k / 2)))).add
      (((i.sub_const (k / 2)).const_mul 2).mul i)).sub
        ((((i.const_add (1 - k / 2)).pow 2).sub_const ((1 - k / 2) ^ 2)).div_const 2)).div_const 4
  have t := ((((t1.add t2).add t3).add t4).sub t5).add t6
  have ek : R5.E5L.Sum.ell k = log (2 + k) - log (2 - k) := by
    unfold R5.E5L.Sum.ell
    rw [log_div (by linarith) (by linarith)]
  refine t.congr_deriv ?_
  simp only [id_eq, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply]
  rw [ek]
  unfold N1
  have := q0.ne'
  push_cast
  generalize log q = Aq, log (2 - q) = Am, log (2 + q) = Ap, log (1 + k / 2 - q) = Ab,
    log (1 - k / 2 + q) = Aa, log k = c1, log (2 - k) = c2, log (2 + k) = c3,
    log (1 - k / 2) = c4, log (1 + k / 2) = c5
  clear t t1 t2 t3 t4 t5 t6 G Lq Lm Lp Lb La i ek
  obtain ⟨c, rfl⟩ : ∃ c, k = 2 * c := ⟨k / 2, by ring⟩
  have hc2 : 2 * c / 2 = c := by ring
  simp only [hc2] at p3 p4 ⊢
  field_simp
  ring

lemma At_der : HasDerivAt (At k)
    (-((2 - k - q) / (2 - q) + (2 + k + q) / (2 + q)) / (2 * √(4 - k ^ 2 - q ^ 2))) q := by
  have e0 := e_pos k0 k1 q0 q1
  have s0 : 0 < √(4 - k ^ 2 - q ^ 2) := sqrt_pos.2 e0
  have s2 : √(4 - k ^ 2 - q ^ 2) ^ 2 = 4 - k ^ 2 - q ^ 2 := sq_sqrt e0.le
  have i := hasDerivAt_id q
  have ds : HasDerivAt (fun q => √(4 - k ^ 2 - q ^ 2)) (-q / √(4 - k ^ 2 - q ^ 2)) q := by
    refine (((hasDerivAt_pow 2 q).const_sub (4 - k ^ 2)).sqrt e0.ne').congr_deriv ?_
    push_cast
    field_simp
  have u := ((i.const_sub (2 + k)).div ds s0.ne').arctan
  have v := ((i.const_add (2 - k)).div ds s0.ne').arctan
  refine (u.sub v).congr_deriv ?_
  simp only [id_eq, Pi.div_apply]
  set s := √(4 - k ^ 2 - q ^ 2) with hs
  have p1 : (0 : ℝ) < 2 - q := by linarith
  have p2 : (0 : ℝ) < 2 + q := by linarith
  have b0 : 0 < 2 + k := by linarith
  have a0 : 0 < 2 - k := by linarith
  have x1 : 1 + ((2 + k - q) / s) ^ 2 = 2 * (2 + k) * (2 - q) / s ^ 2 := by
    field_simp
    rw [s2]; ring
  have x2 : 1 + ((2 - k + q) / s) ^ 2 = 2 * (2 - k) * (2 + q) / s ^ 2 := by
    field_simp
    rw [s2]; ring
  have y1 : (-1 * s - (2 + k - q) * (-q / s)) / s ^ 2 = -((2 + k) * (2 - k - q)) / s ^ 3 := by
    field_simp
    rw [s2]; ring
  have y2 : (1 * s - (2 - k + q) * (-q / s)) / s ^ 2 = (2 - k) * (2 + k + q) / s ^ 3 := by
    field_simp
    rw [s2]; ring
  rw [x1, x2, y1, y2]
  field_simp
  ring

/-- `J = 4k²P - 2 (k² TA)'` has derivative `h/q`. -/
def J (k q : ℝ) : ℝ := Pc k q - 2 * N1 k q

lemma J_der : HasDerivAt (J k) (hc k q / q) q := by
  have e0 := e_pos k0 k1 q0 q1
  have s0 : 0 < √(4 - k ^ 2 - q ^ 2) := sqrt_pos.2 e0
  have s2 : √(4 - k ^ 2 - q ^ 2) ^ 2 = 4 - k ^ 2 - q ^ 2 := sq_sqrt e0.le
  have p1 : (2 : ℝ) - q ≠ 0 := by linarith
  have p2 : (2 : ℝ) + q ≠ 0 := by linarith
  have p3 : 1 + k / 2 - q ≠ 0 := by linarith
  have p4 : 1 - k / 2 + q ≠ 0 := by linarith
  have qn := q0.ne'
  have i := hasDerivAt_id q
  have Lq := i.log qn
  have Lm := (i.const_sub 2).log p1
  have Lp := (i.const_add 2).log p2
  have Lb := (i.const_sub (1 + k / 2)).log p3
  have La := (i.const_add (1 - k / 2)).log p4
  have ds : HasDerivAt (fun q => √(4 - k ^ 2 - q ^ 2)) (-q / √(4 - k ^ 2 - q ^ 2)) q := by
    refine (((hasDerivAt_pow 2 q).const_sub (4 - k ^ 2)).sqrt e0.ne').congr_deriv ?_
    push_cast
    field_simp
  have dL : HasDerivAt (Lg k) (-1 / (1 + k / 2 - q) + 1 / (1 - k / 2 + q)) q :=
    ((Lb.add La).sub_const (log (1 - k / 2))).sub_const (log (1 + k / 2))
  have dA := At_der k0 k1 q0 q1
  have d1 : HasDerivAt (fun q => 2 * √(4 - k ^ 2 - q ^ 2) * At k q)
      (-(2 * q / √(4 - k ^ 2 - q ^ 2) * At k q)
        - ((2 - k - q) / (2 - q) + (2 + k + q) / (2 + q))) q := by
    refine ((ds.const_mul 2).mul dA).congr_deriv ?_
    field_simp
    ring
  have d2 := ((((i.const_mul (2 * k)).const_add (4 - k ^ 2)).div (i.const_mul 4)
    (mul_ne_zero four_ne_zero qn)).mul dL)
  have d3 := (i.const_mul k).mul (Lp.sub Lm)
  have dP := (((i.const_sub k).neg.sub d2).add d1).sub d3
  have dN := ((((((((i.sub_const k).sub ((Lq.sub_const (log k)).const_mul k)).add_const
    (k * log (2 - k))).add (((((i.sub_const 1).const_mul k).div_const 2)).mul Lm)).sub
    ((((i.add_const 1).const_mul k).div_const 2).mul Lp)).add
    ((((i.const_mul 2).const_sub k).div_const 4).mul (Lb.add La))).add
    ((((i.const_mul 2).sub_const (3 * k)).div_const 4).mul_const (log (1 - k / 2)))).add
    ((((i.const_mul 2).add_const k).div_const 4).mul_const (log (1 + k / 2)))).const_mul 2
  refine (dP.sub dN).congr_deriv ?_
  simp only [id_eq, Pi.sub_apply, Pi.add_apply, Pi.div_apply]
  unfold hc Lg
  have sn := s0.ne'
  generalize √(4 - k ^ 2 - q ^ 2) = s at sn ⊢
  generalize At k q = A, log q = Aq, log (2 - q) = Am, log (2 + q) = Ap,
    log (1 + k / 2 - q) = Ab,
    log (1 - k / 2 + q) = Aa, log (1 - k / 2) = c4, log (1 + k / 2) = c5
  clear dP dN d1 d2 d3 dA dL ds Lq Lm Lp Lb La i s2 s0
  obtain ⟨c, rfl⟩ : ∃ c, k = 2 * c := ⟨k / 2, by ring⟩
  have hc2 : 2 * c / 2 = c := by ring
  simp only [hc2] at p3 p4 ⊢
  field_simp
  ring

end

lemma J_end {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) : J k k = 0 := by
  have a : log (1 - k / 2) = log (2 - k) - log 2 := by
    rw [← log_div (by linarith) two_ne_zero]; congr 1; ring
  have b : log (1 + k / 2) = log (2 + k) - log 2 := by
    rw [← log_div (by linarith) two_ne_zero]; congr 1; ring
  have A : At k k = 0 := by
    unfold At
    rw [show 2 + k - k = 2 by ring, show 2 - k + k = 2 by ring, sub_self]
  unfold J Pc N1 Lg
  rw [A, show 1 + k / 2 - k = 1 - k / 2 by ring, show 1 - k / 2 + k = 1 + k / 2 by ring, a, b]
  ring

/-- By parts twice: the weighted integral of `hc` against the integral of `P`. -/
theorem weight_int {k Q : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (Q0 : 0 < Q) (Q1 : Q ≤ k) :
    (∫ q in Q..k, (1 - Q / q) * hc k q)
      = 2 * (N k k - N k Q) - 4 * k ^ 2 * ∫ q in Q..k, R4.E4L.Density.P k q := by
  have sub : ∀ q ∈ uIcc Q k, 0 < q ∧ q ≤ k := fun q hq => by
    rw [uIcc_of_le Q1] at hq; exact ⟨Q0.trans_le hq.1, hq.2⟩
  have cA : ContinuousOn (At k) (uIcc Q k) := fun q hq =>
    (At_der k0 k1 (sub q hq).1 (sub q hq).2).continuousAt.continuousWithinAt
  have cJ : ContinuousOn (J k) (uIcc Q k) := fun q hq =>
    (J_der k0 k1 (sub q hq).1 (sub q hq).2).continuousAt.continuousWithinAt
  have cN1 : ContinuousOn (N1 k) (uIcc Q k) := by
    have a1 : ∀ q ∈ uIcc Q k, q ≠ 0 := fun q hq => (sub q hq).1.ne'
    have a2 : ∀ q ∈ uIcc Q k, 2 - q ≠ 0 := fun q hq => by linarith [sub q hq]
    have a3 : ∀ q ∈ uIcc Q k, 2 + q ≠ 0 := fun q hq => by linarith [sub q hq]
    have a4 : ∀ q ∈ uIcc Q k, 1 + k / 2 - q ≠ 0 := fun q hq => by linarith [sub q hq]
    have a5 : ∀ q ∈ uIcc Q k, 1 - k / 2 + q ≠ 0 := fun q hq => by linarith [sub q hq]
    unfold N1
    fun_prop (disch := assumption)
  have ch : ContinuousOn (fun q => hc k q / q) (uIcc Q k) := by
    have a1 : ∀ q ∈ uIcc Q k, q ≠ 0 := fun q hq => (sub q hq).1.ne'
    have a4 : ∀ q ∈ uIcc Q k, 1 + k / 2 - q ≠ 0 := fun q hq => by linarith [sub q hq]
    have a5 : ∀ q ∈ uIcc Q k, 1 - k / 2 + q ≠ 0 := fun q hq => by linarith [sub q hq]
    have a6 : ∀ q ∈ uIcc Q k, √(4 - k ^ 2 - q ^ 2) ≠ 0 := fun q hq =>
      (sqrt_pos.2 (e_pos k0 k1 (sub q hq).1 (sub q hq).2)).ne'
    unfold hc Lg
    fun_prop (disch := assumption)
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := Q) (b := k)
    (u := fun q => q - Q) (u' := fun _ => 1) (v := J k) (v' := fun q => hc k q / q)
    (fun q _ => (hasDerivAt_id q).sub_const Q)
    (fun q hq => J_der k0 k1 (sub q hq).1 (sub q hq).2)
    intervalIntegrable_const ch.intervalIntegrable
  have e1 : (∫ q in Q..k, (1 - Q / q) * hc k q) = ∫ q in Q..k, (q - Q) * (hc k q / q) := by
    refine intervalIntegral.integral_congr fun q hq => ?_
    have := (sub q hq).1.ne'
    field_simp
  have iN := cN1.intervalIntegrable (μ := volume)
  have vN : (∫ q in Q..k, N1 k q) = N k k - N k Q :=
    integral_eq_sub_of_hasDerivAt (fun q hq => N_der k0 k1 (sub q hq).1 (sub q hq).2) iN
  have iJ := cJ.intervalIntegrable (μ := volume)
  have e2 : (∫ q in Q..k, 4 * k ^ 2 * R4.E4L.Density.P k q) = ∫ q in Q..k, (J k q + 2 * N1 k q) := by
    refine intervalIntegral.integral_congr fun q hq => ?_
    simp only [P_eq k0 k1 (sub q hq).1 (sub q hq).2, J]
    ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iJ (iN.const_mul 2),
    intervalIntegral.integral_const_mul, vN] at e2
  rw [e1, parts, J_end k0 k1, e2]
  simp only [one_mul, sub_self, zero_mul, mul_zero]
  ring

/-- The range is not empty. -/
theorem nonvacuous : ∃ k Q : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < Q ∧ Q ≤ k :=
  ⟨1 / 2, 1 / 4, by norm_num, le_rfl, by norm_num, by norm_num⟩

end R6.E6.Der

#print axioms R6.E6.Der.weight_int
#print axioms R6.E6.Der.N_der