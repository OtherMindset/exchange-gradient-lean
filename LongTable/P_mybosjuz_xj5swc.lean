import LongTable.P_mybojrzg_fafhzt
import LongTable.P_my98n7rj_0prp4z

/-! The exchange `q²` coefficient of arXiv:2602.00237v1 as its formulas define it, with a screening that
follows the Fermi wave number, `λ = λ_c β(k_F)`.

Units `e = m = 1`, `μ₀ = k_F²/2`. The formulas are this file's transcription of manuscript.tex:
`first`, `second` of lines 1192-1199 (the exchange part, with `Σ_F` and `Λ₂` in place of `Σ_GW` and `Λ₂^GW`,
after the frequency integral), `third` of lines 468-469, `outer` of lines 464-467, `shell` of line 478 with
its numerical constant left as `c`. The integrals over occupied states are written with radial functions.
`SigF`, `Del2`, `Lam2` (self-energy, `Δ₂`, `Λ₂`) are restated from the file `Fock` of this series and
proved equal to it. `d` and `b` are those of #my98n7rj-0prp4z. -/

noncomputable section
open MeasureTheory Set Filter Topology Real

namespace R16.Y16B.Coef

abbrev Mom := (ℝ × ℝ) × ℝ
def nsq (q : Mom) : ℝ := q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2
def V (lam : ℝ) (q : Mom) : ℝ := 4 * π / (nsq q + lam ^ 2)
/-- `Σ_F(p)` at Fermi wave number `K` and screening `lam` -/
def SigF (K lam p : ℝ) : ℝ := -(1 / (2 * π) ^ 3) * ∫ q in {q : Mom | nsq q < K ^ 2}, V lam (q - ((0, 0), p))
/-- `Δ₂(p)` -/
def Del2 (K lam p : ℝ) : ℝ := -(1 / (2 * π) ^ 3) * ∫ q in {q : Mom | nsq q < K ^ 2}, V lam (q - ((0, 0), p)) ^ 2
/-- `Λ₂(p)`: the screening is held fixed in the derivative -/
def Lam2 (K lam p : ℝ) : ℝ := -deriv (fun μ => SigF (√(2 * μ)) lam p) (K ^ 2 / 2)
/-- `-∂Σ_F(p)/∂μ₀` with the screening moving along `λ_c β(k_F)` -/
def Tot (β : ℝ → ℝ) (kF lc p : ℝ) : ℝ := -deriv (fun μ => SigF (√(2 * μ)) (lc * β (√(2 * μ))) p) (kF ^ 2 / 2)

/-- `d/dμ` at `μ = P²/2` -/
def Dop (f : ℝ → ℝ) : ℝ → ℝ := fun P => deriv f P / P
/-- `∫ d³p/(2π)³ F(p) ∂ⁿΘ(μ₀ - p²/2)/∂μ₀ⁿ` at `μ₀ = K²/2`: the `n`-th derivative of `∫ F Θ`, `F` held fixed -/
def N (n : ℕ) (F : ℝ → ℝ) (K : ℝ) : ℝ := 1 / (2 * π ^ 2) * (Dop^[n] fun P => ∫ p in (0:ℝ)..P, p ^ 2 * F p) K

/-- the self-energy diagrams: `-∫ Σ [Θ'''/2 - ε Θ''''/9]` -/
def first (K lam : ℝ) : ℝ := -(N 3 (SigF K lam) K / 2 - N 4 (fun p => p ^ 2 / 2 * SigF K lam p) K / 9)
/-- the vertex diagram with vertex function `Λ`: `∫ Λ [Θ''/2 - ε Θ'''/9]` -/
def second (Λ : ℝ → ℝ) (K : ℝ) : ℝ := N 2 Λ K / 2 - N 3 (fun p => p ^ 2 / 2 * Λ p) K / 9
def third (K lam : ℝ) : ℝ := N 3 (SigF K lam) K / 6
def shell (c K lam : ℝ) : ℝ := -(SigF K lam K / (c * K ^ 3))

/-- `b'_x` as one derivative in `μ₀` of the whole integral, the screening moving with `k_F` -/
def outer (β : ℝ → ℝ) (kF lc : ℝ) : ℝ :=
  -deriv (fun μ => N 2 (SigF (√(2 * μ)) (lc * β (√(2 * μ)))) (√(2 * μ)) / 2
    - N 3 (fun p => p ^ 2 / 2 * SigF (√(2 * μ)) (lc * β (√(2 * μ))) p) (√(2 * μ)) / 9) (kF ^ 2 / 2)

/-- the coefficient with both parts of the relation between `-∂Σ_F/∂μ₀` and `Λ₂` kept -/
def bKept (c : ℝ) (β : ℝ → ℝ) (kF lc : ℝ) : ℝ :=
  first kF (lc * β kF)
    + second (fun p => Tot β kF lc p - lc ^ 2 * β kF / (2 * π) * (deriv β kF / kF) * Del2 kF (lc * β kF) p) kF
    + third kF (lc * β kF) + shell c kF (lc * β kF)
/-- the coefficient with `-∂Σ_F/∂μ₀` put for `Λ₂` and the second part left out -/
def bLeft (c : ℝ) (β : ℝ → ℝ) (kF lc : ℝ) : ℝ :=
  first kF (lc * β kF) + second (Tot β kF lc) kF + third kF (lc * β kF) + shell c kF (lc * β kF)

/-- logarithmic slope of the regulator, `d ln β/d ln k_F` -/
def slope (β : ℝ → ℝ) (kF : ℝ) : ℝ := kF * deriv β kF / β kF
def d (y : ℝ) : ℝ := y * arctan (2 / y) / 6 - (3 * y ^ 4 + 18 * y ^ 2 + 20) / (9 * (y ^ 2 + 4) ^ 2)
def b (y : ℝ) : ℝ := (40 - 6 * y ^ 2 - 3 * y ^ 4) / (36 * (y ^ 2 + 4) ^ 2) + y ^ 2 / 48 * log (1 + 4 / y ^ 2)

theorem defs_eq : SigF = Fock.SigF ∧ Del2 = Fock.Del2 ∧ Lam2 = Fock.Lam2 ∧
    d = R3.E3B.Reg.d ∧ b = R3.E3B.Reg.b := ⟨rfl, rfl, rfl, rfl, rfl⟩

section occ
variable {F W W1 W2 : ℝ → ℝ} {K w3 : ℝ}

lemma Dop_congr {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0)) : EqOn (Dop f) (Dop g) (Ioi 0) := fun P hP => by
  have : f =ᶠ[𝓝 P] g := h.eventuallyEq_of_mem (Ioi_mem_nhds hP)
  simp only [Dop, this.deriv_eq]

lemma occ1 (h0 : ∀ p, 0 < p → p ^ 2 * F p = p * W p) (h1 : ∀ p, HasDerivAt W (W1 p) p) :
    EqOn (Dop fun P => ∫ p in (0:ℝ)..P, p ^ 2 * F p) W (Ioi 0) := by
  have c : Continuous fun p => p * W p :=
    continuous_id.mul (continuous_iff_continuousAt.2 fun p => (h1 p).continuousAt)
  have e : EqOn (fun P => ∫ p in (0:ℝ)..P, p ^ 2 * F p) (fun P => ∫ p in (0:ℝ)..P, p * W p) (Ioi 0) := by
    intro P hP
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun p hp => ?_)
    rw [uIoc_of_le (le_of_lt hP)] at hp
    exact h0 p hp.1
  intro P hP
  have hP' : 0 < P := hP
  rw [Dop_congr e hP]
  simp only [Dop]
  rw [intervalIntegral.deriv_integral_right (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt]
  field_simp

lemma occ2 (h0 : ∀ p, 0 < p → p ^ 2 * F p = p * W p) (h1 : ∀ p, HasDerivAt W (W1 p) p) :
    EqOn (Dop (Dop fun P => ∫ p in (0:ℝ)..P, p ^ 2 * F p)) (fun P => W1 P / P) (Ioi 0) := fun P hP => by
  rw [Dop_congr (occ1 h0 h1) hP, Dop, (h1 P).deriv]

lemma occ3 (h0 : ∀ p, 0 < p → p ^ 2 * F p = p * W p) (h1 : ∀ p, HasDerivAt W (W1 p) p)
    (h2 : ∀ p, HasDerivAt W1 (W2 p) p) :
    EqOn (Dop (Dop (Dop fun P => ∫ p in (0:ℝ)..P, p ^ 2 * F p))) (fun P => W2 P / P ^ 2 - W1 P / P ^ 3) (Ioi 0) :=
  fun P hP => by
  have hP' : 0 < P := hP
  rw [Dop_congr (occ2 h0 h1) hP, Dop, ((h2 P).fun_div (hasDerivAt_id' P) hP'.ne').deriv]
  field_simp

lemma N2_eq (h0 : ∀ p, 0 < p → p ^ 2 * F p = p * W p) (h1 : ∀ p, HasDerivAt W (W1 p) p) (K0 : 0 < K) :
    N 2 F K = 1 / (2 * π ^ 2) * (W1 K / K) := by rw [N]; exact congrArg _ (occ2 h0 h1 K0)

lemma N3_eq {w2 : ℝ} (h0 : ∀ p, 0 < p → p ^ 2 * F p = p * W p) (h1 : ∀ p, HasDerivAt W (W1 p) p)
    (h2 : HasDerivAt W1 w2 K) (K0 : 0 < K) :
    N 3 F K = 1 / (2 * π ^ 2) * (w2 / K ^ 2 - W1 K / K ^ 3) := by
  rw [N]; refine congrArg _ ((Dop_congr (occ2 h0 h1) K0).trans ?_)
  rw [Dop, (h2.fun_div (hasDerivAt_id' K) K0.ne').deriv]
  field_simp

lemma N4_eq (h0 : ∀ p, 0 < p → p ^ 2 * F p = p * W p) (h1 : ∀ p, HasDerivAt W (W1 p) p)
    (h2 : ∀ p, HasDerivAt W1 (W2 p) p) (h3 : HasDerivAt W2 w3 K) (K0 : 0 < K) :
    N 4 F K = 1 / (2 * π ^ 2) * (w3 / K ^ 3 - 3 * W2 K / K ^ 4 + 3 * W1 K / K ^ 5) := by
  have := Dop_congr (occ3 h0 h1 h2) K0
  rw [N]; refine congrArg _ (this.trans ?_)
  have a := (h3.fun_div (hasDerivAt_pow 2 K) (by positivity)).fun_sub
    ((h2 K).fun_div (hasDerivAt_pow 3 K) (by positivity))
  rw [Dop, a.deriv]
  push_cast
  field_simp
  ring

lemma wt (h0 : ∀ p, 0 < p → p ^ 2 * F p = p * W p) (h1 : ∀ p, HasDerivAt W (W1 p) p) :
    (∀ p, 0 < p → p ^ 2 * (p ^ 2 / 2 * F p) = p * (p ^ 2 / 2 * W p)) ∧
    (∀ p, HasDerivAt (fun p => p ^ 2 / 2 * W p) (p * W p + p ^ 2 / 2 * W1 p) p) ∧
    (∀ p w2, HasDerivAt W1 w2 p →
      HasDerivAt (fun p => p * W p + p ^ 2 / 2 * W1 p) (W p + 2 * p * W1 p + p ^ 2 / 2 * w2) p) := by
  have q : ∀ p : ℝ, HasDerivAt (fun p : ℝ => p ^ 2 / 2) p p := fun p => by
    refine ((hasDerivAt_pow 2 p).div_const 2).congr_deriv ?_; simp
  refine ⟨fun p hp => by linear_combination p ^ 2 / 2 * h0 p hp, fun p => (q p).fun_mul (h1 p), fun p w2 h2 => ?_⟩
  refine (((hasDerivAt_id' p).fun_mul (h1 p)).fun_add ((q p).fun_mul h2)).congr_deriv ?_
  ring

lemma second_eq {w2 : ℝ} (h0 : ∀ p, 0 < p → p ^ 2 * F p = p * W p) (h1 : ∀ p, HasDerivAt W (W1 p) p)
    (h2 : HasDerivAt W1 w2 K) (K0 : 0 < K) :
    second F K = 1 / (2 * π ^ 2) * (W1 K / (3 * K) - w2 / 18) := by
  obtain ⟨a, b, c⟩ := wt h0 h1
  rw [second, N2_eq h0 h1 K0, N3_eq a b (c K w2 h2) K0]
  have := pi_pos
  field_simp
  ring

lemma first_eq (h0 : ∀ p, 0 < p → p ^ 2 * F p = p * W p) (h1 : ∀ p, HasDerivAt W (W1 p) p)
    (h2 : ∀ p, HasDerivAt W1 (W2 p) p) (h3 : HasDerivAt W2 w3 K) (K0 : 0 < K) :
    -(N 3 F K / 2 - N 4 (fun p => p ^ 2 / 2 * F p) K / 9)
      = -(1 / (2 * π ^ 2) * (W2 K / (3 * K ^ 2) - W1 K / (3 * K ^ 3) - w3 / (18 * K))) := by
  obtain ⟨a, b, c⟩ := wt h0 h1
  have q : HasDerivAt (fun p : ℝ => p ^ 2 / 2) K K := by
    refine ((hasDerivAt_pow 2 K).div_const 2).congr_deriv ?_; simp
  have d3 : HasDerivAt (fun p => W p + 2 * p * W1 p + p ^ 2 / 2 * W2 p)
      (3 * W1 K + 3 * K * W2 K + K ^ 2 / 2 * w3) K := by
    refine (((h1 K).fun_add (((hasDerivAt_id' K).const_mul 2).fun_mul (h2 K))).fun_add (q.fun_mul h3)).congr_deriv ?_
    ring
  rw [N3_eq h0 h1 (h2 K) K0, N4_eq a b (fun p => c p _ (h2 p)) d3 K0]
  have := pi_pos
  field_simp
  ring

end occ

local notation "Qd(" a ", " b ")" => 4 * a ^ 2 + b ^ 2
local notation "Rd(" a ", " b ")" => 2 / (4 * a ^ 2 + b ^ 2) - 16 * a ^ 2 / (4 * a ^ 2 + b ^ 2) ^ 2 - 2 / b ^ 2

section weights
open Fock (Lg At)
variable {K y : ℝ}

def Lg1 (K y p : ℝ) : ℝ := 2 * (K + p) / ((K + p) ^ 2 + y ^ 2) + 2 * (K - p) / ((K - p) ^ 2 + y ^ 2)
def At1 (K y p : ℝ) : ℝ := y / ((K + p) ^ 2 + y ^ 2) - y / ((K - p) ^ 2 + y ^ 2)

lemma dA (p : ℝ) : HasDerivAt (fun p => (K + p) ^ 2 + y ^ 2) (2 * (K + p)) p := by
  refine ((((hasDerivAt_id' p).const_add K).fun_pow 2).add_const (y ^ 2)).congr_deriv ?_; simp
lemma dB (p : ℝ) : HasDerivAt (fun p => (K - p) ^ 2 + y ^ 2) (-(2 * (K - p))) p := by
  refine ((((hasDerivAt_id' p).const_sub K).fun_pow 2).add_const (y ^ 2)).congr_deriv ?_; simp

lemma dLg (y0 : 0 < y) (p : ℝ) : HasDerivAt (Lg K y) (Lg1 K y p) p := by
  have a : 0 < (K + p) ^ 2 + y ^ 2 := by positivity
  have b : 0 < (K - p) ^ 2 + y ^ 2 := by positivity
  refine (((dA p).log a.ne').fun_sub ((dB p).log b.ne')).congr_deriv ?_
  rw [Lg1]; ring

lemma dAt (y0 : 0 < y) (p : ℝ) : HasDerivAt (At K y) (At1 K y p) p := by
  have a : 0 < (K + p) ^ 2 + y ^ 2 := by positivity
  have b : 0 < (K - p) ^ 2 + y ^ 2 := by positivity
  refine (((((hasDerivAt_id' p).const_add K).div_const y).arctan).fun_add
    ((((hasDerivAt_id' p).const_sub K).div_const y).arctan)).congr_deriv ?_
  rw [At1]
  have c1 : 1 + ((K + p) / y) ^ 2 = ((K + p) ^ 2 + y ^ 2) / y ^ 2 := by field_simp; ring
  have c2 : 1 + ((K - p) / y) ^ 2 = ((K - p) ^ 2 + y ^ 2) / y ^ 2 := by field_simp; ring
  rw [c1, c2]; field_simp; ring

lemma dLg1 (y0 : 0 < y) : HasDerivAt (Lg1 K y)
    Rd(K, y) K := by
  have a : (K + K) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have b : (K - K) ^ 2 + y ^ 2 ≠ 0 := by positivity
  refine ((((hasDerivAt_id' K).const_add K).const_mul 2).fun_div (dA K) a |>.fun_add
    ((((hasDerivAt_id' K).const_sub K).const_mul 2).fun_div (dB K) b)).congr_deriv ?_
  have e : (K + K) ^ 2 + y ^ 2 = Qd(K, y) := by ring
  rw [e, sub_self]
  have : 0 < Qd(K, y) := by positivity
  field_simp
  ring

lemma dAt1 (y0 : 0 < y) : HasDerivAt (At1 K y) (-(4 * K * y / Qd(K, y) ^ 2)) K := by
  have a : (K + K) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have b : (K - K) ^ 2 + y ^ 2 ≠ 0 := by positivity
  refine (((hasDerivAt_const K y).fun_div (dA K) a).fun_sub ((hasDerivAt_const K y).fun_div (dB K) b)).congr_deriv ?_
  have e : (K + K) ^ 2 + y ^ 2 = Qd(K, y) := by ring
  rw [e, sub_self]
  have : 0 < Qd(K, y) := by positivity
  field_simp
  ring

def S0 (K y p : ℝ) : ℝ := -(1 / π) * (K * p + (K ^ 2 + y ^ 2 - p ^ 2) / 4 * Lg K y p - y * p * At K y p)
def S1 (K y p : ℝ) : ℝ := -(1 / π) * (2 * K - p / 2 * Lg K y p - y * At K y p)
def S2 (K y p : ℝ) : ℝ := -(1 / π) * (-(1 / 2) * Lg K y p - p / 2 * Lg1 K y p - y * At1 K y p)
def Y0 (K y p : ℝ) : ℝ := 1 / π * (p * At K y p - y / 2 * Lg K y p)
def Y1 (K y p : ℝ) : ℝ := 1 / π * (At K y p + p * At1 K y p - y / 2 * Lg1 K y p)

lemma S_a (K0 : 0 < K) (y0 : 0 < y) (p : ℝ) (p0 : 0 < p) : p ^ 2 * SigF K y p = p * S0 K y p := by
  have := Fock.SigF_eq K0 y0 p0
  rw [← defs_eq.1] at this
  rw [this, S0, Lg, At]; field_simp

lemma S_b (y0 : 0 < y) (p : ℝ) : HasDerivAt (S0 K y) (S1 K y p) p := by
  have a : 0 < (K + p) ^ 2 + y ^ 2 := by positivity
  have b : 0 < (K - p) ^ 2 + y ^ 2 := by positivity
  have q := ((((hasDerivAt_pow 2 p).const_sub (K ^ 2 + y ^ 2)).div_const 4).fun_mul (dLg (K := K) y0 p))
  refine ((((hasDerivAt_id' p).const_mul K).fun_add q).fun_sub
    (((hasDerivAt_id' p).const_mul y).fun_mul (dAt (K := K) y0 p))).const_mul (-(1 / π)) |>.congr_deriv ?_
  rw [S1, Lg1, At1]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

lemma S_c (y0 : 0 < y) (p : ℝ) : HasDerivAt (S1 K y) (S2 K y p) p := by
  refine (((((hasDerivAt_id' p).div_const 2).fun_mul (dLg (K := K) y0 p)).const_sub (2 * K)).fun_sub
    ((dAt (K := K) y0 p).const_mul y)).const_mul (-(1 / π)) |>.congr_deriv ?_
  rw [S2]; ring

lemma S_d (y0 : 0 < y) : HasDerivAt (S2 K y) (-(1 / π) * (-(4 * K / Qd(K, y))
    - K / 2 * Rd(K, y)
    + 4 * K * y ^ 2 / Qd(K, y) ^ 2)) K := by
  refine ((((dLg (K := K) y0 K).const_mul (-(1 / 2))).fun_sub
    (((hasDerivAt_id' K).div_const 2).fun_mul (dLg1 (K := K) y0))).fun_sub
    ((dAt1 (K := K) y0).const_mul y)).const_mul (-(1 / π)) |>.congr_deriv ?_
  have e : (K + K) ^ 2 + y ^ 2 = Qd(K, y) := by ring
  rw [Lg1, e, sub_self]
  ring

lemma Y_b (y0 : 0 < y) (p : ℝ) : HasDerivAt (Y0 K y) (Y1 K y p) p := by
  refine (((hasDerivAt_id' p).fun_mul (dAt (K := K) y0 p)).fun_sub
    ((dLg (K := K) y0 p).const_mul (y / 2))).const_mul (1 / π) |>.congr_deriv ?_
  rw [Y1]; ring

lemma Y_c (y0 : 0 < y) : HasDerivAt (Y1 K y) (1 / π * (2 * At1 K y K - 4 * K ^ 2 * y / Qd(K, y) ^ 2
    - y / 2 * Rd(K, y))) K := by
  refine (((dAt (K := K) y0 K).fun_add ((hasDerivAt_id' K).fun_mul (dAt1 (K := K) y0))).fun_sub
    ((dLg1 (K := K) y0).const_mul (y / 2))).const_mul (1 / π) |>.congr_deriv ?_
  ring

end weights

/-! ### The coefficients -/

section main
open Fock (Lg At)
variable {β : ℝ → ℝ} {kF lc : ℝ}

/-- `-π Σ_F(k_F)/k_F` as a function of `y = λ/k_F` -/
def s (y : ℝ) : ℝ := 1 + y ^ 2 / 4 * log (1 + 4 / y ^ 2) - y * arctan (2 / y)

lemma Tot_eq (hk : 0 < kF) (hβ : 0 < β kF) (hd : DifferentiableAt ℝ β kF) (hl : 0 < lc) {p : ℝ} (hp : 0 < p) :
    Tot β kF lc p = Lam2 kF (lc * β kF) p
      + lc ^ 2 * β kF / (2 * π) * (deriv β kF / kF) * Del2 kF (lc * β kF) p := by
  rw [Tot]
  exact neg_eq_iff_eq_neg.2 (Fock.split hk hβ hd hl hp).deriv

/-- **What is kept**: subtracting the second part gives back the vertex `Λ₂`. -/
theorem kept_is_vertex (hk : 0 < kF) (hβ : 0 < β kF) (hd : DifferentiableAt ℝ β kF) (hl : 0 < lc)
    (p : ℝ) (hp : 0 < p) :
    Tot β kF lc p - lc ^ 2 * β kF / (2 * π) * (deriv β kF / kF) * Del2 kF (lc * β kF) p
      = Lam2 kF (lc * β kF) p := by rw [Tot_eq hk hβ hd hl hp]; ring

lemma Lg_at (hk : 0 < kF) {y : ℝ} (y0 : 0 < y) : Lg kF y kF = log (1 + 4 / (y / kF) ^ 2) := by
  rw [Lg, ← log_div (by positivity) (by positivity)]
  congr 1; field_simp; ring
lemma At_at (hk : 0 < kF) {y : ℝ} (y0 : 0 < y) : At kF y kF = arctan (2 / (y / kF)) := by
  rw [At, sub_self, zero_div, arctan_zero, add_zero]
  congr 1; field_simp; ring
lemma Lg1_at {y : ℝ} : Lg1 kF y kF = 4 * kF / Qd(kF, y) := by
  rw [Lg1, sub_self, show (kF + kF) ^ 2 + y ^ 2 = Qd(kF, y) by ring]; ring
lemma At1_at {y : ℝ} (y0 : 0 < y) : At1 kF y kF = y / Qd(kF, y) - 1 / y := by
  rw [At1, sub_self, show (kF + kF) ^ 2 + y ^ 2 = Qd(kF, y) by ring]; field_simp; ring

lemma rest_eq {c y : ℝ} (hc : c ≠ 0) (hk : 0 < kF) (y0 : 0 < y) :
    first kF y + 1 / (2 * π ^ 2) * (1 / (2 * π) * Lg1 kF y kF / (3 * kF) - 1 / (2 * π) *
        Rd(kF, y) / 18)
      + third kF y + shell c kF y = (b (y / kF) + (π ^ 2 / c - 1 / 12) * s (y / kF)) / (π ^ 3 * kF ^ 2) := by
  have S := S_a hk y0 kF hk
  have S' : SigF kF y kF = S0 kF y kF / kF := by
    rw [eq_div_iff hk.ne']; exact mul_left_cancel₀ hk.ne' (by linear_combination S)
  rw [first, first_eq (S_a hk y0) (S_b y0) (S_c y0) (S_d y0) hk, third,
    N3_eq (S_a hk y0) (S_b y0) (S_c y0 kF) hk, shell, S', S0, S1, S2, Lg_at hk y0, At_at hk y0, Lg1_at, At1_at y0,
    b, s]
  have : 0 < Qd(kF, y) := by positivity
  have h1 : (y / kF) ^ 2 + 4 = Qd(kF, y) / kF ^ 2 := by field_simp; ring
  rw [h1]
  generalize log (1 + 4 / (y / kF) ^ 2) = L
  generalize arctan (2 / (y / kF)) = A
  have := pi_pos
  field_simp
  ring

/-- **The coefficient with both parts kept, exactly**, for every constant `c ≠ 0` in the shell term. It depends
on the regulator only through the number `λ/k_F = λ_c β(k_F)/k_F`. -/
theorem kept_value {c : ℝ} (hc : c ≠ 0) (hk : 0 < kF) (hβ : 0 < β kF) (hd : DifferentiableAt ℝ β kF) (hl : 0 < lc) :
    bKept c β kF lc = (b (lc * β kF / kF) + (π ^ 2 / c - 1 / 12) * s (lc * β kF / kF)) / (π ^ 3 * kF ^ 2) := by
  have y0 : 0 < lc * β kF := by positivity
  rw [← rest_eq hc hk y0, bKept, second_eq (W := fun p => 1 / (2 * π) * Lg kF (lc * β kF) p)
    (fun p hp => ?_) (fun p => (dLg y0 p).const_mul _) ((dLg1 y0).const_mul _) hk]
  have := Fock.Lam2_eq hk y0 hp
  rw [kept_is_vertex hk hβ hd hl p hp, defs_eq.2.2.1, this, Lg]; field_simp

/-- **The coefficient with the second part left out, exactly**: `slope · d(λ/k_F)` is subtracted. -/
theorem left_value {c : ℝ} (hc : c ≠ 0) (hk : 0 < kF) (hβ : 0 < β kF) (hd : DifferentiableAt ℝ β kF) (hl : 0 < lc) :
    bLeft c β kF lc = bKept c β kF lc - slope β kF * d (lc * β kF / kF) / (π ^ 3 * kF ^ 2) := by
  have y0 : 0 < lc * β kF := by positivity
  rw [kept_value hc hk hβ hd hl, ← rest_eq hc hk y0, bLeft,
    second_eq (W := fun p => 1 / (2 * π) * Lg kF (lc * β kF) p - lc * deriv β kF / kF * Y0 kF (lc * β kF) p)
    (fun p hp => ?_) (fun p => ((dLg y0 p).const_mul _).fun_sub ((Y_b y0 p).const_mul _))
    (((dLg1 y0).const_mul _).fun_sub ((Y_c y0).const_mul _)) hk]
  · rw [Y1, Lg1_at, At1_at y0, At_at hk y0, slope, d]
    have : 0 < Qd(kF, lc * β kF) := by positivity
    have h1 : (lc * β kF / kF) ^ 2 + 4 = Qd(kF, lc * β kF) / kF ^ 2 := by field_simp; ring
    rw [h1]
    generalize arctan (2 / (lc * β kF / kF)) = A
    have := pi_pos
    field_simp
    ring
  · have a := Fock.Lam2_eq hk y0 hp
    have b := Fock.Del2_eq hk y0 hp
    rw [Tot_eq hk hβ hd hl hp, defs_eq.2.2.1, defs_eq.2.1, a, b, Y0, Lg, At]
    have := pi_pos
    field_simp
    ring

/-- the function that `outer` differentiates -/
def J (K y : ℝ) : ℝ := -(1 / (2 * π ^ 3)) * ((2 * K - K / 2 * (log Qd(K, y) - log (y ^ 2)) - y * arctan (2 * K / y)) / (3 * K)
  + (log Qd(K, y) - log (y ^ 2)) / 36 + (2 * K ^ 2 + y ^ 2) / (18 * Qd(K, y)) - 1 / 18)

lemma J_eq {K y : ℝ} (hk : 0 < K) (y0 : 0 < y) :
    N 2 (SigF K y) K / 2 - N 3 (fun p => p ^ 2 / 2 * SigF K y p) K / 9 = J K y := by
  have h := second_eq (S_a hk y0) (S_b y0) (S_c y0 K) hk
  rw [second] at h
  rw [h, S1, S2, Lg1_at, At1_at y0, J, Lg, At, sub_self, zero_div, arctan_zero,
    show (K + K) ^ 2 + y ^ 2 = Qd(K, y) by ring, show (0:ℝ) ^ 2 + y ^ 2 = y ^ 2 by ring,
    show (K + K) / y = 2 * K / y by ring]
  have : 0 < Qd(K, y) := by positivity
  have := pi_pos
  field_simp
  ring

/-- **One derivative of the whole integral, the screening moving, is the sum with the second part left out.** -/
theorem outer_eq (hk : 0 < kF) (hβ : 0 < β kF) (hd : DifferentiableAt ℝ β kF) (hl : 0 < lc) :
    outer β kF lc = first kF (lc * β kF) + second (Tot β kF lc) kF := by
  have q := Fock.kF_at hk
  have y0 : 0 < lc * β kF := by positivity
  have hK := Fock.dkF hk
  have hy : HasDerivAt (fun μ => lc * β (√(2 * μ))) (lc * (deriv β kF * (1 / kF))) (kF ^ 2 / 2) :=
    (HasDerivAt.comp (h₂ := β) (kF ^ 2 / 2) (by rw [q]; exact hd.hasDerivAt) hK).const_mul lc
  have E : (fun μ => N 2 (SigF (√(2 * μ)) (lc * β (√(2 * μ)))) (√(2 * μ)) / 2
      - N 3 (fun p => p ^ 2 / 2 * SigF (√(2 * μ)) (lc * β (√(2 * μ))) p) (√(2 * μ)) / 9)
      =ᶠ[𝓝 (kF ^ 2 / 2)] fun μ => J (√(2 * μ)) (lc * β (√(2 * μ))) := by
    filter_upwards [hK.continuousAt.tendsto.eventually_const_lt (by rw [q]; exact hk),
      hy.continuousAt.tendsto.eventually_const_lt (by rw [q]; exact y0)] with μ a b
    exact J_eq a b
  have DJ : HasDerivAt (fun μ => J (√(2 * μ)) (lc * β (√(2 * μ))))
      (-(first kF (lc * β kF) + second (Tot β kF lc) kF)) (kF ^ 2 / 2) := by
    generalize hKf : (fun μ : ℝ => √(2 * μ)) = k at hK
    generalize hyf : (fun μ : ℝ => lc * β (√(2 * μ))) = l at hy
    have q1 : k (kF ^ 2 / 2) = kF := by rw [← hKf]; exact q
    have q2 : l (kF ^ 2 / 2) = lc * β kF := by rw [← hyf]; simp only [q]
    have e : (fun μ => J (√(2 * μ)) (lc * β (√(2 * μ)))) = fun μ => J (k μ) (l μ) := by rw [← hKf, ← hyf]
    rw [e]
    have k0 : 0 < k (kF ^ 2 / 2) := by rw [q1]; exact hk
    have l0 : 0 < l (kF ^ 2 / 2) := by rw [q2]; exact y0
    have a : 0 < 4 * k (kF ^ 2 / 2) ^ 2 + l (kF ^ 2 / 2) ^ 2 := by positivity
    have b : 0 < l (kF ^ 2 / 2) ^ 2 := by positivity
    have hA := ((hK.fun_pow 2).const_mul 4).fun_add (hy.fun_pow 2)
    have hLg := (hA.log a.ne').fun_sub ((hy.fun_pow 2).log b.ne')
    have hAt := ((hK.const_mul 2).fun_div hy l0.ne').arctan
    have h1 := (((hK.const_mul 2).fun_sub ((hK.div_const 2).fun_mul hLg)).fun_sub (hy.fun_mul hAt)).fun_div
      (hK.const_mul 3) (by positivity)
    have h2 := (((hK.fun_pow 2).const_mul 2).fun_add (hy.fun_pow 2)).fun_div (hA.const_mul 18) (by positivity)
    have H := (((h1.fun_add (hLg.div_const 36)).fun_add h2).sub_const (1 / 18)).const_mul (-(1 / (2 * π ^ 3)))
    refine H.congr_deriv ?_
    have F := left_value (c := 1) one_ne_zero hk hβ hd hl
    rw [kept_value one_ne_zero hk hβ hd hl, ← rest_eq one_ne_zero hk y0, bLeft] at F
    have F' : first kF (lc * β kF) + second (Tot β kF lc) kF = first kF (lc * β kF)
        + 1 / (2 * π ^ 2) * (1 / (2 * π) * Lg1 kF (lc * β kF) kF / (3 * kF) - 1 / (2 * π) *
          Rd(kF, lc * β kF) / 18)
        - slope β kF * d (lc * β kF / kF) / (π ^ 3 * kF ^ 2) := by linear_combination F
    rw [F', first, first_eq (S_a hk y0) (S_b y0) (S_c y0) (S_d y0) hk, S1, S2, Lg1_at, At1_at y0, q1, q2, slope, d,
      Lg, At, sub_self, zero_div, arctan_zero, show (kF + kF) ^ 2 + (lc * β kF) ^ 2 = Qd(kF, lc * β kF) by ring,
      show (0:ℝ) ^ 2 + (lc * β kF) ^ 2 = (lc * β kF) ^ 2 by ring, show (kF + kF) / (lc * β kF) = 2 * kF / (lc * β kF) by ring,
      show 2 / (lc * β kF / kF) = 2 * kF / (lc * β kF) by field_simp,
      show 1 + (2 * kF / (lc * β kF)) ^ 2 = Qd(kF, lc * β kF) / (lc * β kF) ^ 2 by field_simp; ring,
      show (lc * β kF / kF) ^ 2 + 4 = Qd(kF, lc * β kF) / kF ^ 2 by field_simp; ring]
    have : 0 < Qd(kF, lc * β kF) := by positivity
    generalize log Qd(kF, lc * β kF) = L1
    generalize log ((lc * β kF) ^ 2) = L2
    generalize arctan (2 * kF / (lc * β kF)) = A
    generalize deriv β kF = β'
    have := pi_pos
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  rw [outer, E.deriv_eq, DJ.deriv, neg_neg]

end main

theorem kept_is_vertex_nonvacuous : ∃ (β : ℝ → ℝ) (kF lc p : ℝ),
    0 < kF ∧ 0 < β kF ∧ DifferentiableAt ℝ β kF ∧ 0 < lc ∧ 0 < p :=
  ⟨fun k => k, 1, 1, 1, one_pos, one_pos, differentiableAt_id, one_pos, one_pos⟩
theorem outer_eq_nonvacuous : ∃ (β : ℝ → ℝ) (kF lc : ℝ),
    0 < kF ∧ 0 < β kF ∧ DifferentiableAt ℝ β kF ∧ 0 < lc :=
  ⟨fun k => k, 1, 1, one_pos, one_pos, differentiableAt_id, one_pos⟩
theorem kept_value_nonvacuous : ∃ (β : ℝ → ℝ) (kF lc c : ℝ),
    c ≠ 0 ∧ 0 < kF ∧ 0 < β kF ∧ DifferentiableAt ℝ β kF ∧ 0 < lc :=
  ⟨fun k => k, 1, 1, 1, one_ne_zero, one_pos, one_pos, differentiableAt_id, one_pos⟩

/-- `k_F = λ_c = 1`, `β(k) = k`, `c = 12π²`. -/
theorem kept_value_instance : bKept (12 * π ^ 2) (fun k => k) 1 1 = (31 / 900 + log 5 / 48) / π ^ 3 := by
  have pp := pi_pos
  rw [kept_value (β := fun k : ℝ => k) (by positivity) one_pos one_pos differentiableAt_id one_pos, b,
    show π ^ 2 / (12 * π ^ 2) - 1 / 12 = 0 by field_simp; norm_num]
  norm_num
  ring
theorem left_value_instance : bLeft (12 * π ^ 2) (fun k => k) 1 1
    = (31 / 900 + log 5 / 48) / π ^ 3 - (arctan 2 / 6 - 41 / 225) / π ^ 3 := by
  have pp := pi_pos
  have h : deriv (fun k : ℝ => k) 1 = 1 := (hasDerivAt_id (1:ℝ)).deriv
  rw [left_value (β := fun k : ℝ => k) (by positivity) one_pos one_pos differentiableAt_id one_pos,
    kept_value_instance, slope, h, d]
  norm_num

end R16.Y16B.Coef
end

#print axioms R16.Y16B.Coef.defs_eq
#print axioms R16.Y16B.Coef.kept_is_vertex
#print axioms R16.Y16B.Coef.kept_value
#print axioms R16.Y16B.Coef.left_value
#print axioms R16.Y16B.Coef.outer_eq
#print axioms R16.Y16B.Coef.kept_value_instance
#print axioms R16.Y16B.Coef.left_value_instance