import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The term dropped in arXiv:2602.00237v1 between its Eq. for -dSigma_F/dmu_0 (lines 1221-1230) and its Eq. for b_x.
Units e = m = k_F = 1, y = lambda/k_F.  `Sig K p y` is the Fock self-energy at momentum p for Fermi radius K and
interaction 4 pi/(k^2+y^2), in closed form.  `Aop n F` is (d/dmu)^n of the integral of F(p) Theta(mu - p^2/2) d^3p/(2pi)^3
at mu = 1/2, with d/dmu = (1/P) d/dP. -/

namespace R3.E3B.Reg
open Filter Topology Real MeasureTheory

noncomputable def Sig (K p y : ℝ) : ℝ :=
  -(1/π) * (K + (K^2 + y^2 - p^2)/(4*p) * log (((K+p)^2+y^2)/((K-p)^2+y^2))
    - y * (arctan ((K+p)/y) + arctan ((K-p)/y)))

/-- derivative of the self-energy in the screening, at fixed momentum and fixed Fermi radius 1 -/
noncomputable def dSig (y p : ℝ) : ℝ := deriv (fun t => Sig 1 p t) y

noncomputable def Dop (f : ℝ → ℝ) : ℝ → ℝ := fun P => deriv f P / P

noncomputable def Aop (n : ℕ) (F : ℝ → ℝ) : ℝ :=
  1/(2*π^2) * (Dop^[n] (fun P => ∫ p in (0:ℝ)..P, p^2 * F p)) 1

noncomputable def dropped (y : ℝ) : ℝ :=
  y * (Aop 2 (dSig y) / 2 - Aop 3 (fun p => p^2/2 * dSig y p) / 9)

noncomputable def d (y : ℝ) : ℝ := y * arctan (2/y) / 6 - (3*y^4+18*y^2+20)/(9*(y^2+4)^2)
noncomputable def b (y : ℝ) : ℝ := (40-6*y^2-3*y^4)/(36*(y^2+4)^2) + y^2/48 * log (1+4/y^2)

noncomputable def w (y P : ℝ) : ℝ :=
  P * (arctan ((1+P)/y) + arctan ((1-P)/y)) - y/2 * (log ((1+P)^2+y^2) - log ((1-P)^2+y^2))

lemma pa (P : ℝ) {y : ℝ} (hy : 0 < y) : 0 < (1+P)^2+y^2 := by positivity
lemma pb (P : ℝ) {y : ℝ} (hy : 0 < y) : 0 < (1-P)^2+y^2 := by positivity

lemma datan_y (c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => arctan (c/t)) (-c/(c^2+y^2)) y := by
  have h := ((hasDerivAt_const y c).div (hasDerivAt_id y) hy.ne').arctan
  refine h.congr_deriv ?_
  have : 0 < c^2+y^2 := by positivity
  have h2 : 1 + (c/y)^2 = (c^2+y^2)/y^2 := by field_simp; ring
  simp only [Pi.div_apply, id, h2]
  field_simp
  ring

lemma pos_of_ne {t : ℝ} (ht : t ≠ 0) (c : ℝ) : 0 < c^2+t^2 := by positivity

lemma p2_dSig {y : ℝ} (hy : 0 < y) (p : ℝ) : p^2 * dSig y p = 1/π * (p * w y p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have ha := pa p hy; have hb := pb p hy
  have h1 : HasDerivAt (fun t : ℝ => (1+p)^2+t^2) (2*y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add ((1+p)^2)
  have h2 : HasDerivAt (fun t : ℝ => (1-p)^2+t^2) (2*y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add ((1-p)^2)
  have h3 : HasDerivAt (fun t : ℝ => (1^2 + t^2 - p^2)/(4*p)) (2*y/(4*p)) y := by
    have := (((hasDerivAt_pow 2 y).const_add ((1:ℝ)^2)).sub_const (p^2)).div_const (4*p)
    refine this.congr_deriv ?_; norm_num
  have hl := (h1.log ha.ne').sub (h2.log hb.ne')
  have hA := (datan_y (1+p) hy).add (datan_y (1-p) hy)
  have H : HasDerivAt (fun t : ℝ => -(1/π) * (1 + (1^2 + t^2 - p^2)/(4*p) *
      (log ((1+p)^2+t^2) - log ((1-p)^2+t^2)) - t * (arctan ((1+p)/t) + arctan ((1-p)/t))))
      (-(1/π) * (2*y/(4*p) * (log ((1+p)^2+y^2) - log ((1-p)^2+y^2)) + (1^2 + y^2 - p^2)/(4*p) *
        (2*y/((1+p)^2+y^2) - 2*y/((1-p)^2+y^2)) - (1 * (arctan ((1+p)/y) + arctan ((1-p)/y)) +
        y * (-(1+p)/((1+p)^2+y^2) + -(1-p)/((1-p)^2+y^2))))) y :=
    (((h3.mul hl).const_add 1).sub ((hasDerivAt_id y).mul hA)).const_mul (-(1/π))
  have e2 : (fun t => Sig 1 p t) = fun t : ℝ => -(1/π) * (1 + (1^2 + t^2 - p^2)/(4*p) *
      (log ((1+p)^2+t^2) - log ((1-p)^2+t^2)) - t * (arctan ((1+p)/t) + arctan ((1-p)/t))) := by
    funext t
    rcases eq_or_ne t 0 with rfl | ht
    · by_cases h1 : (1+p)^2 = 0
      · have h : 1 + p = 0 := by simpa using h1
        have h' : (1:ℝ) - p^2 = 0 := by linear_combination (1-p)*h
        simp [Sig, h1, h']
      · by_cases h2 : (1-p)^2 = 0
        · have h : 1 - p = 0 := by simpa using h2
          have h' : (1:ℝ) - p^2 = 0 := by linear_combination (1+p)*h
          simp [Sig, h2, h']
        · simp only [Sig]; rw [log_div (by simpa using h1) (by simpa using h2)]
    · simp only [Sig]; rw [log_div (pos_of_ne ht _).ne' (pos_of_ne ht _).ne']
  rw [dSig, e2, H.deriv, w]
  have hπ := Real.pi_ne_zero
  set L1 := log ((1+p)^2+y^2)
  set L2 := log ((1-p)^2+y^2)
  set A := arctan ((1+p)/y); set B := arctan ((1-p)/y)
  field_simp
  ring

lemma dat1 (P : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun P : ℝ => arctan ((1+P)/y)) (y/((1+P)^2+y^2)) P := by
  have h := (((hasDerivAt_id P).const_add 1).div_const y).arctan
  refine h.congr_deriv ?_
  have := pa P hy
  simp only [id]; field_simp; ring
lemma dat2 (P : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun P : ℝ => arctan ((1-P)/y)) (-y/((1-P)^2+y^2)) P := by
  have h := (((hasDerivAt_id P).const_sub 1).div_const y).arctan
  refine h.congr_deriv ?_
  have := pb P hy
  simp only [id]; field_simp; ring
lemma dsq1 (P y : ℝ) : HasDerivAt (fun P : ℝ => (1+P)^2+y^2) (2*(1+P)) P := by
  have h := (((hasDerivAt_id P).const_add 1).pow 2).add_const (y^2)
  refine h.congr_deriv ?_
  simp
lemma dsq2 (P y : ℝ) : HasDerivAt (fun P : ℝ => (1-P)^2+y^2) (-(2*(1-P))) P := by
  have h := (((hasDerivAt_id P).const_sub 1).pow 2).add_const (y^2)
  refine h.congr_deriv ?_
  simp

lemma dw {y : ℝ} (hy : 0 < y) (P : ℝ) :
    HasDerivAt (w y) (arctan ((1+P)/y) + arctan ((1-P)/y) - y/((1+P)^2+y^2) - y/((1-P)^2+y^2)) P := by
  have ha := pa P hy; have hb := pb P hy
  have l1 := (dsq1 P y).log ha.ne'
  have l2 := (dsq2 P y).log hb.ne'
  have H := ((hasDerivAt_id P).mul ((dat1 P hy).add (dat2 P hy))).sub ((l1.sub l2).const_mul (y/2))
  refine H.congr_deriv ?_
  simp only [Pi.add_apply, id]
  set A := arctan ((1+P)/y); set B := arctan ((1-P)/y)
  field_simp
  ring

noncomputable def w1 (y P : ℝ) : ℝ :=
  arctan ((1+P)/y) + arctan ((1-P)/y) - y/((1+P)^2+y^2) - y/((1-P)^2+y^2)

lemma dw1 {y : ℝ} (hy : 0 < y) :
    HasDerivAt (w1 y) (y/(4+y^2) - 1/y + 4*y/(4+y^2)^2) 1 := by
  have ha := pa 1 hy; have hb := pb 1 hy
  have l1 := (hasDerivAt_const (1:ℝ) y).div (dsq1 1 y) ha.ne'
  have l2 := (hasDerivAt_const (1:ℝ) y).div (dsq2 1 y) hb.ne'
  have H := (((dat1 1 hy).add (dat2 1 hy)).sub l1).sub l2
  refine H.congr_deriv ?_
  norm_num
  have : (0:ℝ) < 4 + y^2 := by positivity
  field_simp
  ring

lemma w_cont {y : ℝ} (hy : 0 < y) : Continuous (w y) :=
  continuous_iff_continuousAt.2 fun P => (dw hy P).continuousAt

lemma Aop2 {y : ℝ} (hy : 0 < y) : Aop 2 (dSig y) = 1/(2*π^3) * w1 y 1 := by
  have c : Continuous fun p => 1/π * (p * w y p) := by have := w_cont hy; fun_prop
  have h1 : Dop (fun P => ∫ p in (0:ℝ)..P, p^2 * dSig y p) = fun P => 1/π * (P * w y P) / P := by
    funext P
    simp only [Dop, p2_dSig hy]
    rw [intervalIntegral.deriv_integral_right (c.intervalIntegrable _ _)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt]
  have h2 : (fun P => 1/π * (P * w y P) / P) =ᶠ[𝓝 1] fun P => 1/π * w y P := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with P hP
    field_simp
  have h3 : Dop (fun P => 1/π * (P * w y P) / P) 1 = 1/π * w1 y 1 := by
    simp only [Dop]; rw [h2.deriv_eq, ((dw hy 1).const_mul (1/π)).deriv, div_one, w1]
  simp only [Aop, Function.iterate_succ, Function.iterate_zero, Function.comp, id]
  rw [h1, h3]; field_simp

lemma Aop3 {y : ℝ} (hy : 0 < y) : Aop 3 (fun p => p^2/2 * dSig y p) =
    1/(4*π^3) * (3 * w1 y 1 + (y/(4+y^2) - 1/y + 4*y/(4+y^2)^2)) := by
  have c : Continuous fun p => p^2/2 * (1/π * (p * w y p)) := by have := w_cont hy; fun_prop
  have h1 : Dop (fun P => ∫ p in (0:ℝ)..P, p^2 * (p^2/2 * dSig y p)) =
      fun P => P^2/2 * (1/π * (P * w y P)) / P := by
    funext P
    have e : (fun p => p^2 * (p^2/2 * dSig y p)) = fun p => p^2/2 * (1/π * (p * w y p)) := by
      funext p; rw [← p2_dSig hy]; ring
    simp only [Dop, e]
    rw [intervalIntegral.deriv_integral_right (c.intervalIntegrable _ _)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt]
  have h2 : ∀ P : ℝ, P ≠ 0 → Dop (fun P => P^2/2 * (1/π * (P * w y P)) / P) P
      = 1/π * (w y P + P/2 * w1 y P) := by
    intro P hP
    have e : (fun P => P^2/2 * (1/π * (P * w y P)) / P) =ᶠ[𝓝 P] fun P => 1/(2*π) * (P^2 * w y P) := by
      filter_upwards [eventually_ne_nhds hP] with Q hQ
      field_simp
    have H : HasDerivAt (fun P => 1/(2*π) * (P^2 * w y P)) (1/(2*π) * (2*P*w y P + P^2 * w1 y P)) P := by
      have := ((hasDerivAt_pow 2 P).mul (dw hy P)).const_mul (1/(2*π))
      refine this.congr_deriv ?_
      simp [w1]
    simp only [Dop]
    rw [e.deriv_eq, H.deriv]
    field_simp
  have h3 : Dop (Dop (fun P => P^2/2 * (1/π * (P * w y P)) / P)) 1 =
      1/π * (3/2 * w1 y 1 + 1/2 * (y/(4+y^2) - 1/y + 4*y/(4+y^2)^2)) := by
    have e : Dop (fun P => P^2/2 * (1/π * (P * w y P)) / P) =ᶠ[𝓝 1]
        fun P => 1/π * (w y P + P/2 * w1 y P) := by
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with P hP using h2 P hP
    have H := ((dw hy 1).add (((hasDerivAt_id (1:ℝ)).div_const 2).mul (dw1 hy))).const_mul (1/π)
    have : deriv (Dop (fun P => P^2/2 * (1/π * (P * w y P)) / P)) 1 = _ := e.deriv_eq.trans H.deriv
    simp only [Dop] at this ⊢
    rw [this, div_one]; simp only [w1, id]; ring
  simp only [Aop, Function.iterate_succ, Function.iterate_zero, Function.comp, id]
  rw [h1, h3]; field_simp; ring

/-- the dropped term, exactly, for every screening y > 0 -/
theorem dropped_eq {y : ℝ} (hy : 0 < y) : dropped y = d y / π^3 := by
  rw [dropped, Aop2 hy, Aop3 hy, d, w1]
  have h : (1 - (1:ℝ))/y = 0 := by simp
  rw [h, arctan_zero, show (1+(1:ℝ)) = 2 by norm_num]
  have : (0:ℝ) < 4 + y^2 := by positivity
  have h4 : (y^2+4) ≠ 0 := by positivity
  set A := arctan (2/y)
  have hp := Real.pi_ne_zero
  norm_num
  rw [show (4 + y^2) = y^2+4 by ring]
  field_simp
  ring

theorem d_tendsto : Tendsto d (𝓝[>] 0) (𝓝 (-5/36)) := by
  have h1 : Tendsto (fun y : ℝ => y * arctan (2/y)) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun y : ℝ => |y| * (π/2)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun y : ℝ => |y| * (π/2)) (𝓝 0) (𝓝 (|0| * (π/2))) := by
        have : Continuous fun y : ℝ => |y| * (π/2) := by fun_prop
        exact this.tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun y => ?_) hz
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩)
      (abs_nonneg _)
  have h2 : Tendsto (fun y : ℝ => (3*y^4+18*y^2+20)/(9*(y^2+4)^2)) (𝓝[>] 0) (𝓝 (5/36)) := by
    have c : Continuous fun y : ℝ => (3*y^4+18*y^2+20)/(9*(y^2+4)^2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    norm_num at this ⊢; exact this
  have := (h1.div_const 6).sub h2
  norm_num at this ⊢
  exact this

theorem b_tendsto : Tendsto b (𝓝[>] 0) (𝓝 (5/72)) := by
  have c : Continuous fun y : ℝ => (40-6*y^2-3*y^4)/(36*(y^2+4)^2)
      + (y^2 * log (y^2+4) - (y^2) * log (y^2))/48 := by
    have m : Continuous fun y : ℝ => y^2 * log (y^2) :=
      Real.continuous_mul_log.comp (continuous_pow 2)
    have l : Continuous fun y : ℝ => log (y^2+4) :=
      Continuous.log (by fun_prop) (fun y => by positivity)
    have q : Continuous fun y : ℝ => (40-6*y^2-3*y^4)/(36*(y^2+4)^2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)
    exact q.add ((((continuous_pow 2).mul l).sub m).div_const 48)
  have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  norm_num at t
  refine Tendsto.congr' ?_ t
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy : 0 < y := hy
  have : 1 + 4/y^2 = (y^2+4)/y^2 := by field_simp
  rw [b, this, log_div (by positivity) (by positivity), Real.log_pow]
  push_cast; ring

/-- The dropped term does not vanish: its limit is -(5/36)/pi^3. -/
theorem dropped_tendsto : Tendsto dropped (𝓝[>] 0) (𝓝 (-5/36/π^3)) := by
  refine Tendsto.congr' ?_ (d_tendsto.div_const (π^3))
  filter_upwards [self_mem_nhdsWithin] with y hy using (dropped_eq hy).symm

lemma ray {c : ℝ} (hc : 0 < c) : Tendsto (fun l : ℝ => l * c) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun l : ℝ => l * c := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with l hl using mul_pos hl hc

/-- One function of lambda/k_F along lambda = lambda_c beta(k_F): the limit does not see beta (nor its slope g);
subtracting g times the dropped term produces the printed 5/72 (1 + 2 g). -/
theorem family_limits (β : ℝ → ℝ) {kF : ℝ} (hk : 0 < kF) (hβ : 0 < β kF) (g : ℝ) :
    Tendsto (fun l => b (l * (β kF / kF))) (𝓝[>] 0) (𝓝 (5/72)) ∧
    Tendsto (fun l => b (l * (β kF / kF)) - g * (π^3 * dropped (l * (β kF / kF)))) (𝓝[>] 0)
      (𝓝 (5/72 * (1 + 2*g))) := by
  have r := ray (div_pos hβ hk)
  refine ⟨b_tendsto.comp r, ?_⟩
  have := (b_tendsto.comp r).sub (((dropped_tendsto.comp r).const_mul (π^3)).const_mul g)
  have hp := Real.pi_ne_zero
  have e : 5/72 * (1 + 2*g) = 5/72 - g * (π^3 * (-5/36/π^3)) := by field_simp; ring
  rw [e]; exact this

/-- instance beta(k) = k (slope g = 1) at k_F = 1: 5/72 against the printed 5/24 -/
theorem family_instance :
    Tendsto (fun l => b (l * ((fun k : ℝ => k) 1 / 1))) (𝓝[>] 0) (𝓝 (5/72)) ∧
    Tendsto (fun l => b (l * ((fun k : ℝ => k) 1 / 1)) - 1 * (π^3 * dropped (l * ((fun k : ℝ => k) 1 / 1))))
      (𝓝[>] 0) (𝓝 (5/24)) := by
  have h := family_limits (fun k => k) one_pos one_pos 1
  refine ⟨h.1, ?_⟩
  have e : (5/72 * (1 + 2*1) : ℝ) = 5/24 := by norm_num
  rw [← e]; exact h.2

end R3.E3B.Reg

#print axioms R3.E3B.Reg.dropped_eq
#print axioms R3.E3B.Reg.dropped_tendsto
#print axioms R3.E3B.Reg.b_tendsto
#print axioms R3.E3B.Reg.family_limits
#print axioms R3.E3B.Reg.family_instance