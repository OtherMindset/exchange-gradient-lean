import LongTable.P_myb5s3yr_d15v2m
/-!
Exchange gradient, E12C file 4 of 4: from the determinants of electrons in a box to the gradient
coefficient. Everything in the statements of `Reader` and `gradient_second` is defined here, except
`R11.E11.Final.Pi1` (the integral of Eq. (4) of arXiv:1506.08342v2 as transcribed in myb43i2l-d2o0wy) and
`R11.E11.Final.K` (there too).
Units: `ħ = m = e² = k_F = 1`. Not machine-checked: that the expectation of the interaction in a
determinant is the direct term plus `Ex`, that it is the first-order energy, and that all plane waves may
be used at once instead of large finite sets of them. The post that builds on this file treats these.
-/

open MeasureTheory Set Real Filter Topology
open scoped ComplexConjugate

noncomputable section

set_option maxHeartbeats 800000

namespace R12.E12C.Grad
open R3.E3L
open R11.E11.Final (K)
/-! ### Consequences for any `ν` with `81 ν = 12 - 72 K + o(1)` -/
variable {ν : ℝ → ℝ → ℝ} (H : Tendsto (fun p : ℝ × ℝ=>81*ν p.1 p.2 - (12 - 72*K p.1 p.2)) O (𝓝 0))
include H
theorem limit_points (x : ℝ) : (∀ ε > (0:ℝ),∀ δ > (0:ℝ),∃ k m : ℝ,0<k ∧ k<δ ∧ 0<m ∧ m<δ ∧ |ν k m - x| < ε) ↔ 7/81≤x ∧ x≤10/81:=by
 have near : ∀ ε > (0:ℝ),∃ δ > (0:ℝ),∀ k m : ℝ,0<k → k<δ → 0<m → m<δ → |81*ν k m - (12 - 72*K k m)| < ε:=by
  intro ε ε0
  obtain ⟨δ,d0,h⟩:=(Metric.nhdsWithin_basis_ball (x:=((0:ℝ),(0:ℝ))) (s:=Ioi 0 ×ˢ Ioi 0)).eventually_iff.1 (H.eventually (Metric.ball_mem_nhds (0:ℝ) ε0))
  refine ⟨δ,d0,fun k m k0 kd m0 md=>?_⟩
  have:=h (x:=(k,m)) ⟨by
   rw [←ball_prod_same]
   exact ⟨by rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos k0],by rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos m0]⟩,k0,m0⟩
  simpa [Real.dist_eq] using this
 have e:=R11.E11.Final.limit_points ((12 - 81*x)/72)
 rw [show (7/81≤x ∧ x≤10/81) ↔ (1/36≤(12 - 81*x)/72 ∧ (12 - 81*x)/72≤5/72) by
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith,←e]
 constructor <;> intro h ε ε0 δ δ0 <;> obtain ⟨d,d0,hd⟩:=near (36*ε) (by linarith) <;> obtain ⟨k,m,k0,kd,m0,md,hx⟩:=h (ε/4) (by linarith) (min δ d) (lt_min δ0 d0) <;> refine ⟨k,m,k0,kd.trans_le (min_le_left _ _),m0,md.trans_le (min_le_left _ _),?_⟩ <;> have a:=abs_lt.1 (hd k m k0 (kd.trans_le (min_le_right _ _)) m0 (md.trans_le (min_le_right _ _))) <;> have b:=abs_lt.1 hx <;> rw [abs_lt] <;> constructor <;> linarith [a.1,a.2,b.1,b.2]
theorem no_limit : ¬ ∃ L : ℝ,Tendsto (fun p : ℝ × ℝ=>ν p.1 p.2) O (𝓝 L):=by
 rintro ⟨L,h⟩
 refine R11.E11.Final.no_limit ⟨(12 - 81*L)/72,?_⟩
 have:=(((h.const_mul 81).sub H).const_sub 12).div_const 72
 rw [sub_zero] at this
 exact this.congr fun p=>by ring
lemma mu_F {ε : ℝ} (ε0 : 0<ε) : ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝[>] (0:ℝ),|ν p.1 p.2 - (12 - 72*Ray.F (p.1/p.2))/81| < ε:=by
 have:=(H.sub (K_F.const_mul 72)).div_const 81
 norm_num at this
 have h:=this.eventually (Metric.ball_mem_nhds (0:ℝ) ε0)
 rw [O_prod] at h
 filter_upwards [h] with p h
 rw [Real.dist_eq,sub_zero] at h
 convert h using 2; ring
/-- Screening to zero first, then `k → 0`: `10/81`. -/
theorem screening_first {ε : ℝ} (ε0 : 0<ε) : ∀ᶠ k in 𝓝[>] (0:ℝ),∀ᶠ m in 𝓝[>] (0:ℝ),|ν k m - 10/81| < ε:=by
 filter_upwards [(mu_F H (half_pos ε0)).curry,self_mem_nhdsWithin] with k hk (k0 : 0<k)
 have t:=(((Ray.F_tendsto_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop k0)).const_mul 72).const_sub 12).div_const 81
 norm_num at t
 filter_upwards [hk,t.eventually (Metric.ball_mem_nhds _ (half_pos ε0))] with m a b
 exact (abs_sub_le _ _ _).trans_lt ((add_lt_add a b).trans_eq (add_halves ε))
/-- `k → 0` first, then screening to zero: `7/81`. -/
theorem wavevector_first {ε : ℝ} (ε0 : 0<ε) : ∀ᶠ m in 𝓝[>] (0:ℝ),∀ᶠ k in 𝓝[>] (0:ℝ),|ν k m - 7/81| < ε:=by
 filter_upwards [(eventually_swap_iff.1 (mu_F H (half_pos ε0))).curry] with m hm
 have c : Continuous fun k : ℝ=>(12 - 72*Ray.F (k/m))/81:=by
  have:=Ray.F_continuous; fun_prop
 have t:=(c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 rw [zero_div,Ray.F_zero] at t
 norm_num at t
 filter_upwards [hm,t.eventually (Metric.ball_mem_nhds _ (half_pos ε0))] with k a b
 exact (abs_sub_le _ _ _).trans_lt ((add_lt_add a b).trans_eq (add_halves ε))
end R12.E12C.Grad

namespace R12.E12C.Grad

/-! ### The gradient functional on a cosine wave -/

/-- Local Fermi wave number. -/
def kF (n : ℝ) : ℝ := (3 * π ^ 2 * n) ^ (1 / 3 : ℝ)
/-- Exchange energy density of the uniform gas. -/
def ex (n : ℝ) : ℝ := -(3 / (4 * π)) * kF n * n
/-- Reduced gradient of a density `n` with derivative `g`. -/
def s (n g : ℝ) : ℝ := |g| / (2 * kF n * n)
/-- The density with `k_F = 1`. -/
def n0 : ℝ := 1 / (3 * π ^ 2)
/-- A cosine wave of amplitude `a` on it. -/
def wave (k a x : ℝ) : ℝ := n0 + a * cos (k * x)
/-- Energy per volume of `∫ ex(n) (1 + μ s²)` on the wave: the mean over one period. -/
def EG (μ k a : ℝ) : ℝ := k / (2 * π) * ∫ x in (0:ℝ)..(2 * π / k),
  ex (wave k a x) * (1 + μ * s (wave k a x) (deriv (wave k a) x) ^ 2)

/-- cut-off cube root of `1 + 3π² y` -/
def U (y : ℝ) : ℝ:=(max (1/2) (1+3*π^2*y))^(1/3 : ℝ)
lemma U_pos (y : ℝ) : 0<U y:=rpow_pos_of_pos (lt_max_of_lt_left (by norm_num)) _
lemma U_cont : Continuous U:=by
 unfold U
 exact Continuous.rpow_const (by fun_prop) fun y=>Or.inr (by norm_num)
lemma U_zero : U 0 = 1:=by
 unfold U; rw [mul_zero,add_zero,max_eq_right (by norm_num),one_rpow]
lemma n0_pos : 0<n0:=by unfold n0; positivity
lemma U_cube {y : ℝ} (h : |y| < n0/2) : U y^3 = 1+3*π^2*y ∧ kF (n0+y) = U y ∧ n0+y = U y^3/(3*π^2):=by
 have p : (0:ℝ)<3*π^2:=by positivity
 have e : 3*π^2*n0 = 1:=by unfold n0; field_simp
 have a : 1/2≤1+3*π^2*y:=by
  have:=(abs_lt.1 h).1
  nlinarith
 have c : U y^3 = 1+3*π^2*y:=by
  unfold U
  rw [max_eq_right a,←rpow_natCast,←rpow_mul (by linarith)]
  norm_num
 refine ⟨c,?_,?_⟩
 · unfold kF U; rw [max_eq_right a,mul_add,e]
 · rw [c,eq_div_iff p.ne']; linarith
def H (μ k a x : ℝ) : ℝ:=-(3*π/4)*cos (k*x)^2*((3*U (a*cos (k*x))^2+2*U (a*cos (k*x))+1)/(U (a*cos (k*x))^2+U (a*cos (k*x))+1)^2) - 9*π/16*μ*k^2*(sin (k*x)^2/U (a*cos (k*x))^4)
lemma H_cont (μ k : ℝ) : Continuous (Function.uncurry (H μ k)):=by
 unfold H Function.uncurry
 have u : Continuous fun p : ℝ × ℝ=>U (p.1*cos (k*p.2)):=U_cont.comp (by fun_prop)
 refine ((continuous_const.mul (by fun_prop)).mul (Continuous.div (by fun_prop) (by fun_prop) fun p=>?_)).sub (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun p=>?_))
 · have:=U_pos (p.1*cos (k*p.2)); positivity
 · have:=U_pos (p.1*cos (k*p.2)); positivity
lemma t2_alg (a k S : ℝ) {u p : ℝ} (u0 : 0<u) (p0 : 0<p) : (-(a*k*S))^2/(2*u*(u^3/(3*p^2)))^2 = a^2*k^2*S^2*(9*p^4)/(4*u^8):=by
 field_simp; ring
lemma pointwise {μ k a : ℝ} (ha : |a| < n0/2) (x : ℝ) : ex (wave k a x)*(1+μ*s (wave k a x) (deriv (wave k a) x)^2) = ex n0+(-(1/π)*a)*cos (k*x)+a^2*H μ k a x:=by
 have d : deriv (wave k a) x = -(a*k*sin (k*x)):=by
  have h : HasDerivAt (wave k a) (a*(-sin (k*x)*(k*1))) x:=((((hasDerivAt_id x).const_mul k).cos).const_mul a).const_add n0
  rw [h.deriv]; ring
 have b : |a*cos (k*x)| < n0/2:=by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg a) (abs_cos_le_one _)).trans_lt ha
 obtain ⟨c1,c2,c3⟩:=U_cube b
 obtain ⟨-,z2,z3⟩:=U_cube (y:=0) (by rw [abs_zero]; exact half_pos n0_pos)
 rw [add_zero,U_zero] at z2 z3
 have up:=U_pos (a*cos (k*x))
 set u:=U (a*cos (k*x)) with hu
 have p:=pi_pos
 have w : wave k a x = u^3/(3*π^2):=c3
 have w2 : kF (wave k a x) = u:=c2
 have ac : a*cos (k*x) = (u^3 - 1)/(3*π^2):=by
  rw [eq_div_iff (by positivity)]; linarith
 have t1 : ex (wave k a x) = -(u^4/(4*π^3)):=by
  unfold ex; rw [w2,w]; field_simp
 have t0 : ex n0 = -(1/(4*π^3)):=by
  unfold ex; rw [z2,z3]; field_simp
 have t2 : s (wave k a x) (deriv (wave k a) x)^2 = a^2*k^2*sin (k*x)^2*(9*π^4)/(4*u^8):=by
  unfold s; rw [d,div_pow,sq_abs,w2,w]
  exact t2_alg a k (sin (k*x)) up p
 have l : ex n0+(-(1/π)*a)*cos (k*x)+a^2*H μ k a x = -(1/(4*π^3)) - 1/π*(a*cos (k*x)) - 3*π/4*(a*cos (k*x))^2*((3*u^2+2*u+1)/(u^2+u+1)^2) - 9*π/16*μ*k^2*a^2*(sin (k*x)^2/u^4):=by
  rw [t0]; unfold H; rw [←hu]; ring
 rw [l,t1,t2,ac]
 have q : u^2+u+1 ≠ 0:=by positivity
 field_simp
 ring
lemma cos_mean {k : ℝ} (k0 : 0<k) : ∫ x in (0:ℝ)..(2*π/k),cos (k*x) = 0:=by
 rw [intervalIntegral.integral_comp_mul_left (fun x=>cos x) k0.ne',integral_cos,mul_div_cancel₀ _ k0.ne',mul_zero,sin_two_pi,sin_zero]
 simp
lemma EG_eq {μ k a : ℝ} (k0 : 0<k) (ha : |a| < n0/2) : EG μ k a = ex n0+a^2*(k/(2*π)*∫ x in (0:ℝ)..(2*π/k),H μ k a x):=by
 have c : Continuous (H μ k a):=(H_cont μ k).uncurry_left a
 unfold EG
 simp_rw [pointwise ha]
 rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,cos_mean k0,intervalIntegral.integral_const]
 have:=pi_pos
 simp only [smul_eq_mul]
 field_simp
 ring
lemma sq_mean {k : ℝ} (k0 : 0<k) : (∫ x in (0:ℝ)..(2*π/k),cos (k*x)^2) = π/k ∧ (∫ x in (0:ℝ)..(2*π/k),sin (k*x)^2) = π/k:=by
 constructor
 · rw [intervalIntegral.integral_comp_mul_left (fun x=>cos x^2) k0.ne',integral_cos_sq,mul_div_cancel₀ _ k0.ne',mul_zero,sin_two_pi,sin_zero]
   simp; field_simp
 · rw [intervalIntegral.integral_comp_mul_left (fun x=>sin x^2) k0.ne',integral_sin_sq,mul_div_cancel₀ _ k0.ne',mul_zero,sin_two_pi,sin_zero]
   simp; field_simp

/-- **Second-order energy of the gradient functional.** -/
theorem gradient_second (μ : ℝ) {k : ℝ} (k0 : 0 < k) :
    Tendsto (fun a => (EG μ k a - EG μ k 0) / a ^ 2) (𝓝[≠] 0)
      (𝓝 (-(π / 4) * (1 + 9 / 8 * μ * k ^ 2))) := by
  have c := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (H_cont μ k) 0 (2 * π / k)).const_mul (k / (2 * π))
  have v : k / (2 * π) * ∫ x in (0:ℝ)..(2 * π / k), H μ k 0 x
      = -(π / 4) * (1 + 9 / 8 * μ * k ^ 2) := by
    have e : ∀ x, H μ k 0 x = -(π / 2) * cos (k * x) ^ 2
        + -(9 * π / 16 * μ * k ^ 2) * sin (k * x) ^ 2 := by
      intro x; unfold H; rw [zero_mul, U_zero]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, (sq_mean k0).1, (sq_mean k0).2]
    have := pi_pos
    field_simp; ring
  have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [v] at t
  refine t.congr' ?_
  have n : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| < n0 / 2 := nhdsWithin_le_nhds (by
    have := (continuous_abs.tendsto (0:ℝ)).eventually_lt_const
      (show |(0:ℝ)| < n0 / 2 by rw [abs_zero]; exact half_pos n0_pos)
    exact this)
  filter_upwards [n, self_mem_nhdsWithin] with a ha a0
  have a0 : a ≠ 0 := a0
  rw [EG_eq k0 ha, EG_eq k0 (by rw [abs_zero]; exact half_pos n0_pos)]
  field_simp; ring

end R12.E12C.Grad

namespace R12.E12C.Reader

open R11.E11.Final (resp)

/-- Momentum space (`k_F = 1`, `ħ = m = e² = 1`), third component along the wave vector. -/
abbrev P := (ℝ × ℝ) × ℝ
/-- Labels of plane waves in a periodic cube. -/
abbrev Z := ℤ × ℤ × ℤ
/-- `|p|²`. -/
def nsq (p : P) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
/-- The momentum `2π a/L`. -/
def pt (L : ℝ) (a : Z) : P := ((2 * π / L * a.1, 2 * π / L * a.2.1), 2 * π / L * a.2.2)
/-- Fourier transform of the screened interaction. -/
def v (m : ℝ) (p : P) : ℝ := 4 * π / (nsq p + m ^ 2)

variable (B : Finset Z) (L : ℝ) (M : ℕ)

/-- One-body Hamiltonian `p²/2 + ε · 2cos(k z)`, `k = 2πM/L`, in the plane waves `B`. -/
def H (ε : ℝ) : Matrix B B ℂ := fun a b =>
  (if a = b then ((nsq (pt L a) / 2 : ℝ) : ℂ) else 0)
    + ε * if (b : Z) = (a : Z) + (0, 0, (M : ℤ)) ∨ (a : Z) = (b : Z) + (0, 0, (M : ℤ)) then 1 else 0

/-- `γ` is the one-body density matrix, for one spin, of a determinant of lowest energy of `H ε` with as
many orbitals per spin as there are plane waves with `|p| < 1`. -/
def Ground (ε : ℝ) (γ : Matrix B B ℂ) : Prop :=
  let N := (Finset.univ.filter fun a : B => nsq (pt L a) < 1).card
  γ.IsHermitian ∧ γ * γ = γ ∧ γ.trace = N ∧ ∀ γ' : Matrix B B ℂ, γ'.IsHermitian → γ' * γ' = γ' →
    γ'.trace = N → (H B L M ε * γ).trace.re ≤ (H B L M ε * γ').trace.re

/-- Exchange energy per volume of the determinant with density matrix `γ` for each of two spins. -/
def Ex (m : ℝ) (γ : Matrix B B ℂ) : ℝ :=
  -(1 / L ^ 3) ^ 2 * (∑ a : B, ∑ b : B, ∑ c : B, ∑ d : B,
    if (a : Z) - (c : Z) = (b : Z) - (d : Z) then (v m (pt L a - pt L c) : ℂ) * (γ a b * conj (γ c d)) else 0).re

/-- The density of that determinant has the term `2 rho cos(k z)`. -/
def rho (γ : Matrix B B ℂ) : ℂ :=
  2 / (L : ℂ) ^ 3 * ∑ a : B, ∑ b : B, if (b : Z) = (a : Z) + (0, 0, (M : ℤ)) then γ a b else 0

/-- `B` contains the Fermi sphere and its translates by the wave vector. -/
def Big : Prop := ∀ a : Z, nsq (pt L a) < 1 →
  a ∈ B ∧ a + (0, 0, (M : ℤ)) ∈ B ∧ a - (0, 0, (M : ℤ)) ∈ B

/-- For every choice of ground determinants the exchange energy per volume changes by `E ε² + o(ε²)`, and
the density amplitude is `2 D ε + o(ε)`. -/
def Expands (m E D : ℝ) : Prop :=
  ∀ γ : ℝ → Matrix B B ℂ, (∀ ε, Ground B L M ε (γ ε)) →
    Tendsto (fun ε => (Ex B L m (γ ε) - Ex B L m (γ 0)) / ε ^ 2) (𝓝[≠] 0) (𝓝 E) ∧
    Tendsto (fun ε : ℝ => rho B L M (γ ε) / ε) (𝓝[≠] 0) (𝓝 (D : ℂ))

/-- `X1` and `X0` are the infinite-volume responses at wave number `k`, screening `m`: for boxes of side
`2πj/k` and any big enough bases `B j`, the coefficients `E j`, `D j` exist and tend to `X1`, `X0`. -/
def Response (k m X1 X0 : ℝ) : Prop :=
  ∀ B : ℕ → Finset Z, (∀ j, 0 < j → Big (B j) (2 * π * j / k) j) → ∃ E D : ℕ → ℝ,
    (∀ j, 0 < j → Expands (B j) (2 * π * j / k) j m (E j) (D j)) ∧
    Tendsto E atTop (𝓝 X1) ∧ Tendsto D atTop (𝓝 X0)

lemma H_eq (ε : ℝ) : H B L M ε = Box.Hc B L M ε := by
  ext a b
  unfold H Box.Hc
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply]; rfl

lemma ground_iff (ε : ℝ) (γ : Matrix B B ℂ) :
    Ground B L M ε γ ↔ Box.IsGround (Box.Hc B L M ε) (Box.Nc B L) γ := by
  unfold Ground; rw [H_eq]; rfl

/-- Ground determinants exist. -/
theorem ground_exists (ε : ℝ) : ∃ γ, Ground B L M ε γ := by
  obtain ⟨γ, h⟩ := Box.ground_exists (Box.Hc B L M ε) (Box.Sc B L)
  exact ⟨γ, (ground_iff B L M ε γ).2 h⟩

/-- Big enough bases exist. -/
theorem big_exists {L : ℝ} (L0 : 0 < L) : ∃ B, Big B L M := by
  have p := pi_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (L / (2 * π))
  have b : ∀ t : ℤ, (2 * π / L * t) ^ 2 < 1 → t ∈ Finset.Icc (-(N:ℤ)) N := by
    intro t ht
    have h := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 ht)
    rw [div_mul_eq_mul_div, lt_div_iff₀ L0, div_lt_iff₀ L0] at h
    rw [div_lt_iff₀ (by positivity)] at hN
    have a : (-(N:ℤ) : ℝ) < t := by push_cast; nlinarith
    have c : (t:ℝ) < (N:ℤ) := by push_cast; nlinarith
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast a.le, by exact_mod_cast c.le⟩
  let S : Finset Z := Finset.Icc (-(N:ℤ)) N ×ˢ (Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-(N:ℤ)) N)
  refine ⟨S ∪ S.image (· + (0, 0, (M : ℤ))) ∪ S.image (· - (0, 0, (M : ℤ))), fun a ha => ?_⟩
  have m : a ∈ S := by
    unfold nsq pt at ha
    simp only at ha
    have x := sq_nonneg (2 * π / L * a.1)
    have y := sq_nonneg (2 * π / L * a.2.1)
    have z := sq_nonneg (2 * π / L * a.2.2)
    exact Finset.mem_product.2 ⟨b _ (by linarith), Finset.mem_product.2 ⟨b _ (by linarith), b _ (by linarith)⟩⟩
  exact ⟨by simp [m], Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)⟩

lemma response_val {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    Response k m (resp k m / π ^ 3) (Grad.Pi0 k) := fun _ hB =>
  ⟨_, _, fun j j0 _ h =>
    have h' := fun ε => (ground_iff _ _ _ ε _).1 (h ε)
    ⟨Box.exchange_second (Int.natCast_pos.2 j0) (hB j j0) h',
      Box.density_first (Int.natCast_pos.2 j0) (hB j j0) h'⟩,
    Limit.energy_limit k0 k1 m0 hB, Limit.density_limit k0 k1 hB⟩

lemma response_uniq {k m a b a' b' : ℝ} (k0 : 0 < k) (h : Response k m a b) (h' : Response k m a' b') :
    a = a' ∧ b = b' := by
  have pos : ∀ j : ℕ, 0 < j → 0 < 2 * π * j / k := fun j j0 => by
    have : (0:ℝ) < j := Nat.cast_pos.2 j0
    have := pi_pos; positivity
  have ex : ∀ j : ℕ, ∃ B, 0 < j → Big B (2 * π * j / k) j := fun j => by
    by_cases j0 : 0 < j
    · exact (big_exists j (pos j j0)).imp fun B h _ => h
    · exact ⟨∅, fun h => absurd h j0⟩
  choose B hB using ex
  obtain ⟨E, D, x, y, z⟩ := h B hB
  obtain ⟨E', D', x', y', z'⟩ := h' B hB
  have q : ∀ᶠ j in atTop, E' j = E j ∧ D' j = D j := by
    filter_upwards [eventually_gt_atTop 0] with j j0
    choose γ hγ using ground_exists (B j) (2 * π * j / k) j
    have p := x j j0 γ hγ
    have p' := x' j j0 γ hγ
    exact ⟨tendsto_nhds_unique p'.1 p.1, Complex.ofReal_injective (tendsto_nhds_unique p'.2 p.2)⟩
  exact ⟨tendsto_nhds_unique y (y'.congr' (q.mono fun _ h => h.1)),
    tendsto_nhds_unique z (z'.congr' (q.mono fun _ h => h.2))⟩

/-- **The exchange response of the determinants is Eq. (4).** `Pi1 k m w` is the integral of Eq. (4), as
transcribed in myb43i2l-d2o0wy, at frequency `w`. -/
theorem response_is_eq4 {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    ∃ X1 X0 : ℝ, (∀ a b, Response k m a b ↔ a = X1 ∧ b = X0) ∧
      Tendsto (fun η : ℝ => R11.E11.Final.Pi1 k m (η * Complex.I)) (𝓝[>] 0) (𝓝 (X1 : ℂ)) ∧
      X0 = -((1 / 2 + (1 - k ^ 2 / 4) / (2 * k) * log ((2 + k) / (2 - k))) / π ^ 2) := by
  have r := response_val k0 k1 m0
  refine ⟨_, _, fun a b => ⟨fun h => response_uniq k0 h r, fun h => by rw [h.1, h.2]; exact r⟩, ?_,
    Grad.Pi0_eq k0 k1⟩
  have t := (R11.E11.Final.response_tendsto k0 k1 m0).const_mul (1 / (π : ℂ) ^ 3)
  rw [← R11.E11.Final.response_eq k0 k1 m0] at t
  have p : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_pos.ne'
  have e : (1 / (π : ℂ) ^ 3) * (resp k m : ℂ) = ((resp k m / π ^ 3 : ℝ) : ℂ) := by push_cast; ring
  rw [e] at t
  exact t.congr fun η => by field_simp

/-- **From the determinants to the gradient coefficient.** `X1`, `X0` are the responses. The exchange
kernel `X1/X0²` (the energy is a quarter of it times the squared density amplitude) has a limit `κ₀ m` as
`k → 0`. If `ν k m` is the coefficient for which the gradient functional has the same second-order energy
beyond the local part (`-(π/4)(1 + 9/8 ν k²)`, by `gradient_second`), then its limit points at the origin
are exactly `[7/81, 10/81]`; it has no limit; the iterated limits are `10/81` (`m → 0` first) and `7/81`
(`k → 0` first). -/
theorem gradient_coefficient (X1 X0 : ℝ → ℝ → ℝ)
    (hX : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k m (X1 k m) (X0 k m)) :
    ∃ κ₀ : ℝ → ℝ,
    (∀ m, 0 < m → m < 1 → Tendsto (fun k => X1 k m / X0 k m ^ 2) (𝓝[>] 0) (𝓝 (κ₀ m))) ∧
    ∀ ν : ℝ → ℝ → ℝ, (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m →
      -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4) = (X1 k m / X0 k m ^ 2 - κ₀ m) / 4) →
    (∀ x, (∀ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ k m : ℝ, 0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧ |ν k m - x| < ε)
      ↔ 7 / 81 ≤ x ∧ x ≤ 10 / 81) ∧
    (¬ ∃ l, Tendsto (fun p : ℝ × ℝ => ν p.1 p.2) (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) (𝓝 l)) ∧
    (∀ ε > 0, ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ᶠ m in 𝓝[>] (0:ℝ), |ν k m - 10 / 81| < ε) ∧
    (∀ ε > 0, ∀ᶠ m in 𝓝[>] (0:ℝ), ∀ᶠ k in 𝓝[>] (0:ℝ), |ν k m - 7 / 81| < ε) ∧
    Tendsto (fun p : ℝ × ℝ => 81 * ν p.1 p.2 - (12 - 72 * R11.E11.Final.K p.1 p.2))
      (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) (𝓝 0) := by
  have e : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → X1 k m / X0 k m ^ 2 = Grad.Kx k m := fun k m a b c => by
    have h := response_uniq a (hX k m a b c) (response_val a b c)
    rw [h.1, h.2]; rfl
  have sm : ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k ∧ k < 1 / 2 := Ioo_mem_nhdsGT (by norm_num)
  refine ⟨fun m => π * R11.E11.Final.Iloc m, fun m m0 m1 => (Grad.kernel_local m0 m1).congr' ?_,
    fun ν hν => ?_⟩
  · filter_upwards [sm] with k h using (e k m h.1 h.2.le m0).symm
  have H : Tendsto (fun p : ℝ × ℝ => 81 * ν p.1 p.2 - (12 - 72 * R11.E11.Final.K p.1 p.2)) Grad.O (𝓝 0) := by
    refine Grad.mu_of_K.congr' ?_
    filter_upwards [Grad.O_fst sm, self_mem_nhdsWithin] with p a b
    have k0 : 0 < p.1 := a.1
    have h := hν p.1 p.2 a.1 a.2.le b.2
    rw [e _ _ a.1 a.2.le b.2] at h
    have p0 := pi_pos
    have : Grad.Kx p.1 p.2 - π * R11.E11.Final.Iloc p.2 = -(9 * π / 8 * p.1 ^ 2) * ν p.1 p.2 := by linarith
    rw [this]; congr 2; field_simp
  exact ⟨Grad.limit_points H, Grad.no_limit H, fun ε => Grad.screening_first H,
    fun ε => Grad.wavevector_first H, H⟩

/-! ### Witnesses -/

theorem response_is_eq4_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m :=
  ⟨1 / 2, 1, by norm_num, le_rfl, one_pos⟩

theorem gradient_coefficient_nonvacuous : ∃ X1 X0 : ℝ → ℝ → ℝ,
    ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k m (X1 k m) (X0 k m) :=
  ⟨_, _, fun _ _ => response_val⟩

theorem gradient_second_nonvacuous : ∃ _ k : ℝ, 0 < k := ⟨0, 1, one_pos⟩

/-- `μ = 0`, `k = 1`: the local functional alone gives `-π/4`, a quarter of `ex''(n0) = -π`. -/
theorem gradient_second_instance :
    Tendsto (fun a => (Grad.EG 0 1 a - Grad.EG 0 1 0) / a ^ 2) (𝓝[≠] 0) (𝓝 (-(π / 4))) := by
  simpa using Grad.gradient_second 0 one_pos

/-- Strong screening is a contact interaction `4π/m²`: exchange energy `-(π/m²) n²`, kernel `-2π/m²`. -/
theorem response_is_eq4_instance : ∃ X1 X0 : ℝ → ℝ, (∀ m, 0 < m → Response (1 / 2) m (X1 m) (X0 m)) ∧
    Tendsto (fun m => m ^ 2 * (X1 m / X0 m ^ 2)) atTop (𝓝 (-(2 * π))) := by
  have h : ∀ m : ℝ, ∃ a b, 0 < m → Response (1 / 2) m a b ∧ a / b ^ 2 = Grad.Kx (1 / 2) m := fun m => by
    by_cases m0 : 0 < m
    · obtain ⟨a, b, h, -⟩ := response_is_eq4 (k := 1 / 2) (by norm_num) le_rfl m0
      have r := (h _ _).1 (response_val (by norm_num) le_rfl m0)
      exact ⟨a, b, fun _ => ⟨(h a b).2 ⟨rfl, rfl⟩, by rw [← r.1, ← r.2]; rfl⟩⟩
    · exact ⟨0, 0, fun h => absurd h m0⟩
  choose a b h using h
  refine ⟨a, b, fun m m0 => (h m m0).1, ?_⟩
  have f0 : Grad.fL (1 / 2) ≠ 0 := by
    have : 0 ≤ log ((2 + 1 / 2) / (2 - 1 / 2) : ℝ) := log_nonneg (by norm_num)
    unfold Grad.fL; norm_num at this ⊢; positivity
  have t := R11.E11.Final.response_eq_instance.const_mul (π / Grad.fL (1 / 2) ^ 2)
  have v : (1 / 2 + 15 / 16 * log (5 / 3) : ℝ) = Grad.fL (1 / 2) := by unfold Grad.fL; norm_num
  rw [v, show π / Grad.fL (1 / 2) ^ 2 * -(2 * Grad.fL (1 / 2) ^ 2) = -(2 * π) by field_simp] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m m0
  rw [(h m m0).2, Grad.Kx_eq (by norm_num) le_rfl]; ring

/-- For the responses: `10/81` and `7/81` are limit points of the coefficient, `0` is not. -/
theorem gradient_coefficient_instance : ∃ ν : ℝ → ℝ → ℝ,
    let LP := fun x => ∀ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ k m : ℝ, 0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧ |ν k m - x| < ε
    LP (10 / 81) ∧ LP (7 / 81) ∧ ¬ LP 0 := by
  obtain ⟨κ₀, -, h⟩ := gradient_coefficient _ _ fun _ _ => response_val
  have h := (h (fun k m => -(8 / (9 * π)) * ((resp k m / π ^ 3 / Grad.Pi0 k ^ 2 - κ₀ m) / k ^ 2))
    fun k m k0 _ _ => by have := pi_pos; field_simp; ring).1
  exact ⟨_, (h _).2 (by norm_num), (h _).2 (by norm_num), fun x => by
    have := ((h _).1 x).1; norm_num at this⟩

end R12.E12C.Reader

#print axioms R12.E12C.Grad.gradient_second
#print axioms R12.E12C.Reader.response_is_eq4
#print axioms R12.E12C.Reader.gradient_coefficient
#print axioms R12.E12C.Reader.ground_exists
#print axioms R12.E12C.Reader.big_exists