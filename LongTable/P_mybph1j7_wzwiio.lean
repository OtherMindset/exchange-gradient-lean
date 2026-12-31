import LongTable.P_mybox29j_xsayfi
import LongTable.P_mybok3b9_8g6dj6

/-!
Exchange gradient, Yukawa screening: the wave-vector-first value `M(m)` of the gradient coefficient in closed
form, and the scale on which the convergence `k → 0` fails to be uniform in the screening `m`.

`ν(k,m)` is the coefficient of `R12.E12C.Reader.gradient_coefficient` (#myb5v7uu-m61s2n), from the responses
`X1`, `X0` of the box determinants. Proved here:
`M(m) = lim ν(k,m)`, `k → 0+`, equals `-(8/9)(b(m) + Iloc(m)/6)` for `0 < m < 1`, and `M(m) → 7/81`;
along `k = c m`, `m → 0+`, the difference `ν(cm,m) - M(m)` tends to `nuRay c - 7/81`, which lies between
`c²/405 - c⁴/1890` and `c²/405`.
Note: `M(m)` is not `(12 - 72 b(m))/81`; the relation `81ν = 12 - 72K` holds only in the joint limit, and at
fixed `m` the two differ by `(4/27)(Iloc(m) + 1)`.
`b` is the `k²` coefficient of the response (#mybox29j-xsayfi), `nuRay` the ray value (#mybok3b9-8g6dj6).
Not proved here: an expansion of `ν(k,m) - M(m)` in `k` at fixed `m`, or an upper bound uniform in `m`.
The definitions in the statements are written out and proved equal to the imported ones.
-/

set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate Matrix

namespace R17.Z17C.Final

/-! ### The determinants and their responses (#myb5v7uu-m61s2n) -/

abbrev Mom := (ℝ × ℝ) × ℝ
abbrev Z := ℤ × ℤ × ℤ
def nsq (p : Mom) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
def pt (L : ℝ) (a : Z) : Mom := ((2 * π / L * a.1, 2 * π / L * a.2.1), 2 * π / L * a.2.2)
def v (m : ℝ) (p : Mom) : ℝ := 4 * π / (nsq p + m ^ 2)

variable (B : Finset Z) (L : ℝ) (Mw : ℕ)

/-- `p²/2 + ε · 2cos(k z)`, `k = 2π Mw/L`, in the plane waves `B`. -/
def H (ε : ℝ) : Matrix B B ℂ := fun a b =>
  (if a = b then ((nsq (pt L a) / 2 : ℝ) : ℂ) else 0)
    + ε * if (b : Z) = (a : Z) + (0, 0, (Mw : ℤ)) ∨ (a : Z) = (b : Z) + (0, 0, (Mw : ℤ)) then 1 else 0
/-- One-spin density matrix of a determinant of lowest energy of `H ε`. -/
def Ground (ε : ℝ) (γ : Matrix B B ℂ) : Prop :=
  let N := (Finset.univ.filter fun a : B => nsq (pt L a) < 1).card
  γ.IsHermitian ∧ γ * γ = γ ∧ γ.trace = N ∧ ∀ γ' : Matrix B B ℂ, γ'.IsHermitian → γ' * γ' = γ' →
    γ'.trace = N → (H B L Mw ε * γ).trace.re ≤ (H B L Mw ε * γ').trace.re
/-- Exchange energy per volume, two spins. -/
def Ex (m : ℝ) (γ : Matrix B B ℂ) : ℝ :=
  -(1 / L ^ 3) ^ 2 * (∑ a : B, ∑ b : B, ∑ c : B, ∑ d : B,
    if (a : Z) - (c : Z) = (b : Z) - (d : Z) then (v m (pt L a - pt L c) : ℂ) * (γ a b * conj (γ c d)) else 0).re
/-- The density has the term `2 rho cos(k z)`. -/
def rho (γ : Matrix B B ℂ) : ℂ :=
  2 / (L : ℂ) ^ 3 * ∑ a : B, ∑ b : B, if (b : Z) = (a : Z) + (0, 0, (Mw : ℤ)) then γ a b else 0
def Big : Prop := ∀ a : Z, nsq (pt L a) < 1 →
  a ∈ B ∧ a + (0, 0, (Mw : ℤ)) ∈ B ∧ a - (0, 0, (Mw : ℤ)) ∈ B
def Expands (m E D : ℝ) : Prop :=
  ∀ γ : ℝ → Matrix B B ℂ, (∀ ε, Ground B L Mw ε (γ ε)) →
    Tendsto (fun ε => (Ex B L m (γ ε) - Ex B L m (γ 0)) / ε ^ 2) (𝓝[≠] 0) (𝓝 E) ∧
    Tendsto (fun ε : ℝ => rho B L Mw (γ ε) / ε) (𝓝[≠] 0) (𝓝 (D : ℂ))
/-- `X1`, `X0` are the infinite-volume responses at wave number `k`, screening `m`. -/
def Response (k m X1 X0 : ℝ) : Prop :=
  ∀ B : ℕ → Finset Z, (∀ j, 0 < j → Big (B j) (2 * π * j / k) j) → ∃ E D : ℕ → ℝ,
    (∀ j, 0 < j → Expands (B j) (2 * π * j / k) j m (E j) (D j)) ∧
    Tendsto E atTop (𝓝 X1) ∧ Tendsto D atTop (𝓝 X0)

theorem Response_eq : Response = R12.E12C.Reader.Response := rfl

/-! ### The closed forms -/

/-- the `k²` coefficient of the static exchange response at screening `m` -/
def b (y : ℝ) : ℝ := (40 - 6 * y ^ 2 - 3 * y ^ 4) / (36 * (y ^ 2 + 4) ^ 2) + y ^ 2 / 48 * log (1 + 4 / y ^ 2)
/-- the response at `k → 0` -/
def Iloc (m : ℝ) : ℝ := -1 + m ^ 2 / 4 * log (1 + 4 / m ^ 2)
/-- the wave-vector-first value of the gradient coefficient -/
def M (m : ℝ) : ℝ := -(8 / 9) * (b m + Iloc m / 6)
/-- the coefficient along `k = c m`, `m → 0+` -/
def nuRay (c : ℝ) : ℝ :=
  (12 - 72 * (1 / 36 + 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 / (1 + c ^ 2 * t ^ 2))) / 81

theorem nuRay_eq : nuRay = R16.Y16C.Speed.nuRay := rfl
theorem b_eq : b = R16.Y16B.Final.b := rfl
theorem Iloc_eq : Iloc = R11.E11.Final.Iloc := rfl

theorem M_tendsto : Tendsto M (𝓝[>] 0) (𝓝 (7 / 81)) := by
  have B : Tendsto b (𝓝[>] 0) (𝓝 (5 / 72)) := R3.E3B.Reg.b_tendsto
  have z : Tendsto (fun m : ℝ => m ^ 2 / 4 * log (1 + 4 / m ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (g := fun m => m) ?_ ?_
      ((continuous_id.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with m (m0 : 0 < m)
      have : 0 ≤ log (1 + 4 / m ^ 2) := log_nonneg (by
        have : 0 ≤ 4 / m ^ 2 := by positivity
        linarith)
      positivity
    · filter_upwards [self_mem_nhdsWithin] with m (m0 : 0 < m)
      have h1 : log (1 + 4 / m ^ 2) ≤ 2 * log (1 + 2 / m) := by
        have : log ((1 + 2 / m) ^ 2) = 2 * log (1 + 2 / m) := by rw [log_pow]; norm_num
        rw [← this]
        refine log_le_log (by positivity) ?_
        have : (1 + 2 / m) ^ 2 = 1 + 4 / m ^ 2 + 4 / m := by field_simp; ring
        rw [this]
        have : 0 ≤ 4 / m := by positivity
        linarith
      have h2 : log (1 + 2 / m) ≤ 2 / m := by
        have := log_le_sub_one_of_pos (show 0 < 1 + 2 / m by positivity)
        linarith
      have h3 : log (1 + 4 / m ^ 2) ≤ 4 / m := by
        have e4 : 4 / m = 2 * (2 / m) := by ring
        linarith
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      field_simp
  have I : Tendsto Iloc (𝓝[>] 0) (𝓝 (-1)) := by
    have := z.const_add (-1)
    rw [add_zero] at this
    exact this
  have h := (B.add (I.div_const 6)).const_mul (-(8 / 9))
  rw [show -(8 / 9) * (5 / 72 + -1 / 6) = (7 / 81 : ℝ) by norm_num] at h
  exact h

/-- **The response along `k = c m`**: the limit of its `k²` coefficient minus `b(m)`. -/
theorem response_ray {c : ℝ} (c0 : 0 < c) :
    Tendsto (fun m => (R11.E11.Final.resp (c * m) m - Iloc m) / (c * m) ^ 2 - b m) (𝓝[>] 0)
      (𝓝 (9 / 8 * (7 / 81 - nuRay c))) := by
  have r : Tendsto (fun m => R11.E11.Final.K (c * m) m) (𝓝[>] 0) (𝓝 (R3.E3L.Ray.F c)) :=
    R14.E14C.Reg.yukawa_ray c0
  have B : Tendsto b (𝓝[>] 0) (𝓝 (5 / 72)) := R3.E3B.Reg.b_tendsto
  have h := r.sub B
  have e : R3.E3L.Ray.F c - 5 / 72 = 9 / 8 * (7 / 81 - nuRay c) := by
    rw [nuRay_eq]; unfold R16.Y16C.Speed.nuRay; ring
  rw [e] at h
  exact h

/-- **The wave-vector-first value in closed form, and the non-uniformity at `k` of order `m`.** -/
theorem wave_first (X1 X0 : ℝ → ℝ → ℝ)
    (hX : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k m (X1 k m) (X0 k m)) :
    ∃ κ₀ : ℝ → ℝ,
    (∀ m, 0 < m → m < 1 → Tendsto (fun k => X1 k m / X0 k m ^ 2) (𝓝[>] 0) (𝓝 (κ₀ m))) ∧
    ∀ ν : ℝ → ℝ → ℝ, (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m →
      -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4) = (X1 k m / X0 k m ^ 2 - κ₀ m) / 4) →
    (∀ m, 0 < m → m < 1 → Tendsto (fun k => ν k m) (𝓝[>] 0) (𝓝 (M m))) ∧
    (∀ c : ℝ, 0 < c → Tendsto (fun m => ν (c * m) m - M m) (𝓝[>] 0) (𝓝 (nuRay c - 7 / 81)) ∧
      c ^ 2 / 405 - c ^ 4 / 1890 ≤ nuRay c - 7 / 81 ∧ nuRay c - 7 / 81 ≤ c ^ 2 / 405) ∧
    (∀ c : ℝ, 0 < c → c ≤ 1 → ∀ᶠ m in 𝓝[>] (0:ℝ),
      c ^ 2 / 600 < ν (c * m) m - M m ∧ ν (c * m) m - M m < c ^ 2 / 400) ∧
    ¬ (∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ k m : ℝ, 0 < k → k < δ → 0 < m → m < δ → |ν k m - M m| < ε) := by
  rw [Response_eq] at hX
  obtain ⟨κ₀, hκ, h⟩ := R16.Y16C.Speed.ray_nu X1 X0 hX
  refine ⟨κ₀, hκ, fun ν hν => ?_⟩
  have p := pi_pos
  have e : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → X1 k m / X0 k m ^ 2 = R12.E12C.Grad.Kx k m := fun k m a b c => by
    have h := R12.E12C.Reader.response_uniq a (hX k m a b c) (R12.E12C.Reader.response_val a b c)
    rw [h.1, h.2]; rfl
  have sm : ∀ᶠ k in 𝓝[>] (0:ℝ), k ∈ Ioo (0:ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have kap : ∀ m, 0 < m → m < 1 → κ₀ m = π * Iloc m := fun m m0 m1 => by
    refine tendsto_nhds_unique ((hκ m m0 m1).congr' ?_) (R12.E12C.Grad.kernel_local m0 m1)
    filter_upwards [sm] with k hk using e k m hk.1 hk.2.le m0
  have first : ∀ m, 0 < m → m < 1 → Tendsto (fun k => ν k m) (𝓝[>] 0) (𝓝 (M m)) := by
    intro m m0 m1
    have R : Tendsto (fun k => (R11.E11.Final.resp k m - Iloc m) / k ^ 2) (𝓝[>] 0) (𝓝 (b m)) :=
      (R16.Y16B.Final.response_coefficient m0).2
    have f2 : Tendsto (fun k => (R3.E3L.SmallK.f (k / 2) - 1) / k ^ 2) (𝓝[>] 0) (𝓝 (-(1 / 12))) :=
      R3.E3L.SmallK.f_lim
    have f1 : Tendsto (fun k => R3.E3L.SmallK.f (k / 2)) (𝓝[>] 0) (𝓝 1) :=
      R15.X15D.Resp.f_two.lim
    have F : Tendsto (fun k => R3.E3L.SmallK.f (k / 2) * R3.E3L.SmallK.f (k / 2)) (𝓝[>] 0) (𝓝 1) := by
      simpa using f1.mul f1
    have G := f2.mul (f1.add_const 1)
    have T := ((R.sub (G.const_mul (Iloc m))).div F one_ne_zero).const_mul (-(8 / 9))
    rw [show -(8 / 9) * ((b m - Iloc m * (-(1 / 12) * (1 + 1))) / 1) = M m by unfold M; ring] at T
    refine T.congr' ?_
    filter_upwards [sm, F.eventually_ne one_ne_zero] with k hk F0
    obtain ⟨k0, k1⟩ := hk
    have h := hν k m k0 k1.le m0
    rw [e k m k0 k1.le m0, kap m m0 m1, R12.E12C.Grad.Kx_eq k0 k1.le, ← R15.X15D.Resp.f_eq k0 k1.le] at h
    simp only [Pi.div_apply]
    set f := R3.E3L.SmallK.f (k / 2) with hf
    have f0 : f ≠ 0 := fun z => F0 (by rw [z, mul_zero])
    have h' : R11.E11.Final.resp k m / f ^ 2 - Iloc m = -(9 / 8) * ν k m * k ^ 2 := by
      have : π * ((R11.E11.Final.resp k m / f ^ 2 - Iloc m) + 9 / 8 * ν k m * k ^ 2) = 0 := by
        linear_combination -4 * h
      have := (mul_eq_zero.1 this).resolve_left p.ne'
      linarith
    rw [div_sub' (pow_ne_zero 2 f0), div_eq_iff (pow_ne_zero 2 f0)] at h'
    have k2 : k ^ 2 ≠ 0 := (pow_pos k0 2).ne'
    have r : R11.E11.Final.resp k m = f ^ 2 * Iloc m + -(9 / 8) * ν k m * k ^ 2 * f ^ 2 := by
      linear_combination h'
    rw [r]
    field_simp
    ring
  have ray : ∀ c : ℝ, 0 < c → Tendsto (fun m => ν (c * m) m - M m) (𝓝[>] 0) (𝓝 (nuRay c - 7 / 81)) ∧
      c ^ 2 / 405 - c ^ 4 / 1890 ≤ nuRay c - 7 / 81 ∧ nuRay c - 7 / 81 ≤ c ^ 2 / 405 := fun c c0 =>
    ⟨(h ν hν c c0).sub M_tendsto, R16.Y16C.Speed.nu_near c⟩
  have both : ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ᶠ m in 𝓝[>] (0:ℝ),
      c ^ 2 / 600 < ν (c * m) m - M m ∧ ν (c * m) m - M m < c ^ 2 / 400 := by
    intro c c0 c1
    obtain ⟨t, lo, up⟩ := ray c c0
    have c2 : 0 < c ^ 2 := pow_pos c0 2
    have c4 : c ^ 4 ≤ c ^ 2 := pow_le_pow_of_le_one c0.le c1 (by norm_num)
    exact (t.eventually_const_lt (by linarith)).and (t.eventually_lt_const (by linarith))
  refine ⟨first, ray, both, fun U => ?_⟩
  obtain ⟨δ, δ0, u⟩ := U (1 / 600) (by norm_num)
  have s : ∀ᶠ m in 𝓝[>] (0:ℝ), m ∈ Ioo (0:ℝ) δ := Ioo_mem_nhdsGT δ0
  obtain ⟨m, h1, h2⟩ := ((both 1 one_pos le_rfl).and s).exists
  have := u (1 * m) m (by simpa using h2.1) (by simpa using h2.2) h2.1 h2.2
  have := (abs_lt.1 this).2
  have := h1.1
  linarith

/-! ### Witnesses and known values -/

theorem response_ray_nonvacuous : ∃ c : ℝ, 0 < c := ⟨1, one_pos⟩

theorem wave_first_nonvacuous : ∃ X1 X0 : ℝ → ℝ → ℝ,
    ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k m (X1 k m) (X0 k m) :=
  ⟨_, _, fun _ _ => R12.E12C.Reader.response_val⟩

/-- At `c = 1`: the difference of `k²` coefficients tends to `1/36 + (5/2 - π/2 - ln 2)/6 - 5/72`. -/
theorem response_ray_instance :
    Tendsto (fun m => (R11.E11.Final.resp (1 * m) m - Iloc m) / (1 * m) ^ 2 - b m) (𝓝[>] 0)
      (𝓝 (1 / 36 + (5 / 2 - π / 2 - log 2) / 6 - 5 / 72)) := by
  have r : Tendsto (fun m => R11.E11.Final.K (1 * m) m) (𝓝[>] 0)
      (𝓝 (1 / 36 + (5 / 2 - π / 2 - log 2) / 6)) := by
    have h : Tendsto (fun m => R11.E11.Final.K (1 * m) m) (𝓝[>] 0) (𝓝 (R3.E3L.Ray.F 1)) :=
      R14.E14C.Reg.yukawa_ray one_pos
    have e : R3.E3L.Ray.F 1 = 1 / 36 + (5 / 2 - π / 2 - log 2) / 6 := by
      have a := R14.E14C.Reg.Phi_yuk 1
      have c := R14.E14C.Reg.Phi_yuk_one
      rw [a] at c
      exact c
    rwa [e] at h
  have B : Tendsto b (𝓝[>] 0) (𝓝 (5 / 72)) := R3.E3B.Reg.b_tendsto
  exact r.sub B

/-- For the responses of the determinants: `M(m)` is the limit at fixed `m`, and on `k = m/2` the coefficient
stays at least `1/2400` above it. -/
theorem wave_first_instance : ∃ ν : ℝ → ℝ → ℝ,
    (∀ m, 0 < m → m < 1 → Tendsto (fun k => ν k m) (𝓝[>] 0) (𝓝 (M m))) ∧
    ∀ᶠ m in 𝓝[>] (0:ℝ), (1 / 2 : ℝ) ^ 2 / 600 < ν (1 / 2 * m) m - M m := by
  obtain ⟨κ₀, -, h⟩ := wave_first _ _ fun _ _ => R12.E12C.Reader.response_val
  have H := h (fun k m => -(8 / (9 * π)) *
    ((R11.E11.Final.resp k m / π ^ 3 / R12.E12C.Grad.Pi0 k ^ 2 - κ₀ m) / k ^ 2))
    fun k m k0 _ _ => by have := pi_pos; field_simp; ring
  exact ⟨_, H.1, (H.2.2.1 (1 / 2) (by norm_num) (by norm_num)).mono fun _ h => h.1⟩

end R17.Z17C.Final
end

#check @R17.Z17C.Final.M_tendsto
#check @R17.Z17C.Final.response_ray
#check @R17.Z17C.Final.wave_first
#print axioms R17.Z17C.Final.M_tendsto
#print axioms R17.Z17C.Final.response_ray
#print axioms R17.Z17C.Final.wave_first
#print axioms R17.Z17C.Final.response_ray_instance
#print axioms R17.Z17C.Final.wave_first_instance