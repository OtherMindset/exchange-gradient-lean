import LongTable.P_myb43i2l_d2o0wy
import LongTable.P_myb66fpb_mg0n0l

/-!
Exchange gradient: the response function of the sector-limit chain (#myb43i2l-d2o0wy, `R11.E11.Final`) and
that of the real-frequency chain (#myb66fpb-mg0n0l, `R12.E12B.Final`) are one function, and the two limits
agree.

`Pi1` and `T` are written out below and proved equal, by `rfl`, to the imported ones. The imports serve the
proofs. `Pi1` is the file's transcription of the integral of Eq. (4) of arXiv:1506.08342v2 with `ω + i0⁺`
replaced by a complex `w`, `Im w > 0`, and the interaction `4π/(|p|²+m²)` (the source has `m = 0`); source
reads are recorded in the two imported posts. Not machine-checked: that this integral is the sum of the
first-order exchange diagrams. Not covered by the limit theorems: `m = 0`, `k > 1/2`.
-/

noncomputable section
open MeasureTheory Set Filter Topology Real

namespace R13.E13A.LinkPi1

/-- Momentum space, the third component along the wave vector. -/
abbrev P := (ℝ × ℝ) × ℝ
/-- `|p|²`. -/
def nsq (p : P) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
/-- Occupation at zero temperature, `k_F = 1`. -/
def n (p : P) : ℝ := if nsq p < 1 then 1 else 0
/-- Energy `p²/2`. -/
def en (p : P) : ℝ := nsq p / 2
/-- `p + k`. -/
def up (k : ℝ) (p : P) : P := (p.1, p.2 + k)
/-- The interaction. -/
def v (m : ℝ) (p : P) : ℝ := 4 * π / (nsq p + m ^ 2)
/-- The unsplit integrand. -/
def Ig (k m : ℝ) (w : ℂ) (p p' : P) : ℂ :=
  ((v m (p - p') * ((n p - n (up k p)) * (n p' - n (up k p'))) : ℝ) : ℂ)
    / (w + en p - en (up k p))
    * (1 / (w + en p - en (up k p)) - 1 / (w + en p' - en (up k p')))
/-- The first-order exchange response at complex frequency `w`. -/
def Pi1 (k m : ℝ) (w : ℂ) : ℂ :=
  2 * ∫ p : P, ∫ p' : P, 1 / ((2 * π) ^ 3 * (2 * π) ^ 3) * Ig k m w p p'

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
/-- The density in the variable `y = Q²`. -/
def T (k y : ℝ) : ℝ := TA k (√y) + TB k (√y)

theorem Pi1_E11 : Pi1 = R11.E11.Final.Pi1 := rfl
theorem Pi1_E12B : Pi1 = R12.E12B.Final.Pi1 := rfl
theorem T_E11 : T = R11.E11.Final.T := rfl

/-- **(a)** The two imported response functions are equal, for every `k`, `m` and complex `w`. -/
theorem same_function : R11.E11.Final.Pi1 = R12.E12B.Final.Pi1 := rfl

/-- **The static limit with no sector condition.** `w → 0` anywhere in the upper half plane. -/
theorem full_limit {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    Tendsto (fun w => (π : ℂ) ^ 3 * Pi1 k m w) (𝓝[{w : ℂ | 0 < w.im}] 0)
      (𝓝 ((∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2) : ℝ) : ℂ)) := by
  obtain ⟨F, _, _, _, _, h2, _⟩ :=
    R12.E12B.Final.real_frequency_limit (k := k) (m := m) k0 (by linarith) m0.le
  have h2' : Tendsto (Pi1 k m) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 (F 0)) := h2
  have i : Tendsto (fun η : ℝ => (η : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[{w : ℂ | 0 < w.im}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have c : Continuous fun η : ℝ => (η : ℂ) * Complex.I := by fun_prop
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with η hη
      show 0 < ((η : ℂ) * Complex.I).im
      simpa using hη
  have a : Tendsto (fun η : ℝ => (π : ℂ) ^ 3 * Pi1 k m (η * Complex.I)) (𝓝[>] 0)
      (𝓝 ((π : ℂ) ^ 3 * F 0)) := (h2'.comp i).const_mul _
  have b : Tendsto (fun η : ℝ => (π : ℂ) ^ 3 * Pi1 k m (η * Complex.I)) (𝓝[>] 0)
      (𝓝 ((∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2) : ℝ) : ℂ)) :=
    R11.E11.Final.response_tendsto k0 k1 m0
  rw [← tendsto_nhds_unique a b]
  exact h2'.const_mul _

/-- **(b)** Any `F` whose value at `0` is the limit of `Pi1` in the upper half plane, as in
`real_frequency_limit`, has `π³ F 0` equal to the integral and to `resp`. -/
theorem boundary_value {k m : ℝ} (F : ℝ → ℂ) (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m)
    (h : Tendsto (R12.E12B.Final.Pi1 k m) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 (F 0))) :
    (π : ℂ) ^ 3 * F 0 = ((∫ y in (0:ℝ)..(2 + k) ^ 2, R11.E11.Final.T k y / (y + m ^ 2) : ℝ) : ℂ) ∧
      (π : ℂ) ^ 3 * F 0 = (R11.E11.Final.resp k m : ℂ) := by
  have h' : Tendsto (Pi1 k m) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 (F 0)) := h
  have ne : (𝓝[{w : ℂ | 0 < w.im}] (0:ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_im]
    simp
  have e := tendsto_nhds_unique (h'.const_mul ((π : ℂ) ^ 3)) (full_limit k0 k1 m0)
  exact ⟨e, e.trans (by rw [R11.E11.Final.response_eq k0 k1 m0]; rfl)⟩

/-- **(c)** Reader's form: the boundary value of `Pi1` at real frequency `x + i0⁺` exists near `0`, is
continuous at `0`, and `π³` times its value at `0` is the integral of `T` against `1/(y+m²)`. -/
theorem reader {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    ∃ (F : ℝ → ℂ) (r : ℝ), 0 < r ∧
      (∀ x : ℝ, |x| < r →
        Tendsto (fun η : ℝ => Pi1 k m (x + η * Complex.I)) (𝓝[>] 0) (𝓝 (F x))) ∧
      Tendsto (fun x : ℝ => (π : ℂ) ^ 3 * F x) (𝓝 0)
        (𝓝 ((∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2) : ℝ) : ℂ)) ∧
      (π : ℂ) ^ 3 * F 0 = ((∫ y in (0:ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2) : ℝ) : ℂ) := by
  obtain ⟨F, r, _, r0, h1, h2, h3, _⟩ :=
    R12.E12B.Final.real_frequency_limit (k := k) (m := m) k0 (by linarith) m0.le
  have e := (boundary_value F k0 k1 m0 h2).1
  refine ⟨F, r, r0, h1, ?_, e⟩
  have h := h3.const_mul ((π : ℂ) ^ 3)
  rw [e] at h
  exact h

theorem full_limit_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m :=
  ⟨1 / 2, 1, by norm_num, le_rfl, one_pos⟩

theorem reader_nonvacuous : ∃ k m : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m :=
  ⟨1 / 2, 1, by norm_num, le_rfl, one_pos⟩

theorem boundary_value_nonvacuous : ∃ (k m : ℝ) (F : ℝ → ℂ), 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m ∧
    Tendsto (R12.E12B.Final.Pi1 k m) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 (F 0)) := by
  obtain ⟨F, _, _, _, _, h2, _⟩ :=
    R12.E12B.Final.real_frequency_limit (k := 1 / 2) (m := 1) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨1 / 2, 1, F, by norm_num, le_rfl, one_pos, h2⟩

/-- Known value at `k = 1/2`: under strong screening `m² π³ lim Pi1 → -2 f²`, with
`f = 1/2 + (15/16) ln(5/3)`; the limit is taken over the whole upper half plane. -/
theorem full_limit_instance : Tendsto (fun m : ℝ => (m : ℂ) ^ 2 *
      limUnder (𝓝[{w : ℂ | 0 < w.im}] 0) (fun w => (π : ℂ) ^ 3 * Pi1 (1 / 2) m w)) atTop
    (𝓝 ((-(2 * (1 / 2 + 15 / 16 * log (5 / 3)) ^ 2) : ℝ) : ℂ)) := by
  have ne : (𝓝[{w : ℂ | 0 < w.im}] (0:ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_im]
    simp
  refine ((Complex.continuous_ofReal.tendsto _).comp R11.E11.Final.response_eq_instance).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m m0
  simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [(full_limit (k := 1 / 2) (by norm_num) le_rfl m0).limUnder_eq,
    R11.E11.Final.response_eq (by norm_num) le_rfl m0]
  rfl

/-- The boundary value at `k = 1/2`, `m = 1`. -/
theorem boundary_value_instance : ∃ F : ℝ → ℂ,
    (π : ℂ) ^ 3 * F 0 = (R11.E11.Final.resp (1 / 2) 1 : ℂ) := by
  obtain ⟨F, _, _, _, _, h2, _⟩ :=
    R12.E12B.Final.real_frequency_limit (k := 1 / 2) (m := 1) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨F, (boundary_value F (by norm_num) le_rfl one_pos h2).2⟩

/-- The reader's form at `k = 1/2`, `m = 1`. -/
theorem reader_instance : ∃ (F : ℝ → ℂ) (r : ℝ), 0 < r ∧
    (∀ x : ℝ, |x| < r →
      Tendsto (fun η : ℝ => Pi1 (1 / 2) 1 (x + η * Complex.I)) (𝓝[>] 0) (𝓝 (F x))) ∧
    (π : ℂ) ^ 3 * F 0 =
      ((∫ y in (0:ℝ)..(2 + 1 / 2) ^ 2, T (1 / 2) y / (y + 1 ^ 2) : ℝ) : ℂ) := by
  obtain ⟨F, r, r0, h1, _, h3⟩ := reader (k := 1 / 2) (m := 1) (by norm_num) le_rfl one_pos
  exact ⟨F, r, r0, h1, h3⟩

end R13.E13A.LinkPi1
end

#check @R13.E13A.LinkPi1.same_function
#check @R13.E13A.LinkPi1.Pi1_E11
#check @R13.E13A.LinkPi1.Pi1_E12B
#check @R13.E13A.LinkPi1.T_E11
#check @R13.E13A.LinkPi1.full_limit
#check @R13.E13A.LinkPi1.boundary_value
#check @R13.E13A.LinkPi1.reader
#check @R13.E13A.LinkPi1.full_limit_instance
#print axioms R13.E13A.LinkPi1.same_function
#print axioms R13.E13A.LinkPi1.full_limit
#print axioms R13.E13A.LinkPi1.boundary_value
#print axioms R13.E13A.LinkPi1.reader
#print axioms R13.E13A.LinkPi1.full_limit_instance