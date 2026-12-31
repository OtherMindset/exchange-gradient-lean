import LongTable.P_mybplmig_5vf3ec
import LongTable.P_mybq5bjk_ki7qoh

/-!
Exchange gradient: cutoff regulators in the box determinants. Long Table, exchange-gradient.

Imports #mybq5bjk-ki7qoh (box determinants, interaction `4π g(|p|²/m²)/|p|²`, general `g`),
#mybpj704-5o0jvv and #mybplmig-5vf3ec (cutoff regulators). `R17.Z17A.Reader.Response k w X1 X0`
says `X1`, `X0` are the infinite-volume second-order exchange and density responses of the box ground
determinants at wave number `k` for the interaction `w`.
That `4π gc ρ (q²/m²)/q²`, `m = 1/R`, is the Fourier transform of `χ(u/R)/u` (`ρ = -χ'`) stays on
paper (#mybodqdd-kvzpm6): the determinants here use `4π gc ρ (q²/m²)/q²` itself.
Units: `ħ = m_e = e² = k_F = 1`.
-/

open MeasureTheory Set Filter Topology Real
open R17.Z17B.Cutoff R17.Z17A.Reader

noncomputable section

set_option maxHeartbeats 800000

namespace R17.Z17E.Box

/-- The definitions in the statements, written out. -/
theorem defs :
    (∀ ρ s, gc ρ s = 1 - ∫ u in Ioi 0, ρ u * cos (√s * u)) ∧
    (∀ a, W a = ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * cos (a * t)) ∧
    (∀ u, rho4 u = 4 * u ^ 3 * exp (-u ^ 4)) ∧
    (∀ g m c p, wg g m c p = if p = 0 then c else 4 * π * g (nsq p / m ^ 2) / nsq p) ∧
    (∀ g m, loc g m = -(1 / 4) * ∫ y in (0 : ℝ)..4, g (y / m ^ 2)) ∧
    (∀ g c, Phi g c = 1 / 36 + 1 / 6 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (1 - g (c ^ 2 * t ^ 2))) ∧
    (∀ ν x, LimitPoint ν x ↔ ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k m : ℝ,
      0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧ |ν k m - x| < ε) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => Iff.rfl⟩

/-- `gc ρ` satisfies the hypotheses on `g` of the box theorems. -/
theorem cutoff_continuous {ρ : ℝ → ℝ} (h : Profile ρ) :
    ContinuousOn (gc ρ) (Ici 0) ∧ gc ρ 0 = 0 ∧ (∃ B : ℝ, ∀ s, 0 ≤ s → |gc ρ s| ≤ B) ∧
      Regulator (gc ρ) :=
  ⟨(continuous_const.sub ((cos_cont h.1).comp continuous_sqrt)).continuousOn,
    by simp [gc, h.2.1], (cutoff_regulator h).1.2.1, (cutoff_regulator h).1⟩

/-- **The coefficient of the box determinants along rays**, for a cutoff regulator. -/
theorem cutoff_box_rays {ρ : ℝ → ℝ} (h : Profile ρ) (c : ℝ) (X1 X0 : ℝ → ℝ → ℝ)
    (hX : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k (wg (gc ρ) m c) (X1 k m) (X0 k m))
    (ν : ℝ → ℝ → ℝ) (hν : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m →
      -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4)
        = (X1 k m / X0 k m ^ 2 - π * loc (gc ρ) m) / 4)
    {r : ℝ} (r0 : 0 < r) :
    Tendsto (fun m => ν (r * m) m) (𝓝[>] 0)
      (𝓝 ((10 - 12 * ∫ u in Ioi 0, ρ u * W (r * u)) / 81)) := by
  obtain ⟨a, -, -, d⟩ := cutoff_continuous h
  have t := ((gradient_coefficient a d c X1 X0 hX).2 ν hν).1 r r0
  have e : Phi (gc ρ) r = 1 / 36 + 1 / 6 * ∫ u in Ioi 0, ρ u * W (r * u) :=
    cutoff_formula h.1 h.2.1 r0.le
  rw [e] at t
  convert t using 2
  ring

/-- **The limit points** for a decreasing cutoff: exactly `[7/81, 10/81]`. -/
theorem cutoff_box_limit_points {ρ : ℝ → ℝ} (h : Profile ρ) (pos : ∀ u, 0 < u → 0 ≤ ρ u) (c : ℝ)
    (X1 X0 : ℝ → ℝ → ℝ)
    (hX : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k (wg (gc ρ) m c) (X1 k m) (X0 k m))
    (ν : ℝ → ℝ → ℝ) (hν : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m →
      -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4)
        = (X1 k m / X0 k m ^ 2 - π * loc (gc ρ) m) / 4) (x : ℝ) :
    LimitPoint ν x ↔ 7 / 81 ≤ x ∧ x ≤ 10 / 81 := by
  obtain ⟨a, -, -, d⟩ := cutoff_continuous h
  have cl : closure (Phi (gc ρ) '' Ioi 0) = Icc (1 / 36) (5 / 72) := by
    ext y
    have l := R14.E14C.Reg.limit_points (cutoff_regulator h).1 (x := y)
    exact l.symm.trans ((cutoff_limit_points h pos).1 y)
  rw [((gradient_coefficient a d c X1 X0 hX).2 ν hν).2.1 x, cl]
  constructor
  · rintro ⟨y, ⟨y1, y2⟩, rfl⟩
    constructor <;> linarith
  · intro ⟨x1, x2⟩
    exact ⟨(12 - 81 * x) / 72, ⟨by linarith, by linarith⟩, by ring⟩

/-- **The quartic cutoff** `χ(s) = exp(-s⁴)`: the ray values as a power series. -/
theorem quartic_box_series (c : ℝ) (X1 X0 : ℝ → ℝ → ℝ)
    (hX : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k (wg (gc rho4) m c) (X1 k m) (X0 k m))
    (ν : ℝ → ℝ → ℝ) (hν : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m →
      -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4)
        = (X1 k m / X0 k m ^ 2 - π * loc (gc rho4) m) / 4)
    {r : ℝ} (r0 : 0 < r) :
    Summable (fun n : ℕ => (-1) ^ n * r ^ (2 * n) * Gamma (n / 2 + 1) / (Nat.factorial (2 * n + 4) : ℝ)) ∧
    Tendsto (fun m => ν (r * m) m) (𝓝[>] 0) (𝓝 ((10 - 72 *
      ∑' n : ℕ, (-1) ^ n * r ^ (2 * n) * Gamma (n / 2 + 1) / (Nat.factorial (2 * n + 4) : ℝ)) / 81)) := by
  have s := R17.Z17B.Series.quartic_series r0.le
  refine ⟨s.summable, ?_⟩
  have t := cutoff_box_rays quartic_profile.1 c X1 X0 hX ν hν r0
  have e : R14.E14C.Reg.Phi (gc rho4) r = 1 / 36 + 1 / 6 * ∫ u in Ioi 0, rho4 u * W (r * u) :=
    cutoff_formula quartic_profile.1.1 quartic_profile.1.2.1 r0.le
  rw [s.tsum_eq, e]
  convert t using 2
  ring

/-! ### Witnesses and a known case -/

/-- Responses and a matched coefficient exist for the quartic regulator. -/
theorem quartic_data : ∃ X1 X0 ν : ℝ → ℝ → ℝ,
    (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k (wg (gc rho4) m 0) (X1 k m) (X0 k m)) ∧
    (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4)
      = (X1 k m / X0 k m ^ 2 - π * loc (gc rho4) m) / 4) := by
  obtain ⟨a, -, b, -⟩ := cutoff_continuous quartic_profile.1
  have R : ∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → ∃ p : ℝ × ℝ,
      Response k (wg (gc rho4) m 0) p.1 p.2 := fun k m k0 k1 _ =>
    ⟨(_, _), response_val a b k0 k1 0⟩
  classical
  let p : ℝ → ℝ → ℝ × ℝ := fun k m =>
    if h : 0 < k ∧ k ≤ 1 / 2 ∧ 0 < m then (R k m h.1 h.2.1 h.2.2).choose else 0
  refine ⟨fun k m => (p k m).1, fun k m => (p k m).2,
    fun k m => -(8 * ((p k m).1 / (p k m).2 ^ 2 - π * loc (gc rho4) m)) / (9 * π * k ^ 2),
    fun k m k0 k1 m0 => ?_, fun k m k0 _ _ => ?_⟩
  · have q : p k m = (R k m k0 k1 m0).choose := dif_pos ⟨k0, k1, m0⟩
    simp only [q]
    exact (R k m k0 k1 m0).choose_spec
  · have := pi_pos
    field_simp
    ring

theorem cutoff_continuous_nonvacuous : ∃ ρ : ℝ → ℝ, Profile ρ := ⟨rho4, quartic_profile.1⟩

theorem cutoff_box_rays_nonvacuous : ∃ (ρ : ℝ → ℝ) (c : ℝ) (X1 X0 ν : ℝ → ℝ → ℝ) (r : ℝ),
    Profile ρ ∧ (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k (wg (gc ρ) m c) (X1 k m) (X0 k m)) ∧
    (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4)
      = (X1 k m / X0 k m ^ 2 - π * loc (gc ρ) m) / 4) ∧ 0 < r := by
  obtain ⟨X1, X0, ν, a, b⟩ := quartic_data
  exact ⟨rho4, 0, X1, X0, ν, 1, quartic_profile.1, a, b, one_pos⟩

theorem cutoff_box_limit_points_nonvacuous : ∃ (ρ : ℝ → ℝ) (c : ℝ) (X1 X0 ν : ℝ → ℝ → ℝ) (_ : ℝ),
    Profile ρ ∧ (∀ u, 0 < u → 0 ≤ ρ u) ∧ (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k (wg (gc ρ) m c) (X1 k m) (X0 k m)) ∧
    (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4)
      = (X1 k m / X0 k m ^ 2 - π * loc (gc ρ) m) / 4) := by
  obtain ⟨X1, X0, ν, a, b⟩ := quartic_data
  exact ⟨rho4, 0, X1, X0, ν, 0, quartic_profile.1, quartic_profile.2, a, b⟩

theorem quartic_box_series_nonvacuous : ∃ (c : ℝ) (X1 X0 ν : ℝ → ℝ → ℝ) (r : ℝ),
    (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k (wg (gc rho4) m c) (X1 k m) (X0 k m)) ∧
    (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4)
      = (X1 k m / X0 k m ^ 2 - π * loc (gc rho4) m) / 4) ∧ 0 < r := by
  obtain ⟨X1, X0, ν, a, b⟩ := quartic_data
  exact ⟨0, X1, X0, ν, 1, a, b, one_pos⟩

/-- For the quartic cutoff there is a coefficient of the box determinants with `7/81` and `10/81`
among its limit points and `0` not. -/
theorem cutoff_box_instance : ∃ X1 X0 ν : ℝ → ℝ → ℝ,
    (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k (wg (gc rho4) m 0) (X1 k m) (X0 k m)) ∧
    LimitPoint ν (7 / 81) ∧ LimitPoint ν (10 / 81) ∧ ¬ LimitPoint ν 0 := by
  obtain ⟨X1, X0, ν, a, b⟩ := quartic_data
  have l := cutoff_box_limit_points quartic_profile.1 quartic_profile.2 0 X1 X0 a ν b
  refine ⟨X1, X0, ν, a, (l _).2 (by norm_num), (l _).2 (by norm_num), fun x => ?_⟩
  have := (l _).1 x
  norm_num at this

end R17.Z17E.Box

open R17.Z17E.Box
#check @cutoff_continuous
#check @cutoff_box_rays
#check @cutoff_box_limit_points
#check @quartic_box_series
#check @cutoff_box_instance
#print axioms defs
#print axioms cutoff_continuous
#print axioms cutoff_box_rays
#print axioms cutoff_box_limit_points
#print axioms quartic_box_series
#print axioms cutoff_box_instance