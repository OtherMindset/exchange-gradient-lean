import LongTable.P_myb43i2l_d2o0wy
import LongTable.P_mybk61ol_cbirjj

/-!
Exchange gradient: a known case of `R11.E11.Final.response_sector` (#myb43i2l-d2o0wy).

The case is `k = 1/2`, sector `Im w ≥ |w|/2`. For each screening `m > 0` the theorem gives the limit `S m`
of `π³ Pi1 (1/2) m w` in the sector. Two ends of `S` are known: `m² S m → -2 f²` as `m → ∞`, with
`f = 1/2 + (15/16) ln (5/3)`; and `S m → I (1/2)` as `m → 0+`, the closed form (#mybk61ol-cbirjj), which lies
within `1/240` of `-143/144`. `Pi1` is defined in #myb43i2l-d2o0wy and `I` in #mybk61ol-cbirjj.
Nothing here is new mathematics.
-/

noncomputable section
open MeasureTheory Set Filter Topology Real

namespace R16.W16.SectorCase

open R11.E11.Final (Pi1)
open R14.E14D.Bare (I)

theorem response_sector_instance : ∃ S : ℝ → ℝ,
    (∀ m : ℝ, 0 < m → Tendsto (fun w => (π : ℂ) ^ 3 * Pi1 (1 / 2) m w)
      (𝓝[{w : ℂ | 0 < w.im ∧ 1 / 2 * ‖w‖ ≤ w.im}] 0) (𝓝 (S m : ℂ))) ∧
    Tendsto (fun m => m ^ 2 * S m) atTop (𝓝 (-(2 * (1 / 2 + 15 / 16 * log (5 / 3)) ^ 2))) ∧
    Tendsto S (𝓝[>] 0) (𝓝 (I (1 / 2))) ∧ |I (1 / 2) + 143 / 144| ≤ 1 / 240 := by
  have k0 : (0:ℝ) < 1 / 2 := by norm_num
  refine ⟨fun m => ∫ y in (0:ℝ)..(2 + 1 / 2) ^ 2, R11.E11.Final.T (1 / 2) y / (y + m ^ 2),
    fun m m0 => R11.E11.Final.response_sector (k := 1 / 2) (m := m) (κ := 1 / 2) k0 le_rfl m0
      (by norm_num), ?_, ?_, ?_⟩
  · refine R11.E11.Final.response_eq_instance.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m m0
    rw [R11.E11.Final.response_eq k0 le_rfl m0]
  · have h : Tendsto (fun m : ℝ => ∫ y in (0:ℝ)..(2 + 1 / 2) ^ 2,
        R11.E11.Final.T (1 / 2) y / (y + m ^ 2)) (𝓝[>] 0)
        (𝓝 (∫ y in (0:ℝ)..(2 + 1 / 2) ^ 2, R11.E11.Final.T (1 / 2) y / y)) :=
      (R14.E14D.Bare.bare_value (k := 1 / 2) k0 le_rfl).2
    have e : (∫ y in (0:ℝ)..(2 + 1 / 2) ^ 2, R11.E11.Final.T (1 / 2) y / y) = I (1 / 2) :=
      R14.E14D.Bare.density_closed (k := 1 / 2) k0 le_rfl
    rwa [e] at h
  · have ne := R14.E14D.Bare.uhp_ne
    have closed := R14.E14D.Bare.bare_closed (k := 1 / 2) k0 le_rfl
    obtain ⟨L, hL, bound⟩ := R14.E14D.Bare.bare_closed_instance
    have e : (L : ℂ) = (I (1 / 2) : ℂ) := tendsto_nhds_unique hL closed
    rwa [Complex.ofReal_injective e] at bound

end R16.W16.SectorCase
end

#check @R16.W16.SectorCase.response_sector_instance
#print axioms R16.W16.SectorCase.response_sector_instance