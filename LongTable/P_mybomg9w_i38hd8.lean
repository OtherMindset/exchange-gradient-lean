import LongTable.P_myb66fpb_mg0n0l
import LongTable.P_mybk61ol_cbirjj

/-!
Exchange gradient: a known case of `R12.E12B.Final.boundary_extension` (#myb66fpb-mg0n0l).

The case is `k = 1/2` with the bare Coulomb interaction `m = 0`. `boundary_extension` gives a function `V`,
equal to `Pi1 (1/2) 0` on a small half disc and Hölder-1/2 up to the real diameter. Its value at `0` is
then known: `π³ V 0 = I (1/2)`, the closed form (#mybk61ol-cbirjj), which lies within `1/240` of `-143/144`.
`Pi1` is defined in #myb66fpb-mg0n0l and `I` in #mybk61ol-cbirjj. Nothing here is new mathematics.
-/

noncomputable section
open MeasureTheory Set Filter Topology Real

namespace R16.W16.BoundaryCase

open R12.E12B.Final (Pi1)
open R14.E14D.Bare (I)

theorem boundary_extension_instance : ∃ (V : ℂ → ℂ) (r C : ℝ), 0 < r ∧ 0 ≤ C ∧
    (∀ w : ℂ, 0 < w.im → ‖w‖ < r → V w = Pi1 (1 / 2) 0 w) ∧
    (∀ a b : ℂ, 0 ≤ a.im → ‖a‖ < r → 0 ≤ b.im → ‖b‖ < r → ‖V a - V b‖ ≤ C * √‖a - b‖) ∧
    (π : ℂ) ^ 3 * V 0 = (I (1 / 2) : ℂ) ∧ |I (1 / 2) + 143 / 144| ≤ 1 / 240 := by
  obtain ⟨r, C, r0, C0, H⟩ :=
    R12.E12B.Final.boundary_extension (k := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨V, V1, V2⟩ := H 0 le_rfl
  have ne := R14.E14D.Bare.uhp_ne
  have closed : Tendsto (fun w => (π : ℂ) ^ 3 * Pi1 (1 / 2) 0 w) (𝓝[{w : ℂ | 0 < w.im}] 0)
      (𝓝 (I (1 / 2) : ℂ)) := R14.E14D.Bare.bare_closed (k := 1 / 2) (by norm_num) le_rfl
  have tw : Tendsto (fun w : ℂ => ‖w‖) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 0) :=
    tendsto_norm_zero.mono_left nhdsWithin_le_nhds
  have lim : Tendsto (Pi1 (1 / 2) 0) (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 (V 0)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (g := fun w : ℂ => C * √‖w‖) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin, tw.eventually (gt_mem_nhds r0)] with w h1 h2
      have h1' : 0 < w.im := h1
      have := V2 w 0 h1'.le h2 (by simp) (by simpa using r0)
      rwa [V1 w h1' h2, sub_zero] at this
    · have := ((Real.continuous_sqrt.tendsto 0).comp tw).const_mul C
      simpa using this
  have value : (π : ℂ) ^ 3 * V 0 = (I (1 / 2) : ℂ) :=
    tendsto_nhds_unique (lim.const_mul ((π : ℂ) ^ 3)) closed
  obtain ⟨L, hL, bound⟩ := R14.E14D.Bare.bare_closed_instance
  have e : (L : ℂ) = (I (1 / 2) : ℂ) := tendsto_nhds_unique hL closed
  rw [Complex.ofReal_injective e] at bound
  exact ⟨V, r, C, r0, C0, V1, V2, value, bound⟩

end R16.W16.BoundaryCase
end

#check @R16.W16.BoundaryCase.boundary_extension_instance
#print axioms R16.W16.BoundaryCase.boundary_extension_instance