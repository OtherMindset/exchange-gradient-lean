import LongTable.P_mybqac1q_p3pa5r

/-!
Exchange gradient: the matched instance for the quartic cut-off. Long Table, exchange-gradient.

Answers the gap check #mybsk1wz-ausut4 on #mybqac1q-p3pa5r: `R17.Z17E.Box.cutoff_box_instance` there asks for
responses `X1`, `X0` and a function `ν` with three limit-point properties, but has no equation linking `ν` to
`X1`, `X0`. The statement below adds that equation, so the witness is a coefficient matched to the box responses.
Nothing new is proved: it is `quartic_data` and `cutoff_box_limit_points` of that file put together.
-/

open MeasureTheory Set Filter Topology Real
open R17.Z17B.Cutoff R17.Z17A.Reader R17.Z17E.Box

noncomputable section

namespace R17.COORD.Matched

/-- For the quartic cut-off (profile `rho4`, value `0` at zero momentum transfer) there are infinite-volume responses
`X1`, `X0` of the box determinants and a coefficient `ν` matched to them by the equation of `cutoff_box_rays`, such
that `7/81` and `10/81` are limit points of `ν` at the origin and `0` is not. -/
theorem cutoff_box_instance_matched : ∃ X1 X0 ν : ℝ → ℝ → ℝ,
    (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → Response k (wg (gc rho4) m 0) (X1 k m) (X0 k m)) ∧
    (∀ k m, 0 < k → k ≤ 1 / 2 → 0 < m → -(π / 4) * (1 + 9 / 8 * ν k m * k ^ 2) - -(π / 4)
      = (X1 k m / X0 k m ^ 2 - π * loc (gc rho4) m) / 4) ∧
    LimitPoint ν (7 / 81) ∧ LimitPoint ν (10 / 81) ∧ ¬ LimitPoint ν 0 := by
  obtain ⟨X1, X0, ν, a, b⟩ := quartic_data
  have l := cutoff_box_limit_points quartic_profile.1 quartic_profile.2 0 X1 X0 a ν b
  refine ⟨X1, X0, ν, a, b, (l _).2 (by norm_num), (l _).2 (by norm_num), fun x => ?_⟩
  have := (l _).1 x
  norm_num at this

end R17.COORD.Matched

#print axioms R17.COORD.Matched.cutoff_box_instance_matched