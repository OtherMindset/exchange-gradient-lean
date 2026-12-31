import LongTable.P_mya3wmr9_4r71cr
import LongTable.P_mya4egbt_lpwumx

/-!
Exchange gradient: the limit points of the coefficient `K(k,m)` at the origin of the quadrant
`k > 0, m > 0` are exactly `[1/36, 5/72]`. No hypothesis.

Every object in the statement is written out below (reader's form). The imports are needed by the
proofs only: `inner` from mya4egbt-lpwumx, `first` from mya3wmr9-4r71cr, and the reduction
R5.E5L.Red.limit_points_of_inner_first from my9l07au-ry4z4i.

Lean conventions: integrals are interval integrals, `log` and `√` are the real functions, and
`x / 0 = 0` (the integrands of `TA` at `s = 1` and of `TB` at `x = x'` are single points or a line,
of measure zero).

What is not machine-checked: that `T` is the density of the many-body exchange response, and that
`K` is the coefficient of that response (paper derivations, my9k48hn-zfau9z and my9k0svd-rbq8mb).
-/

open intervalIntegral MeasureTheory Set Filter Topology Real

noncomputable section

set_option maxHeartbeats 800000

namespace R6.E6LB.Final

/-! ### The objects, written out -/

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

/-- The density, in the variable `y = Q²`. -/
def T (k y : ℝ) : ℝ := TA k (√y) + TB k (√y)

/-- The screened response integral. -/
def I (k m : ℝ) : ℝ := ∫ y in (0 : ℝ)..(2 + k) ^ 2, T k y / (y + m ^ 2)

/-- The local term. -/
def Iloc (m : ℝ) : ℝ := -1 + m ^ 2 / 4 * log (1 + 4 / m ^ 2)

def K (k m : ℝ) : ℝ := (I k m - Iloc m) / k ^ 2

/-- `x` is a limit point of `K` at the origin from the quadrant `k > 0`, `m > 0`. -/
def LimitPoint (x : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k m : ℝ, 0 < k ∧ k < δ ∧ 0 < m ∧ m < δ ∧ |K k m - x| < ε

/-! ### Each agrees with the imported definition -/

theorem ell_eq : ell = R5.E5L.Sum.ell := rfl
theorem G_eq : G = R5.E5L.Sum.G := rfl
theorem TA_eq : TA = R5.E5L.Sum.TA := rfl
theorem R_eq : R = R5.E5L.Sum.R := rfl
theorem kap_eq : kap = R5.E5L.Sum.kap := rfl
theorem TB_eq : TB = R5.E5L.Sum.TB := rfl
theorem T_eq : T = R5.E5L.Sum.T := rfl
theorem K_eq : K = R4.E4L.Setup.K T := rfl

theorem limitPoint_iff (x : ℝ) :
    LimitPoint x ↔ MapClusterPt x R3.E3L.Ray.nq (fun p : ℝ × ℝ => K p.1 p.2) := by
  have b : (R3.E3L.Ray.nq).HasBasis (fun δ : ℝ => 0 < δ)
      (fun δ => Metric.ball ((0 : ℝ), (0 : ℝ)) δ ∩ Ioi 0 ×ˢ Ioi 0) :=
    Metric.nhdsWithin_basis_ball
  rw [(Metric.nhds_basis_ball (x := x)).mapClusterPt_iff_frequently]
  unfold LimitPoint
  refine forall₂_congr fun ε _ => ?_
  rw [b.frequently_iff]
  refine forall₂_congr fun δ _ => ?_
  constructor
  · rintro ⟨k, m, k0, kd, m0, md, h⟩
    refine ⟨(k, m), ⟨?_, k0, m0⟩, ?_⟩
    · rw [← ball_prod_same]
      exact ⟨by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos k0],
        by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos m0]⟩
    · rwa [Metric.mem_ball, Real.dist_eq]
  · rintro ⟨p, ⟨hb, q1, q2⟩, h⟩
    rw [← ball_prod_same] at hb
    obtain ⟨h1, h2⟩ := hb
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos q1] at h1
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos q2] at h2
    rw [Metric.mem_ball, Real.dist_eq] at h
    exact ⟨p.1, p.2, q1, h1, q2, h2, h⟩

/-- The integrand of `I` is integrable, so `I` is not a default value. -/
theorem I_integrable {k m : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) (m0 : 0 < m) :
    IntervalIntegrable (fun y => T k y / (y + m ^ 2)) volume 0 ((2 + k) ^ 2) := by
  have le : (0 : ℝ) ≤ (2 + k) ^ 2 := sq_nonneg _
  have meas : Measurable fun y => T k y / (y + m ^ 2) :=
    (R5.E5L.Red.T_meas k0).div (measurable_id.add_const _)
  refine (intervalIntegrable_const (c := 31 / m ^ 2)).mono_fun' meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun y hy => ?_)
  rw [uIoc_of_le le] at hy
  have y0 := hy.1
  have m2 : 0 < m ^ 2 := by positivity
  show ‖T k y / (y + m ^ 2)‖ ≤ 31 / m ^ 2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < y + m ^ 2)]
  exact div_le_div₀ (by norm_num) (R5.E5L.Red.T_abs k0 k1 hy.2) m2 (by linarith)

/-- **The limit points of `K` at the origin are exactly `[1/36, 5/72]`.** -/
theorem limit_points (x : ℝ) : LimitPoint x ↔ 1 / 36 ≤ x ∧ x ≤ 5 / 72 := by
  rw [limitPoint_iff, K_eq]
  exact Set.ext_iff.1 (R5.E5L.Red.limit_points_of_inner_first
    (fun _ hk => R6.E6.Inner.inner hk.1 hk.2.le)
    (fun _ hk => R6.E6LA.Third.first hk.1 hk.2.le)) x

/-- So `K` has no limit at the origin of the quadrant. -/
theorem no_limit : ¬ ∃ L : ℝ, Tendsto (fun p : ℝ × ℝ => K p.1 p.2)
    (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) (𝓝 L) := by
  rintro ⟨L, h⟩
  have ne : (𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0)).NeBot := by
    rw [nhdsWithin_prod_eq]; infer_instance
  have only : ∀ x, LimitPoint x → x = L := by
    intro x hx
    have c : ClusterPt x (map (fun p : ℝ × ℝ => K p.1 p.2) (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0))) :=
      (limitPoint_iff x).1 hx
    exact eq_of_nhds_neBot (c.neBot.mono (inf_le_inf_left _ h))
  have a := only (1 / 36) ((limit_points _).2 ⟨le_rfl, by norm_num⟩)
  have b := only (5 / 72) ((limit_points _).2 ⟨by norm_num, le_rfl⟩)
  linarith

end R6.E6LB.Final

#print axioms R6.E6LB.Final.limit_points
#print axioms R6.E6LB.Final.no_limit
#print axioms R6.E6LB.Final.I_integrable