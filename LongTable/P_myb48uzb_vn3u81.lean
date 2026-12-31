import LongTable.P_my96ipra_qso394
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Exchange-gradient table, item bare-integral. Uniform corner estimates (A) and (B) for the
functions `L` and `G` of Eqs. (7)-(10) of arXiv:1506.08342v2 (this file's transcription:
`lam`, `Lf`, `G` below; `a = 1 - k/2`, `b = 1 + k/2`).
All definitions used in the statements are in this file; from the imported post only a
positivity lemma is used.
Not here: the reduction of the many-body response to Eq. (7), and any integral.
-/

open intervalIntegral MeasureTheory Set Filter Topology Real

noncomputable section

namespace R12.E12A.Corner

/-- `λ(z) = (a+z)(b-z)`. -/
def lam (a b z : ℝ) : ℝ := (a + z) * (b - z)

/-- `L(u)` of Eq. (9) at `λ = l1`, `λ' = l2`, for `u > 0`. -/
def Lf (l1 l2 u : ℝ) : ℝ :=
  (sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u) - (l1 + l2) * (1 + 2 * log (2 * u)) - u) / 2
    + l1 * log (sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u) + l2 - l1 + u)
    + l2 * log (sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u) + l1 - l2 + u)

/-- `G(z,w) = (z+w)² L((z+w)²) - (z-w)² L((z-w)²)` at `λ(z), λ(w)`. -/
def G (a b z w : ℝ) : ℝ :=
  (z + w) ^ 2 * Lf (lam a b z) (lam a b w) ((z + w) ^ 2)
    - (z - w) ^ 2 * Lf (lam a b z) (lam a b w) ((z - w) ^ 2)

/-- The square root in Eq. (9). -/
def Q (l1 l2 u : ℝ) : ℝ := sqrt (u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u)

lemma Lf_symm (l1 l2 u : ℝ) : Lf l1 l2 u = Lf l2 l1 u := by
  have e : u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u
      = u ^ 2 + (l2 - l1) ^ 2 + 2 * (l2 + l1) * u := by ring
  unfold Lf
  rw [e]; ring

/-- `min (ln(min/u) - 1) ≤ L ≤ max (ln(max/u) - 1) + Q`. -/
lemma sandwich {l1 l2 u : ℝ} (h1 : 0 < l1) (h12 : l1 ≤ l2) (hu : 0 < u) :
    l1 * (log l1 - log u - 1) ≤ Lf l1 l2 u ∧
      Lf l1 l2 u ≤ l2 * (log l2 - log u - 1) + Q l1 l2 u := by
  have h2 : 0 < l2 := h1.trans_le h12
  obtain ⟨A0, B0⟩ := E2Res.logs_pos h1 h2.le hu
  change 0 < Q l1 l2 u + l2 - l1 + u at A0
  change 0 < Q l1 l2 u + l1 - l2 + u at B0
  have Q2 : Q l1 l2 u ^ 2 = u ^ 2 + (l1 - l2) ^ 2 + 2 * (l1 + l2) * u :=
    sq_sqrt (by positivity)
  obtain ⟨p, hp⟩ : ∃ p, p = (Q l1 l2 u + l2 - l1 + u) / (2 * u) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (Q l1 l2 u + l1 - l2 + u) / (2 * u) := ⟨_, rfl⟩
  have p0 : 0 < p := hp ▸ by positivity
  have q0 : 0 < q := hq ▸ by positivity
  have eA : Q l1 l2 u + l2 - l1 + u = 2 * u * p := by rw [hp]; field_simp
  have eB : Q l1 l2 u + l1 - l2 + u = 2 * u * q := by rw [hq]; field_simp
  have eQ : Q l1 l2 u = u * (p + q - 1) := by linarith
  have e1 : l1 = u * (p * (q - 1)) := by
    have : 4 * u * l1 = 4 * u * (u * (p * (q - 1))) := by
      have t : (2 * u * p) * (2 * u * q - 2 * u) = 4 * u * l1 := by
        rw [← eA, ← eB]; linear_combination Q2
      linear_combination -t
    exact mul_left_cancel₀ (by positivity) this
  have e2 : l2 = u * (q * (p - 1)) := by
    have : 4 * u * l2 = 4 * u * (u * (q * (p - 1))) := by
      have t : (2 * u * q) * (2 * u * p - 2 * u) = 4 * u * l2 := by
        rw [← eA, ← eB]; linear_combination Q2
      linear_combination -t
    exact mul_left_cancel₀ (by positivity) this
  have q1 : 0 < q - 1 := by
    have : 0 < p * (q - 1) := pos_of_mul_pos_right (e1 ▸ h1) hu.le
    exact pos_of_mul_pos_right this p0.le
  have p1 : 0 < p - 1 := by
    have : 0 < q * (p - 1) := pos_of_mul_pos_right (e2 ▸ h2) hu.le
    exact pos_of_mul_pos_right this q0.le
  have qp : q ≤ p := by
    have : 0 ≤ u * (p - q) := by linarith
    linarith [nonneg_of_mul_nonneg_right this hu]
  have eL : Lf l1 l2 u
      = u * (-((p - 1) * (q - 1)) + p * (q - 1) * log p + q * (p - 1) * log q) := by
    have t : Lf l1 l2 u = (Q l1 l2 u - (l1 + l2) * (1 + 2 * log (2 * u)) - u) / 2
      + l1 * log (Q l1 l2 u + l2 - l1 + u) + l2 * log (Q l1 l2 u + l1 - l2 + u) := rfl
    rw [t, eA, eB, eQ, log_mul (by positivity) p0.ne', log_mul (by positivity) q0.ne']
    generalize log p = x
    generalize log q = y
    generalize log (2 * u) = v
    rw [e1, e2]; ring
  have g1 : log l1 = log u + log p + log (q - 1) := by
    rw [e1, log_mul hu.ne' (by positivity), log_mul p0.ne' q1.ne']; ring
  have g2 : log l2 = log u + log q + log (p - 1) := by
    rw [e2, log_mul hu.ne' (by positivity), log_mul q0.ne' p1.ne']; ring
  have lq : 0 ≤ log q := log_nonneg (by linarith)
  have lp : 0 ≤ log p := log_nonneg (by linarith)
  have mq : log (q - 1) ≤ log q := log_le_log q1 (by linarith)
  have mp : (p - 1) * (log p - log (p - 1)) ≤ 1 := by
    have := log_le_sub_one_of_pos (div_pos p0 p1)
    rw [log_div p0.ne' p1.ne'] at this
    calc (p - 1) * (log p - log (p - 1)) ≤ (p - 1) * (p / (p - 1) - 1) :=
          mul_le_mul_of_nonneg_left this p1.le
      _ = 1 := by field_simp; ring
  constructor
  · have k : Lf l1 l2 u - l1 * (log l1 - log u - 1)
        = u * ((q - 1) + p * (q - 1) * (log q - log (q - 1)) + (p - q) * log q) := by
      rw [eL, g1]
      generalize log p = x
      generalize log q = y
      generalize log (q - 1) = v
      rw [e1]; ring
    have : 0 ≤ u * ((q - 1) + p * (q - 1) * (log q - log (q - 1)) + (p - q) * log q) := by
      have a1 := mul_nonneg (mul_pos p0 q1).le (sub_nonneg.2 mq)
      have a2 := mul_nonneg (sub_nonneg.2 qp) lq
      exact mul_nonneg hu.le (by linarith)
    linarith
  · have k : l2 * (log l2 - log u - 1) + Q l1 l2 u - Lf l1 l2 u
        = u * (q * (1 - (p - 1) * (log p - log (p - 1))) + (p - q) * log p) := by
      rw [eL, g2, eQ]
      generalize log p = x
      generalize log q = y
      generalize log (p - 1) = v
      rw [e2]; ring
    have : 0 ≤ u * (q * (1 - (p - 1) * (log p - log (p - 1))) + (p - q) * log p) := by
      have a1 := mul_nonneg q0.le (sub_nonneg.2 mp)
      have a2 := mul_nonneg (sub_nonneg.2 qp) lp
      exact mul_nonneg hu.le (by linarith)
    linarith

/-- `x (ln(x/u) - 1)` moves by at most `|x-c| (1/3 - ln u)`. -/
lemma phi_move {x c u s : ℝ} (hu : 0 < u) (hx : 3 / 4 * u ≤ x) (hx1 : x ≤ 1)
    (hc : 3 / 4 * u ≤ c) (hc1 : c ≤ 1) (hu1 : u ≤ 1) (h : |x - c| ≤ 2 * s) :
    |x * (log x - log u - 1) - c * (log c - log u - 1)| ≤ 2 * s * (1 / 3 - log u) := by
  have x0 : 0 < x := by linarith
  have c0 : 0 < c := by linarith
  have lu : log u ≤ 0 := log_nonpos hu.le hu1
  have w : ∀ y, 3 / 4 * u ≤ y → y ≤ 1 → |log y - log u| ≤ 1 / 3 - log u := by
    intro y hy hy1
    have y0 : 0 < y := by linarith
    have a1 := log_nonpos y0.le hy1
    have a2 := log_le_sub_one_of_pos (div_pos hu y0)
    rw [log_div hu.ne' y0.ne'] at a2
    have a3 : u / y ≤ 4 / 3 := by rw [div_le_iff₀ y0]; linarith
    rw [abs_le]; constructor <;> linarith
  have tan : ∀ y d, 0 < y → 0 < d →
      y * (log y - log u - 1) - d * (log d - log u - 1) ≤ (y - d) * (log y - log u) := by
    intro y d y0 d0
    have a := log_le_sub_one_of_pos (div_pos y0 d0)
    rw [log_div y0.ne' d0.ne'] at a
    have b := mul_le_mul_of_nonneg_left a d0.le
    have e : d * (y / d - 1) = y - d := by field_simp
    rw [e] at b
    linarith
  have m : ∀ y, |log y - log u| ≤ 1 / 3 - log u →
      |(x - c) * (log y - log u)| ≤ 2 * s * (1 / 3 - log u) := by
    intro y hy
    rw [abs_mul]
    exact mul_le_mul h hy (abs_nonneg _) ((abs_nonneg _).trans h)
  have u1 := (le_abs_self _).trans (m x (w x hx hx1))
  have u2 := (neg_abs_le _).trans' (neg_le_neg (m c (w c hc hc1)))
  have t1 := tan x c x0 c0
  have t2 := tan c x c0 x0
  rw [abs_le]; constructor <;> linarith

lemma core {l1 l2 c u s : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (h1 : 3 / 4 * u ≤ l1) (h1' : l1 ≤ 1)
    (h2 : 3 / 4 * u ≤ l2) (h2' : l2 ≤ 1) (hc : 3 / 4 * u ≤ c) (hc' : c ≤ 1)
    (d1 : |l1 - c| ≤ 2 * s) (d2 : |l2 - c| ≤ 2 * s) (hQ : Q l1 l2 u ≤ 9 / 4 * s) :
    |Lf l1 l2 u - c * (log c - 1 - log u)| ≤ 2 * s * (1 + log (2 / u)) := by
  have s0 : 0 ≤ s := by linarith [abs_nonneg (l1 - c)]
  have p1 := abs_le.1 (phi_move hu h1 h1' hc hc' hu1 d1)
  have p2 := abs_le.1 (phi_move hu h2 h2' hc hc' hu1 d2)
  have l2' := Real.log_two_gt_d9
  have fin : 2 * s * (1 / 3 - log u) + 9 / 4 * s ≤ 2 * s * (1 + log (2 / u)) := by
    rw [log_div two_ne_zero hu.ne']
    nlinarith
  have Q0 : 0 ≤ Q l1 l2 u := sqrt_nonneg _
  have e : c * (log c - 1 - log u) = c * (log c - log u - 1) := by ring
  rw [e, abs_le]
  rcases le_total l1 l2 with h | h
  · obtain ⟨A, B⟩ := sandwich (by linarith) h hu
    constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]
  · obtain ⟨A, B⟩ := sandwich (l1 := l2) (l2 := l1) (by linarith) h hu
    have qs : Q l2 l1 u = Q l1 l2 u := by unfold Q; congr 1; ring
    rw [Lf_symm l2 l1, qs] at B
    rw [Lf_symm l2 l1] at A
    constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]

lemma lam_facts {a b z : ℝ} (ha : 0 < a) (hab : a ≤ b) (h2 : a + b = 2) (hz : |z| ≤ a / 2) :
    3 / 4 * a ≤ lam a b z ∧ lam a b z ≤ 1 ∧ |lam a b z - a * b| ≤ 2 * |z| := by
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have hb : b = 2 - a := by linarith
  subst hb
  unfold lam
  refine ⟨by nlinarith, by nlinarith [sq_nonneg (z - (1 - a))], ?_⟩
  have e : (a + z) * (2 - a - z) - a * (2 - a) = z * (2 - 2 * a - z) := by ring
  have k : |2 - 2 * a - z| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  rw [e, abs_mul]
  linarith [mul_le_mul_of_nonneg_left k (abs_nonneg z)]

lemma Q_bound {a z w s : ℝ} (ha : 0 < a) (a1 : a ≤ 1) (hs : s = |z| + |w|) (sa : s ≤ a)
    (P : (z + w) ^ 2 ≤ s ^ 2) (M : (z - w) ^ 2 ≤ s ^ 2) :
    4 * (z + w) ^ 2 - 4 * (2 - 2 * a) ^ 2 * (z * w)
      + 8 * (2 - 2 * a) * ((z + w) * (z * w)) ≤ 5 * s ^ 2 := by
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have zw1 : |z * w| ≤ s ^ 2 / 4 := by
    rw [abs_mul, hs]; nlinarith [sq_nonneg (|z| - |w|)]
  have t1 : |(z + w) * (z * w)| ≤ s * (s ^ 2 / 4) := by
    rw [abs_mul]
    exact mul_le_mul (hs ▸ abs_add_le z w) zw1 (abs_nonneg _) s0
  have t2 : 4 * (z + w) ^ 2 - 4 * (2 - 2 * a) ^ 2 * (z * w) ≤ 4 * s ^ 2 := by
    rcases le_total 0 (z * w) with k | k
    · linarith [mul_nonneg (sq_nonneg (2 - 2 * a)) k]
    · have h : (2 - 2 * a) ^ 2 ≤ 4 := by nlinarith
      linarith [mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 k)]
  have k0 : 0 ≤ 8 * (2 - 2 * a) := by linarith
  have t3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans t1) k0
  have q1 : (1 - a) * s ≤ (1 - a) * a := mul_le_mul_of_nonneg_left sa (by linarith)
  have q2 : (1 - a) * s ≤ 1 / 4 := by linarith [sq_nonneg (a - 1 / 2)]
  have t4 := mul_le_mul_of_nonneg_right q2 (sq_nonneg s)
  linarith

/-- **Estimate (A).** For `|z|, |w| ≤ a/2` and `u = (z+w)²` or `(z-w)²`, `u > 0`:
`|L(u) - ab (ln(ab) - 1 - ln u)| ≤ 2 (|z|+|w|) (1 + ln(2/u))`. -/
theorem L_corner {a b z w u : ℝ} (ha : 0 < a) (hab : a ≤ b) (h2 : a + b = 2)
    (hz : |z| ≤ a / 2) (hw : |w| ≤ a / 2) (hu : u = (z + w) ^ 2 ∨ u = (z - w) ^ 2)
    (u0 : 0 < u) :
    |Lf (lam a b z) (lam a b w) u - a * b * (log (a * b) - 1 - log u)|
      ≤ 2 * (|z| + |w|) * (1 + log (2 / u)) := by
  obtain ⟨z1, z2, z3⟩ := lam_facts ha hab h2 hz
  obtain ⟨w1, w2, w3⟩ := lam_facts ha hab h2 hw
  have a1 : a ≤ 1 := by linarith
  have az := abs_nonneg z
  have aw := abs_nonneg w
  obtain ⟨s, hs⟩ : ∃ s, s = |z| + |w| := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have sa : s ≤ a := by linarith
  have P : (z + w) ^ 2 ≤ s ^ 2 := by
    rw [hs]; exact sq_le_sq' (by linarith [neg_abs_le z, neg_abs_le w])
      (by linarith [le_abs_self z, le_abs_self w])
  have M : (z - w) ^ 2 ≤ s ^ 2 := by
    rw [hs]; exact sq_le_sq' (by linarith [neg_abs_le z, le_abs_self w])
      (by linarith [le_abs_self z, neg_abs_le w])
  have us : u ≤ s ^ 2 := by rcases hu with h | h <;> rw [h] <;> assumption
  have ua : u ≤ a := by nlinarith
  have cab : 3 / 4 * a ≤ a * b := by nlinarith
  have cab1 : a * b ≤ 1 := by nlinarith [sq_nonneg (a - b)]
  rw [← hs]
  refine core u0 (by linarith) (by linarith) z2 (by linarith) w2 (by linarith) cab1
    (by linarith) (by linarith) ?_
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hb : b = 2 - a := by linarith
  rcases hu with h | h
  · have e : u ^ 2 + (lam a b z - lam a b w) ^ 2 + 2 * (lam a b z + lam a b w) * u
        = 4 * (z + w) ^ 2 - 4 * (2 - 2 * a) ^ 2 * (z * w)
          + 8 * (2 - 2 * a) * ((z + w) * (z * w)) := by
      rw [h, hb]; unfold lam; ring
    rw [e]
    linarith [Q_bound ha a1 hs sa P M, sq_nonneg s]
  · have e : u ^ 2 + (lam a b z - lam a b w) ^ 2 + 2 * (lam a b z + lam a b w) * u
        = 4 * (z - w) ^ 2 := by
      rw [h, hb]; unfold lam; ring
    rw [e]; nlinarith [sq_nonneg s]

lemma weight_mono {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ 1) :
    t * (1 + log (2 / t)) ≤ s * (1 + log (2 / s)) := by
  have s0 : 0 < s := ht.trans_le hts
  rw [log_div two_ne_zero ht.ne', log_div two_ne_zero s0.ne']
  have a := log_le_sub_one_of_pos (div_pos s0 ht)
  rw [log_div s0.ne' ht.ne'] at a
  have b := mul_le_mul_of_nonneg_left a ht.le
  have e : t * (s / t - 1) = s - t := by field_simp
  rw [e] at b
  have ls := log_nonpos s0.le hs
  have l2 := log_nonneg (one_le_two (α := ℝ))
  nlinarith [mul_nonneg (sub_nonneg.2 hts) (add_nonneg l2 (neg_nonneg.2 ls))]

/-- **Estimate (B).** For `|z|, |w| ≤ a/2`, not both `0`:
`|G - ab {4(ln(ab)-1) z w - (z+w)² ln (z+w)² + (z-w)² ln (z-w)²}| ≤ 4 s³ (1 + ln(2/s²))`,
`s = |z|+|w|`. -/
theorem G_corner {a b z w : ℝ} (ha : 0 < a) (hab : a ≤ b) (h2 : a + b = 2)
    (hz : |z| ≤ a / 2) (hw : |w| ≤ a / 2) (hs : 0 < |z| + |w|) :
    |G a b z w - a * b * (4 * (log (a * b) - 1) * (z * w)
        - (z + w) ^ 2 * log ((z + w) ^ 2) + (z - w) ^ 2 * log ((z - w) ^ 2))|
      ≤ 4 * (|z| + |w|) ^ 3 * (1 + log (2 / (|z| + |w|) ^ 2)) := by
  obtain ⟨s, hS⟩ : ∃ s, s = |z| + |w| := ⟨_, rfl⟩
  have s1 : s ≤ 1 := by linarith
  have P : (z + w) ^ 2 ≤ s ^ 2 := by
    rw [hS]; exact sq_le_sq' (by linarith [neg_abs_le z, neg_abs_le w])
      (by linarith [le_abs_self z, le_abs_self w])
  have M : (z - w) ^ 2 ≤ s ^ 2 := by
    rw [hS]; exact sq_le_sq' (by linarith [neg_abs_le z, le_abs_self w])
      (by linarith [le_abs_self z, neg_abs_le w])
  rw [← hS] at hs ⊢
  have s2 : s ^ 2 ≤ 1 := by nlinarith
  have l0 : 0 ≤ 1 + log (2 / s ^ 2) := by
    have : 0 ≤ log (2 / s ^ 2) := log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
    linarith
  have one : ∀ u, (u = (z + w) ^ 2 ∨ u = (z - w) ^ 2) → u ≤ s ^ 2 → 0 ≤ u →
      |u * Lf (lam a b z) (lam a b w) u - u * (a * b * (log (a * b) - 1 - log u))|
        ≤ 2 * s ^ 3 * (1 + log (2 / s ^ 2)) := by
    intro u hu us u0
    rcases eq_or_lt_of_le u0 with h | h
    · rw [← h]; simp only [zero_mul, sub_self, abs_zero]; positivity
    · have A := L_corner ha hab h2 hz hw hu h
      rw [← hS] at A
      rw [← mul_sub, abs_mul, abs_of_pos h]
      have B := mul_le_mul_of_nonneg_left A h.le
      have C := mul_le_mul_of_nonneg_left (weight_mono h us s2) (by positivity : 0 ≤ 2 * s)
      calc _ ≤ _ := B
        _ = 2 * s * (u * (1 + log (2 / u))) := by ring
        _ ≤ _ := C
        _ = _ := by ring
  have x := one _ (Or.inl rfl) P (sq_nonneg _)
  have y := one _ (Or.inr rfl) M (sq_nonneg _)
  unfold G
  rw [abs_le] at x y ⊢
  constructor <;> nlinarith [x.1, x.2, y.1, y.2]

/-! ### Witnesses -/

theorem L_corner_nonvacuous : ∃ (a b z w u : ℝ), 0 < a ∧ a ≤ b ∧ a + b = 2 ∧ |z| ≤ a / 2 ∧
    |w| ≤ a / 2 ∧ (u = (z + w) ^ 2 ∨ u = (z - w) ^ 2) ∧ 0 < u :=
  ⟨1, 1, 1 / 2, 0, 1 / 4, by norm_num, by norm_num, by norm_num,
    by norm_num [abs_of_pos], by norm_num, Or.inl (by norm_num), by norm_num⟩

theorem G_corner_nonvacuous : ∃ (a b z w : ℝ), 0 < a ∧ a ≤ b ∧ a + b = 2 ∧ |z| ≤ a / 2 ∧
    |w| ≤ a / 2 ∧ 0 < |z| + |w| :=
  ⟨1, 1, 1 / 2, 0, by norm_num, by norm_num, by norm_num,
    by norm_num [abs_of_pos], by norm_num, by norm_num⟩

/-- `k = 1`, `z = w = 1/4`, `u = (z+w)² = 1/4`, where `λ = 15/16`. -/
theorem L_corner_instance :
    |Lf (15 / 16) (15 / 16) (1 / 4) - 3 / 4 * (log (3 / 4) - 1 - log (1 / 4))|
      ≤ 1 + log 8 := by
  have h := L_corner (a := 1 / 2) (b := 3 / 2) (z := 1 / 4) (w := 1 / 4) (u := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos]) (Or.inl (by norm_num)) (by norm_num)
  have e : lam (1 / 2) (3 / 2) (1 / 4) = 15 / 16 := by norm_num [lam]
  rw [e, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h
  norm_num at h ⊢
  exact h

/-- `k = 1`, `z = 1/4`, `w = 1/4`: the difference `z - w` is `0`. -/
theorem G_corner_instance :
    |G (1 / 2) (3 / 2) (1 / 4) (1 / 4) - 3 / 4 * ((log (3 / 4) - 1) / 4 - log (1 / 4) / 4)|
      ≤ (1 + log 8) / 2 := by
  have h := G_corner (a := 1 / 2) (b := 3 / 2) (z := 1 / 4) (w := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h
  norm_num at h ⊢
  convert h using 1 <;> ring_nf

end R12.E12A.Corner

#print axioms R12.E12A.Corner.sandwich
#print axioms R12.E12A.Corner.L_corner
#print axioms R12.E12A.Corner.G_corner