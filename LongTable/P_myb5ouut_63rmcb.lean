import LongTable.P_myb5l66u_ho86me
import Mathlib.MeasureTheory.Function.Floor

/-!
Exchange gradient, E12C file 2 of 4 (supporting). Second-order exchange energy and first-order density
of the determinant in a box as finite sums (`exchange_second`, `density_first`); then lattice sums as
integrals of step functions, with a dominating function (`dct`).
-/
open Filter Topology Real
noncomputable section
set_option maxHeartbeats 800000
namespace R12.E12C.Box
open Finset Matrix
open scoped ComplexConjugate
open R11.E11.Final (P nsq n en up v Ig)
section
variable {B : Finset Z} {L m : ℝ} {M : ℤ}
local notation "𝔤" => g1 (fun a : B => ez L a) (Vc B M) (Sc B L)
local notation "𝔥" => g2 (fun a : B => ez L a) (Vc B M) (Sc B L)
def ww (L m : ℝ) (a b c d : B) : ℝ:=if (a : Z) - c = b - d then vz L m (a - c) else 0
lemma Ex_eq (γ : Matrix B B ℂ) : Ex B L m γ = -(1/L^3)^2*(Qf (ww L m) γ).re:=by
 unfold Ex Qf ww
 congr 2
 refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>sum_congr rfl fun d _=>?_
 rw [pt_sub]; split <;> simp [vz]
lemma g1_symm (M0 : 0<M) (a b : B) : 𝔤 a b = 𝔤 b a:=by
 rw [g1_val M0,g1_val M0,add_comm]
lemma g1_conj (M0 : 0<M) (a b : B) : conj (𝔤 a b) = 𝔤 a b:=by
 rw [g1_val M0,map_add]; congr 1 <;> split <;> simp
lemma term2 (M0 : 0<M) (hB : Big B L M) : ∑ a : B,∑ b : B,∑ c : B,∑ d : B,(ww L m a b c d : ℂ)*(𝔤 a b*conj (𝔤 c d)) = ((2*∑ x ∈ B,∑ y ∈ B,vz L m (x - y)*(ph L M x*ph L M y) : ℝ) : ℂ):=by
 let w : Z → Z → Z → Z → ℂ:=fun a b c d=>if a - c = b - d then (vz L m (a - c) : ℂ) else 0
 have hw : ∀ a b c d : B,(ww L m a b c d : ℂ) = w a b c d:=by
  intro a b c d; unfold ww; simp only [w]; split <;> simp
 have s1 : ∀ a b : B,∑ c : B,∑ d : B,(ww L m a b c d : ℂ)*(𝔤 a b*conj (𝔤 c d)) = 𝔤 a b*∑ y ∈ B,(ph L M y : ℂ)*(w a b y (y+sh M)+w a b (y+sh M) y):=by
  intro a b
  rw [←pair M0 hB (fun c d=>w a b c d),mul_sum]
  refine sum_congr rfl fun c _=>?_
  rw [mul_sum]
  refine sum_congr rfl fun d _=>?_
  rw [g1_conj M0,hw]; ring
 simp_rw [s1]
 rw [pair M0 hB fun a b=>∑ y ∈ B,(ph L M y : ℂ)*(w a b y (y+sh M)+w a b (y+sh M) y)]
 push_cast
 rw [mul_sum]
 refine sum_congr rfl fun x _=>?_
 rw [←sum_add_distrib,mul_sum,mul_sum]
 refine sum_congr rfl fun y _=>?_
 have m2 : ∀ {p q : Z},p.2.2 ≠ q.2.2 → p ≠ q:=fun h e=>h (by rw [e])
 have w1 : w x (x+sh M) y (y+sh M) = vz L m (x - y):=by
  simp only [w]; rw [ite_eq_left (by abel)]
 have w2 : w x (x+sh M) (y+sh M) y = 0:=by
  simp only [w]; rw [ite_eq_right (m2 (by simp [sh]; omega))]
 have w3 : w (x+sh M) x y (y+sh M) = 0:=by
  simp only [w]; rw [ite_eq_right (m2 (by simp [sh]; omega))]
 have w4 : w (x+sh M) x (y+sh M) y = vz L m (x - y):=by
  simp only [w]; rw [ite_eq_left (by abel)]; congr 2; abel
 rw [w1,w2,w3,w4]; ring
lemma oz_vals (a : Z) : oz L a = 0 ∨ oz L a = 1:=by unfold oz n; split <;> simp
lemma term1 (M0 : 0<M) (hB : Big B L M) : ∑ a : B,∑ c : B,((ww L m a a c c*oc (Sc B L) a : ℝ) : ℂ)*(𝔥 c+conj (𝔥 c)) = ((-(2*∑ x ∈ B,∑ y ∈ B,vz L m (x - y)*(ph L M x^2*(fz L M x*fz L M y))) : ℝ) : ℂ):=by
 set Φ : Z → ℝ:=fun c=>∑ y ∈ B,vz L m (y - c)*oz L y with hΦ
 have gc : ∀ c : B,conj (𝔥 c) = 𝔥 c:=by
  intro c; unfold g2
  rw [map_mul,map_sum,Complex.conj_ofReal]
  congr 1
  exact sum_congr rfl fun d _=>by rw [map_mul,g1_conj M0,g1_conj M0]
 have s1 : ∀ c : B,∑ a : B,((ww L m a a c c*oc (Sc B L) a : ℝ) : ℂ) = (Φ c : ℂ):=by
  intro c
  rw [←Complex.ofReal_sum,hΦ]
  congr 1
  simp only [ww,ite_true]
  exact sum_coe_sort B fun y=>vz L m (y - c)*oz L y
 rw [sum_comm]
 simp_rw [←sum_mul,s1,gc]
 have s2 : ∀ c : B,(Φ c : ℂ)*(𝔥 c+𝔥 c) = ∑ d : B,𝔤 c d*(((if (d : Z) = c+sh M then (ph L M c : ℂ) else 0)+if (c : Z) = d+sh M then (ph L M d : ℂ) else 0)*((2*Φ c*(1 - 2*oz L c) : ℝ) : ℂ)):=by
  intro c; unfold g2
  rw [oc_oz,←two_mul,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun d _=>?_
  rw [g1_symm M0 d c,←g1_val M0]; push_cast; ring
 simp_rw [s2]
 rw [pair M0 hB fun c d=>((if d = c+sh M then (ph L M c : ℂ) else 0)+if c = d+sh M then (ph L M d : ℂ) else 0)*((2*Φ c*(1 - 2*oz L c) : ℝ) : ℂ),mul_sum,←sum_neg_distrib,Complex.ofReal_sum]
 refine sum_congr rfl fun x _=>?_
 rw [ite_eq_left rfl,ite_eq_right (sh_ne2 M0 rfl),←Complex.ofReal_zero,←Complex.ofReal_add,←Complex.ofReal_add,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_mul]
 congr 1
 have d : Φ x - Φ (x+sh M) = ∑ y ∈ B,vz L m (x - y)*fz L M y:=by
  have e : Φ (x+sh M) = ∑ y ∈ B,vz L m (y - x)*oz L (y+sh M):=by
   rw [←shift hB fun y=>vz L m (y - x)]
   exact sum_congr rfl fun y _=>by congr 2; abel
  rw [e,hΦ,←sum_sub_distrib]
  refine sum_congr rfl fun y _=>?_
  rw [←vz_neg (x - y),neg_sub]; unfold fz; ring
 have s3 : ∑ y ∈ B,vz L m (x - y)*(ph L M x^2*(fz L M x*fz L M y)) = ph L M x^2*fz L M x*(Φ x - Φ (x+sh M)):=by
  rw [d,mul_sum]; exact sum_congr rfl fun y _=>by ring
 rw [s3]
 have k : ph L M x^2*((1 - 2*oz L x)*Φ x+(1 - 2*oz L (x+sh M))*Φ (x+sh M)) = -(ph L M x^2*fz L M x*(Φ x - Φ (x+sh M))):=by
  unfold ph fz
  rcases oz_vals (L:=L) x with h | h <;> rcases oz_vals (L:=L) (x+sh M) with h' | h' <;> rw [h,h'] <;> ring
 linear_combination 2*k
lemma Ig_val (x y : Z) : Ig (2*π*M/L) m 0 (pt L x) (pt L y) = ((vz L m (x - y)*(fz L M x*fz L M y)*(1/dz L M x)*(1/dz L M x - 1/dz L M y) : ℝ) : ℂ):=by
 unfold Ig
 rw [pt_up,pt_up,pt_sub]
 have a : ∀ p q : ℝ,(0:ℂ)+p - q = ((p - q : ℝ) : ℂ):=by intro p q; push_cast; ring
 rw [a,a]
 unfold vz fz dz oz ez
 push_cast; ring
lemma gap (B : Finset Z) (L : ℝ) : ∃ μ g : ℝ,0<g ∧ (∀ a : B,Sc B L a → ez L a≤μ - g) ∧ ∀ a : B,¬ Sc B L a → μ+g≤ez L a:=by
 have : ∃ t<(1/2 : ℝ),∀ a : B,Sc B L a → ez L a≤t:=by
  classical
  refine ⟨(insert (0:ℝ) ((Finset.univ.filter (Sc B L)).image fun a : B=>ez L a)).max' (insert_nonempty _ _),?_,fun a h=>le_max' _ _ (by
   refine mem_insert_of_mem (mem_image.2 ⟨a,by simp [h],rfl⟩))⟩
  rw [max'_lt_iff]
  intro y hy
  rcases mem_insert.1 hy with rfl | hy
  · norm_num
  · obtain ⟨a,ha,rfl⟩:=mem_image.1 hy
    have : nsq (pt L a)<1:=(mem_filter.1 ha).2
    unfold ez en; linarith
 obtain ⟨t,t1,ht⟩:=this
 refine ⟨(t+1/2)/2,(1/2 - t)/2,by linarith,fun a h=>?_,fun a h=>?_⟩
 · linarith [ht a h]
 · have : 1≤nsq (pt L a):=not_lt.1 h
   unfold ez en; linarith
lemma Vc_herm : (Vc B M).IsHermitian:=by
 ext a b
 simp only [Vc,conjTranspose_apply,of_apply]
 by_cases h : (b : Z) = a+sh M ∨ (a : Z) = b+sh M
 · rw [ite_eq_left h,ite_eq_left h.symm]; simp
 · rw [ite_eq_right h,ite_eq_right fun h'=>h h'.symm]; simp
/-- **Second-order exchange energy of the perturbed determinant, in a finite box.** -/
theorem exchange_second (M0 : 0<M) (hB : Big B L M) {γ : ℝ → Matrix B B ℂ} (h : ∀ ε,IsGround (Hc B L M ε) (Nc B L) (γ ε)) : Tendsto (fun ε=>(Ex B L m (γ ε) - Ex B L m (γ 0))/ε^2) (𝓝[≠] 0) (𝓝 (2*∑ p ∈ B,∑ p' ∈ B,(1/L^3)^2*(Ig (2*π*M/L) m 0 (pt L p) (pt L p')).re)):=by
 obtain ⟨μ,g,g0,h1,h2⟩:=gap B L
 have h : ∀ ε,IsGround (Hm (fun a : B=>ez L a) (Vc B M) ε) (Finset.univ.filter (Sc B L)).card (γ ε):=h
 have γ0 : γ 0 = P0 (Sc B L):=by
  ext a b
  have:=dev g0 h1 h2 (h 0) a b
  rw [abs_zero,mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
 have q:=Q_lim Vc_herm g0 h1 h2 h (w:=ww L m) (fun a c d cd=>by
  unfold ww; rw [ite_eq_right]; intro z; exact cd (Subtype.ext (sub_right_injective z))) (fun a b c d=>by
  unfold ww
  by_cases z : (a : Z) - c = b - d
  · rw [ite_eq_left z,ite_eq_left (by rw [←neg_sub (a : Z),z,neg_sub]),←vz_neg,neg_sub]
  · rw [ite_eq_right z,ite_eq_right (fun z'=>z (by rw [←neg_sub (c : Z),z',neg_sub]))])
 rw [term1 M0 hB,term2 M0 hB,←Complex.ofReal_add] at q
 have r:=((Complex.continuous_re.tendsto _).comp q).const_mul (-(1/L^3)^2)
 rw [Complex.ofReal_re] at r
 have v : -(1/L^3)^2*(-(2*∑ x ∈ B,∑ y ∈ B,vz L m (x - y)*(ph L M x^2*(fz L M x*fz L M y)))+2*∑ x ∈ B,∑ y ∈ B,vz L m (x - y)*(ph L M x*ph L M y)) = 2*∑ p ∈ B,∑ p' ∈ B,(1/L^3)^2*(Ig (2*π*M/L) m 0 (pt L p) (pt L p')).re:=by
  have al : ∀ c X Y : ℝ,-c*(-(2*X)+2*Y) = 2*(c*X - c*Y):=by intros; ring
  rw [al]
  congr 1
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun x _=>?_
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun y _=>?_
  rw [Ig_val,Complex.ofReal_re]
  have c : fz L M x^3 = fz L M x:=by
   unfold fz
   rcases oz_vals (L:=L) x with h | h <;> rcases oz_vals (L:=L) (x+sh M) with h' | h' <;> rw [h,h'] <;> norm_num
  unfold ph
  simp only [div_eq_mul_inv,one_mul]
  linear_combination ((L^3)⁻¹^2*vz L m (x - y)*(dz L M x)⁻¹^2*fz L M y)*c
 rw [v] at r
 refine r.congr fun ε=>?_
 rw [Ex_eq,Ex_eq,γ0]
 have : ((Qf (ww L m) (γ ε) - Qf (ww L m) (P0 (Sc B L)))/(ε : ℂ)^2).re = ((Qf (ww L m) (γ ε)).re - (Qf (ww L m) (P0 (Sc B L))).re)/ε^2:=by
  rw [←Complex.ofReal_pow,Complex.div_ofReal_re,Complex.sub_re]
 simp only [Function.comp]
 rw [this]; ring
/-- **First-order density of the perturbed determinant, in a finite box.** -/
theorem density_first (M0 : 0<M) (hB : Big B L M) {γ : ℝ → Matrix B B ℂ} (h : ∀ ε,IsGround (Hc B L M ε) (Nc B L) (γ ε)) : Tendsto (fun ε : ℝ=>rho B L M (γ ε)/ε) (𝓝[≠] 0) (𝓝 ((2*∑ p ∈ B,1/L^3*((n (pt L p) - n (up (2*π*M/L) (pt L p)))/(en (pt L p) - en (up (2*π*M/L) (pt L p)))) : ℝ) : ℂ)):=by
 obtain ⟨μ,g,g0,h1,h2⟩:=gap B L
 have h : ∀ ε,IsGround (Hm (fun a : B=>ez L a) (Vc B M) ε) (Finset.univ.filter (Sc B L)).card (γ ε):=h
 have f:=first Vc_herm g0 h1 h2 h
 have t:=(tendsto_finsetSum Finset.univ fun a _=>tendsto_finsetSum Finset.univ fun b _=>(f a b).const_mul (if (b : Z) = a+sh M then (1:ℂ) else 0)).const_mul (2/(L : ℂ)^3)
 have v : 2/(L : ℂ)^3*∑ a : B,∑ b : B,(if (b : Z) = a+sh M then (1:ℂ) else 0)*𝔤 a b = ((2*∑ p ∈ B,1/L^3*((n (pt L p) - n (up (2*π*M/L) (pt L p)))/(en (pt L p) - en (up (2*π*M/L) (pt L p)))) : ℝ) : ℂ):=by
  simp_rw [mul_comm (ite _ _ _) (g1 _ _ _ _ _)]
  rw [pair M0 hB fun a b=>if b = a+sh M then (1:ℂ) else 0]
  push_cast
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun x _=>?_
  rw [ite_eq_left rfl,ite_eq_right (sh_ne2 M0 rfl),pt_up]
  unfold ph fz dz oz ez; push_cast; ring
 rw [v] at t
 refine t.congr fun ε=>?_
 unfold rho
 rw [mul_div_assoc,sum_div]
 congr 1
 refine sum_congr rfl fun a _=>?_
 rw [sum_div]
 refine sum_congr rfl fun b _=>?_
 by_cases z : (b : Z) = a+sh M
 · have : a ≠ b:=fun e=>sh_ne M0 a (by rw [←z,e])
   rw [ite_eq_left z,ite_eq_left z,one_mul,Matrix.sub_apply]
   unfold P0; rw [diagonal_apply_ne _ this,sub_zero]
 · rw [ite_eq_right z,ite_eq_right z]; simp
end
end R12.E12C.Box
namespace R12.E12C.Limit
open MeasureTheory Set
open R11.E11.Final (P nsq n en up v Ig resp fJ Ig_shift)
open R11.E11.Geo (occ fk J J_meas J_int J_nonneg fk_meas Fk vv vv_bd vv_meas dist2 dist2_nonneg E1 E2 E1_int E2_int Ps Ps_meas Ps_map)
open R12.E12C.Box (Z pt sh Big)

/-! ### Rounding to the lattice -/
variable {k m : ℝ} {j : ℕ}
/-- Spacing of the momenta. -/
def dl (k : ℝ) (j : ℕ) : ℝ:=k/j
/-- Lattice momenta, centred between `p` and `p + k`. -/
def qz (k : ℝ) (j : ℕ) (a : Z) : P:=((dl k j*a.1,dl k j*a.2.1),dl k j*a.2.2+k/2)
/-- Label of the cell of a point. -/
def rr (k : ℝ) (j : ℕ) (x : P) : Z:=(⌊x.1.1/dl k j⌋,⌊x.1.2/dl k j⌋,⌊(x.2 - k/2)/dl k j⌋)
def Qr (k : ℝ) (j : ℕ) (x : P) : P:=qz k j (rr k j x)
lemma dl_pos (k0 : 0<k) (j0 : 0<j) : 0<dl k j:=div_pos k0 (Nat.cast_pos.2 j0)
lemma dl_le (k0 : 0<k) (k1 : k≤1/2) (j0 : 0<j) : dl k j≤1/2:=by
 unfold dl
 have : (1:ℝ)≤j:=by exact_mod_cast j0
 rw [div_le_iff₀ (by linarith)]; nlinarith
lemma dl_lim (k : ℝ) : Tendsto (dl k) atTop (𝓝 0):=tendsto_const_div_atTop_nhds_zero_nat k
lemma rr_meas (k : ℝ) (j : ℕ) : Measurable (rr k j):=by
 unfold rr
 exact (Int.measurable_floor.comp (by fun_prop)).prodMk ((Int.measurable_floor.comp (by fun_prop)).prodMk (Int.measurable_floor.comp (by fun_prop)))
lemma Qr_meas (k : ℝ) (j : ℕ) : Measurable (Qr k j):=(Measurable.of_discrete (f:=qz k j)).comp (rr_meas k j)
lemma cell {d : ℝ} (d0 : 0<d) (t : ℝ) : |d*(⌊t/d⌋ : ℝ) - t| ≤ d:=by
 have a:=Int.floor_le (t/d)
 have b:=Int.lt_floor_add_one (t/d)
 rw [le_div_iff₀ d0] at a
 rw [div_lt_iff₀ d0] at b
 rw [abs_le]; constructor <;> nlinarith
lemma Qr_near (k0 : 0<k) (j0 : 0<j) (x : P) : |(Qr k j x).1.1 - x.1.1| ≤ dl k j ∧ |(Qr k j x).1.2 - x.1.2| ≤ dl k j ∧ |(Qr k j x).2 - x.2| ≤ dl k j:=by
 have d:=dl_pos k0 j0
 refine ⟨cell d _,cell d _,?_⟩
 have:=cell d (x.2 - k/2)
 have e : (Qr k j x).2 - x.2 = dl k j*(⌊(x.2 - k/2)/dl k j⌋ : ℝ) - (x.2 - k/2):=by
  unfold Qr qz rr; ring
 rw [e]; exact this
lemma Qr_lim (k0 : 0<k) (x : P) : Tendsto (fun j=>Qr k j x) atTop (𝓝 x):=by
 have g : ∀ {u : ℕ → ℝ} {t : ℝ},(∀ j,0<j → |u j - t| ≤ dl k j) → Tendsto u atTop (𝓝 t):=by
  intro u t h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ (dl_lim k)
  filter_upwards [eventually_gt_atTop 0] with j hj using h j hj
 have h:=fun j (hj : 0<j)=>Qr_near k0 hj x
 exact ((g fun j hj=>(h j hj).1).prodMk_nhds (g fun j hj=>(h j hj).2.1)).prodMk_nhds (g fun j hj=>(h j hj).2.2)
lemma sum_int (k0 : 0<k) (j0 : 0<j) (B : Finset Z) (g : Z → ℝ) (hg : ∀ a,g a ≠ 0 → a ∈ B) : ∫ x,g (rr k j x) = dl k j^3*∑ a ∈ B,g a:=by
 have d:=dl_pos k0 j0
 have e : (fun x=>g (rr k j x)) = fun x=>∑ a ∈ B,(rr k j ⁻¹' {a}).indicator (fun _=>g a) x:=by
  funext x
  by_cases h : rr k j x ∈ B
  · rw [Finset.sum_eq_single (rr k j x)]
    · rw [indicator_of_mem (by simp)]
    · intro b _ hb; rw [indicator_of_notMem (by simpa using hb.symm)]
    · exact fun h'=>absurd h h'
  · rw [Finset.sum_eq_zero,not_not.1 (mt (hg _) h)]
    intro b hb; rw [indicator_of_notMem]
    simp only [mem_preimage,mem_singleton_iff]; rintro rfl; exact h hb
 have I : ∀ c : ℝ,∀ n : ℤ,{t : ℝ | ⌊(t - c)/dl k j⌋ = n} = Ico (dl k j*n+c) (dl k j*n+c+dl k j):=by
  intro c n; ext t
  rw [mem_ofPred_eq,Int.floor_eq_iff,le_div_iff₀ d,div_lt_iff₀ d,mem_Ico]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> nlinarith
 have V : ∀ a : Z,volume (rr k j ⁻¹' {a}) = ENNReal.ofReal (dl k j^3):=by
  intro a
  have s : rr k j ⁻¹' {a} = (Ico (dl k j*a.1+0) (dl k j*a.1+0+dl k j) ×ˢ Ico (dl k j*a.2.1+0) (dl k j*a.2.1+0+dl k j)) ×ˢ Ico (dl k j*a.2.2+k/2) (dl k j*a.2.2+k/2+dl k j):=by
   rw [←I,←I,←I]; ext x
   simp only [rr,mem_preimage,mem_singleton_iff,mem_prod,mem_ofPred_eq,sub_zero,Prod.ext_iff,and_assoc]
  rw [s,Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod]
  simp only [Real.volume_Ico,add_sub_cancel_left]
  rw [←ENNReal.ofReal_mul d.le,←ENNReal.ofReal_mul (by positivity)]
  congr 1; ring
 have M : ∀ a : Z,MeasurableSet (rr k j ⁻¹' {a}):=fun a=>rr_meas k j (measurableSet_singleton a)
 rw [e,integral_finsetSum,Finset.mul_sum]
 · refine Finset.sum_congr rfl fun a _=>?_
   rw [integral_indicator (M a),setIntegral_const,Measure.real,V,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
 · intro a _
   exact (integrable_indicator_iff (M a)).2 (integrableOn_const (by rw [V]; exact ENNReal.ofReal_ne_top))

/-! ### Domination -/
def ps (A t : ℝ) : ℝ:=if |t| ≤ A then |t| ^ (-(1/2) : ℝ) else 0
lemma ps_nonneg (A t : ℝ) : 0≤ps A t:=by unfold ps; split <;> positivity
lemma ps_int (A : ℝ) : Integrable (ps A):=by
 set φ : ℝ → ℝ:=(Ioc 0 A).indicator fun t=>t^(-(1/2) : ℝ)
 have h : Integrable φ:=(integrable_indicator_iff measurableSet_Ioc).2 ((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=A) (by norm_num)).1)
 refine (h.add h.comp_neg).congr (ae_of_all _ fun t=>?_)
 simp only [Pi.add_apply,φ,indicator,mem_Ioc,ps]
 rcases lt_trichotomy t 0 with s | s | s
 · rw [abs_of_neg s,ite_eq_right (by intro h; linarith [h.1]),zero_add]
   simp only [neg_pos,s,true_and]
 · subst s; simp
 · rw [abs_of_pos s,ite_eq_right (c:=0 < -t ∧ _) (by intro h; linarith [h.1]),add_zero]
   simp only [s,true_and]
/-- The dominating function. -/
def DD (k : ℝ) (x : P) : ℝ:=8*(ps 4 (Ps x).1*ps 23 ((Ps x).2 - (1 - k^2/4)))
lemma DD_int (k : ℝ) : Integrable (DD k):=by
 have a : Integrable (fun w : ℝ × ℝ=>ps 4 w.1*ps 23 (w.2 - (1 - k^2/4))) ((volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ)))):=(ps_int 4).mul_prod (((ps_int 23).comp_sub_right (1 - k^2/4)).restrict)
 have b : Integrable (fun w : ℝ × ℝ=>ps 4 w.1*ps 23 (w.2 - (1 - k^2/4))) (Measure.map Ps volume):=by
  rw [Ps_map]; exact a.smul_measure ENNReal.ofReal_ne_top
 exact (b.comp_measurable Ps_meas).const_mul 8
lemma fk_abs (k : ℝ) (q : P) : |fk k q| ≤ 1:=by
 unfold fk occ; split_ifs <;> norm_num
lemma supp (k0 : 0<k) (k1 : k≤1/2) {q : P} (h : fk k q ≠ 0) : q.1.1^2<1 ∧ q.1.2^2<1 ∧ |q.2| ≤ 5/4 ∧ |q.1.1^2+q.1.2^2+q.2^2 - (1 - k^2/4)| ≤ k * |q.2|:=by
 have c : (q.1.1^2+q.1.2^2+(q.2 - k/2)^2<1 ∧ 1≤q.1.1^2+q.1.2^2+(q.2+k/2)^2) ∨ (q.1.1^2+q.1.2^2+(q.2+k/2)^2<1 ∧ 1≤q.1.1^2+q.1.2^2+(q.2 - k/2)^2):=by
  unfold fk occ at h
  by_cases a : q.1.1^2+q.1.2^2+(q.2 - k/2)^2<1 <;> by_cases b : q.1.1^2+q.1.2^2+(q.2+k/2)^2<1
  · simp [a,b] at h
  · exact Or.inl ⟨a,not_lt.1 b⟩
  · exact Or.inr ⟨b,not_lt.1 a⟩
  · simp [a,b] at h
 have s1:=sq_nonneg q.1.1
 have s2:=sq_nonneg q.1.2
 rcases c with ⟨a,b⟩ | ⟨a,b⟩
 · have z : |q.2 - k/2| < 1:=by
    rw [←sq_lt_one_iff_abs_lt_one]; nlinarith
   have z:=abs_lt.1 z
   refine ⟨by nlinarith [sq_nonneg (q.2 - k/2)],by nlinarith [sq_nonneg (q.2 - k/2)],abs_le.2 ⟨by linarith,by linarith⟩,?_⟩
   have p : 0≤q.2:=by nlinarith
   rw [abs_of_nonneg p,abs_le]; constructor <;> nlinarith
 · have z : |q.2+k/2| < 1:=by
    rw [←sq_lt_one_iff_abs_lt_one]; nlinarith
   have z:=abs_lt.1 z
   refine ⟨by nlinarith [sq_nonneg (q.2+k/2)],by nlinarith [sq_nonneg (q.2+k/2)],abs_le.2 ⟨by linarith,by linarith⟩,?_⟩
   have p : q.2≤0:=by nlinarith
   rw [abs_of_nonpos p,abs_le]; constructor <;> nlinarith
lemma height (k0 : 0<k) (j0 : 0<j) (a : Z) : (qz k j a).2 = dl k j/2*((2*a.2.2+j : ℤ) : ℝ):=by
 have : (j:ℝ) ≠ 0:=by positivity
 unfold qz dl; push_cast; field_simp
lemma height_low (k0 : 0<k) (j0 : 0<j) {a : Z} (h : (qz k j a).2 ≠ 0) : dl k j/2 ≤ |(qz k j a).2|:=by
 rw [height k0 j0] at h ⊢
 have i : (2*a.2.2+j : ℤ) ≠ 0:=by rintro e; rw [e] at h; simp at h
 have i : (1:ℝ) ≤ |((2*a.2.2+j : ℤ) : ℝ)|:=by
  rw [←Int.cast_abs]; exact_mod_cast Int.one_le_abs i
 have d:=dl_pos k0 j0
 rw [abs_mul,abs_of_pos (by positivity : 0<dl k j/2)]
 nlinarith
lemma J_dom (k0 : 0<k) (k1 : k≤1/2) : ∀ᵐ x : P,∀ j,0<j → |J k (Qr k j x)| ≤ DD k x:=by
 have h1 : ∀ᵐ w ∂(Measure.map Ps volume),w.1 ≠ 0 ∧ w.2 ≠ 1 - k^2/4:=by
  rw [Ps_map]
  refine Measure.ae_smul_measure ?_ _
  refine Filter.Eventually.and ?_ ?_
  · exact (Measure.quasiMeasurePreserving_fst (μ:=(volume : Measure ℝ)) (ν:=volume.restrict (Ioi (0:ℝ)))).ae (Measure.ae_ne volume 0)
  · exact (Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure ℝ)) (ν:=volume.restrict (Ioi (0:ℝ)))).ae (ae_restrict_of_ae (Measure.ae_ne volume _))
 filter_upwards [ae_of_ae_map Ps_meas.aemeasurable h1] with x hx j j0
 obtain ⟨z0,s0⟩:=hx
 have D0 : 0≤DD k x:=by
  unfold DD; have:=ps_nonneg 4 (Ps x).1
  have:=ps_nonneg 23 ((Ps x).2 - (1 - k^2/4)); positivity
 by_cases f : fk k (Qr k j x) = 0
 · unfold J; rw [f,zero_div,abs_zero]; exact D0
 by_cases y : (Qr k j x).2 = 0
 · unfold J; rw [y,div_zero,abs_zero]; exact D0
 obtain ⟨a1,a2,a3,a4⟩:=supp k0 k1 f
 obtain ⟨b1,b2,b3⟩:=Qr_near k0 j0 x
 have d0:=dl_pos k0 j0
 have d1:=dl_le k0 k1 j0
 have l : dl k j/2 ≤ |(Qr k j x).2|:=height_low k0 j0 y
 set q:=Qr k j x
 set d:=dl k j
 set t:=|q.2| with ht
 have t0 : 0<t:=abs_pos.2 y
 have sqd : ∀ {u w : ℝ},u^2<1 → |u - w| ≤ d → |w^2 - u^2| ≤ 3*d ∧ |w| ≤ 3/2:=by
  intro u w hu h
  have hu:=abs_lt.1 ((sq_lt_one_iff_abs_lt_one u).1 hu)
  have h:=abs_le.1 h
  refine ⟨?_,abs_le.2 ⟨by linarith,by linarith⟩⟩
  have : w^2 - u^2 = (w - u)*(w+u):=by ring
  rw [this,abs_mul,mul_comm (3:ℝ)]
  exact mul_le_mul (abs_le.2 ⟨by linarith,by linarith⟩) (abs_le.2 ⟨by linarith,by linarith⟩) (abs_nonneg _) d0.le
 obtain ⟨c1,e1⟩:=sqd a1 b1
 obtain ⟨c2,e2⟩:=sqd a2 b2
 have z1 : |x.2| ≤ 3*t:=by
  have : |x.2| ≤ |q.2| + |q.2 - x.2|:=by
   have:=abs_sub_abs_le_abs_sub x.2 q.2; rw [abs_sub_comm x.2] at this; linarith
  linarith
 have s1 : |x.1.1^2+x.1.2^2 - (1 - k^2/4)| ≤ 18*t:=by
  have q2 : q.2^2≤5/4*t:=by
   rw [←sq_abs,←ht]; nlinarith
  have q3:=sq_nonneg q.2
  have a4:=abs_le.1 a4
  have c1:=abs_le.1 c1
  have c2:=abs_le.1 c2
  have : k*t≤1/2*t:=mul_le_mul_of_nonneg_right k1 t0.le
  rw [abs_le]; constructor <;> linarith [a4.1,a4.2,c1.1,c1.2,c2.1,c2.2]
 set X:=|x.2| with hX
 set S:=|x.1.1^2+x.1.2^2 - (1 - k^2/4)| with hS
 have X0 : 0<X:=abs_pos.2 z0
 have S0 : 0<S:=abs_pos.2 (sub_ne_zero.2 s0)
 have dv : DD k x = 8*(X^(-(1/2) : ℝ)*S^(-(1/2) : ℝ)):=by
  unfold DD ps Ps
  rw [ite_eq_left (by show X≤4; linarith),ite_eq_left (by show S≤23; linarith)]
 rw [dv,←mul_rpow X0.le S0.le,rpow_neg (by positivity),←sqrt_eq_rpow]
 have r : √(X*S)≤8*t:=by
  rw [sqrt_le_left (by positivity)]
  calc X*S≤3*t*(18*t):=mul_le_mul z1 s1 S0.le (by positivity)
      _≤_:=by nlinarith [sq_nonneg t]
 have r0 : 0<√(X*S):=sqrt_pos.2 (by positivity)
 unfold J
 rw [abs_div,div_le_iff₀ t0,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ r0]
 calc |fk k q| * √(X*S)≤1*√(X*S):=mul_le_mul_of_nonneg_right (fk_abs k q) r0.le
     _≤8*t:=by rw [one_mul]; exact r

/-! ### Pointwise limits -/
lemma occ_lim {q : P} (h : q.1.1^2+q.1.2^2+q.2^2 ≠ 1) {u : ℕ → P} (hu : Tendsto u atTop (𝓝 q)) : Tendsto (fun j=>occ (u j)) atTop (𝓝 (occ q)):=by
 have c : Continuous fun q : P=>q.1.1^2+q.1.2^2+q.2^2:=by fun_prop
 have t:=(c.tendsto q).comp hu
 refine tendsto_const_nhds.congr' ?_
 rcases lt_or_gt_of_ne h with l | l
 · filter_upwards [t.eventually_lt_const l] with j hj
   have hj : (u j).1.1^2+(u j).1.2^2+(u j).2^2<1:=hj
   unfold occ; rw [ite_eq_left l,ite_eq_left hj]
 · filter_upwards [t.eventually_const_lt l] with j hj
   have hj : 1<(u j).1.1^2+(u j).1.2^2+(u j).2^2:=hj
   unfold occ; rw [ite_eq_right l.not_gt,ite_eq_right (not_lt.2 (le_of_lt hj))]
lemma sphere_null (c : ℝ) : ∀ᵐ x : P,x.1.1^2+x.1.2^2+(x.2+c)^2 ≠ 1:=by
 have m : MeasurableSet {x : P | x.1.1^2+x.1.2^2+(x.2+c)^2 ≠ 1}:=(measurableSet_eq_fun (by fun_prop) measurable_const).compl
 rw [Measure.volume_eq_prod]
 refine (Measure.ae_prod_iff_ae_ae m).2 (ae_of_all _ fun y=>?_)
 have f : ({-c+√(1 - (y.1^2+y.2^2)),-c - √(1 - (y.1^2+y.2^2))} : Set ℝ).Finite:=Set.toFinite _
 filter_upwards [f.countable.ae_notMem volume] with z hz h
 refine hz ?_
 have h : y.1^2+y.2^2+(z+c)^2 = 1:=h
 have r : √(1 - (y.1^2+y.2^2)) = |z+c|:=by
  rw [show 1 - (y.1^2+y.2^2) = (z+c)^2 by linarith,sqrt_sq_eq_abs]
 rw [r]
 rcases abs_cases (z+c) with ⟨a,-⟩ | ⟨a,-⟩ <;> rw [a]
 · left; ring
 · right; simp
lemma J_lim (k0 : 0<k) : ∀ᵐ x : P,x.2 ≠ 0 ∧ Tendsto (fun j=>J k (Qr k j x)) atTop (𝓝 (J k x)):=by
 have z : ∀ᵐ x : P,x.2 ≠ 0:=by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
 filter_upwards [sphere_null (k/2),sphere_null (-(k/2)),z] with x h1 h2 hz
 refine ⟨hz,?_⟩
 have q:=Qr_lim k0 x
 have q2:=(continuous_snd.tendsto x).comp q
 have q1:=(continuous_fst.tendsto x).comp q
 unfold J fk
 refine (Tendsto.sub ?_ ?_).div q2 hz
 · exact occ_lim (q:=(x.1,x.2 - k/2)) (by simpa [sub_eq_add_neg] using h2) (q1.prodMk_nhds (q2.sub_const _))
 · exact occ_lim (q:=(x.1,x.2+k/2)) h1 (q1.prodMk_nhds (q2.add_const _))
lemma dct {k C : ℝ} (k0 : 0<k) (k1 : k≤1/2) {K : ℕ → P → ℝ} {K' : P → ℝ} (Km : ∀ j,Measurable (K j)) (Kb : ∀ j,0<j → ∀ x,J k (Qr k j x) ≠ 0 → |K j x| ≤ C) (Kl : ∀ᵐ x,Tendsto (fun j=>K j x) atTop (𝓝 (K' x))) : Tendsto (fun j=>∫ x,J k (Qr k j x)*K j x) atTop (𝓝 (∫ x,J k x*K' x)):=by
 refine tendsto_integral_filter_of_dominated_convergence (fun x=>DD k x * |C|) (Eventually.of_forall fun j=>(((J_meas k).comp (Qr_meas k j)).mul (Km j)).aestronglyMeasurable) ?_ ((DD_int k).mul_const _) ?_
 · filter_upwards [eventually_gt_atTop 0] with j j0
   filter_upwards [J_dom k0 k1] with x hx
   rw [Real.norm_eq_abs,abs_mul]
   by_cases z : J k (Qr k j x) = 0
   · rw [z,abs_zero,zero_mul]
     exact mul_nonneg ((abs_nonneg _).trans (hx j j0)) (abs_nonneg _)
   · exact mul_le_mul (hx j j0) ((Kb j j0 x z).trans (le_abs_self C)) (abs_nonneg _) ((abs_nonneg _).trans (hx j j0))
 · filter_upwards [J_lim k0,Kl] with x a b using a.2.mul b
end R12.E12C.Limit
#print axioms R12.E12C.Box.exchange_second
#print axioms R12.E12C.Box.density_first
#print axioms R12.E12C.Limit.dct