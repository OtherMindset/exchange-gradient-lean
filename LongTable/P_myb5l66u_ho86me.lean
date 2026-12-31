import LongTable.P_myb43i2l_d2o0wy
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
Exchange gradient, E12C file 1 of 4 (supporting). A determinant of lowest energy of `h + ε V` in a finite
basis: its density matrix to second order in `ε` (`first`, `second`), a quadratic form of it (`Q_lim`),
existence (`ground_exists`). Then plane waves in a periodic box. Headline and reader's form: file 4.
-/
open Finset Filter Topology Matrix Real
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
namespace R12.E12C.Box
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- `γ` is the one-body density matrix (one spin) of a determinant of `N` orbitals with the lowest
energy for the one-body Hamiltonian `H`: a rank-`N` orthogonal projection that minimises `Tr(H γ)`. -/
def IsGround (H : Matrix ι ι ℂ) (N : ℕ) (γ : Matrix ι ι ℂ) : Prop:=γ.IsHermitian ∧ γ*γ = γ ∧ γ.trace = N ∧ ∀ γ' : Matrix ι ι ℂ,γ'.IsHermitian → γ'*γ' = γ' → γ'.trace = N → (H*γ).trace.re≤(H*γ').trace.re
lemma hs (C : Matrix ι ι ℂ) : (Cᴴ*C).trace.re = ∑ a,∑ b,‖C a b‖^2:=by
 rw [trace,sum_comm,Complex.re_sum]
 refine sum_congr rfl fun b _=>?_
 rw [diag_apply,mul_apply,Complex.re_sum]
 refine sum_congr rfl fun a _=>?_
 rw [conjTranspose_apply,Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
section comm
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
lemma IsGround.comm {H γ : Matrix ι ι ℂ} {N : ℕ} (h : IsGround H N γ) (hH : H.IsHermitian) : H*γ = γ*H:=by
 obtain ⟨g1,g2,g3,g4⟩:=h
 set C:=H*γ - γ*H with hC
 have Ca : Cᴴ = -C:=by
  rw [hC,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hH.eq,g1.eq]; abel
 let E : ℝ → Matrix ι ι ℂ:=fun t=>NormedSpace.exp (t • C)
 let E' : ℝ → Matrix ι ι ℂ:=fun t=>NormedSpace.exp (t • (-C))
 have adj : ∀ t,(E t)ᴴ = E' t:=by
  intro t
  show (NormedSpace.exp (t • C))ᴴ = NormedSpace.exp (t • (-C))
  rw [←Matrix.exp_conjTranspose,conjTranspose_smul,Ca]; simp
 have inv : ∀ t,E' t*E t = 1:=by
  intro t
  show NormedSpace.exp (t • (-C))*NormedSpace.exp (t • C) = 1
  rw [←Matrix.exp_add_of_commute _ _ (by
   rw [smul_neg]; exact (Commute.refl _).neg_left)]
  rw [smul_neg,neg_add_cancel,NormedSpace.exp_zero]
 let F : ℝ → ℝ:=fun t=>(H*(E t*γ*E' t)).trace.re
 have mn : ∀ t,F 0≤F t:=by
  intro t
  have e0 : E 0*γ*E' 0 = γ:=by
   simp [E,E',NormedSpace.exp_zero]
  show (H*(E 0*γ*E' 0)).trace.re≤_
  rw [e0]
  refine g4 _ ?_ ?_ ?_
  · show (E t*γ*E' t)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,g1.eq,←adj,conjTranspose_conjTranspose,mul_assoc]
  · calc E t*γ*E' t*(E t*γ*E' t) = E t*γ*(E' t*E t)*γ*E' t:=by simp only [mul_assoc]
        _ = E t*(γ*γ)*E' t:=by rw [inv,mul_one]; simp only [mul_assoc]
        _ = _:=by rw [g2]
  · rw [trace_mul_comm,←mul_assoc,inv,one_mul,g3]
 have d1 : HasDerivAt E C 0:=by
  have:=hasDerivAt_exp_smul_const (𝕂:=ℝ) C (0:ℝ)
  rw [zero_smul,NormedSpace.exp_zero,one_mul] at this
  exact this
 have d2 : HasDerivAt E' (-C) 0:=by
  have:=hasDerivAt_exp_smul_const (𝕂:=ℝ) (-C) (0:ℝ)
  rw [zero_smul,NormedSpace.exp_zero,one_mul] at this
  exact this
 have d3 : HasDerivAt (fun t=>H*(E t*γ*E' t)) (H*(C*γ - γ*C)) 0:=by
  have:=HasDerivAt.const_mul H (HasDerivAt.mul (HasDerivAt.mul_const d1 γ) d2)
  have z : E 0 = 1:=by simp [E,NormedSpace.exp_zero]
  have z' : E' 0 = 1:=by simp [E',NormedSpace.exp_zero]
  rw [z,z'] at this
  refine HasDerivAt.congr_deriv this ?_
  rw [mul_one,one_mul,mul_neg,←sub_eq_add_neg]
 let T : Matrix ι ι ℂ →ₗ[ℝ] ℝ:=⟨⟨fun X=>X.trace.re,by intro x y; simp⟩,by intro r x; simp [trace_smul]⟩
 have d4 : HasDerivAt F (H*(C*γ - γ*C)).trace.re 0:=HasFDerivAt.comp_hasDerivAt (0:ℝ) (LinearMap.toContinuousLinearMap T).hasFDerivAt d3
 have z:=IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall mn) d4
 have t : (H*(C*γ - γ*C)).trace = (Cᴴ*C).trace:=by
  have e1 : (H*(C*γ)).trace = (γ*H*C).trace:=by
   rw [←mul_assoc,trace_mul_comm,mul_assoc]
  rw [Ca,mul_sub,trace_sub,e1,←mul_assoc,←trace_sub,←sub_mul]
  congr 2
  rw [hC]; abel
 rw [t,hs] at z
 have : C = 0:=by
  ext a b
  have h1:=(sum_eq_zero_iff_of_nonneg (fun a _=>sum_nonneg fun b _=>sq_nonneg ‖C a b‖)).1 z a (mem_univ _)
  have h2:=(sum_eq_zero_iff_of_nonneg (fun b _=>sq_nonneg ‖C a b‖)).1 h1 b (mem_univ _)
  simpa using h2
 exact sub_eq_zero.1 this
end comm

/-! ### Second-order expansion of the ground-state projection -/
/-- Occupation numbers as a function. -/
def oc (S : ι → Prop) [DecidablePred S] (a : ι) : ℝ:=if S a then 1 else 0
/-- First-order density matrix. -/
def g1 (e : ι → ℝ) (V : Matrix ι ι ℂ) (S : ι → Prop) [DecidablePred S] (a b : ι) : ℂ:=V a b*((oc S a - oc S b)/(e a - e b) : ℝ)
/-- One-body Hamiltonian. -/
def Hm (e : ι → ℝ) (V : Matrix ι ι ℂ) (ε : ℝ) : Matrix ι ι ℂ:=diagonal (fun a=>(e a : ℂ))+(ε : ℂ) • V
def P0 (S : ι → Prop) [DecidablePred S] : Matrix ι ι ℂ:=diagonal fun a=>(oc S a : ℂ)
section expand
variable {e : ι → ℝ} {V : Matrix ι ι ℂ} {S : ι → Prop} [DecidablePred S] {μ g : ℝ}
lemma Hm_herm (hV : V.IsHermitian) (ε : ℝ) : (Hm e V ε).IsHermitian:=by
 unfold Hm
 refine IsHermitian.add ?_ ?_
 · rw [isHermitian_diagonal_iff]; intro a; exact Complex.conj_ofReal _
 · unfold IsHermitian; rw [conjTranspose_smul,hV.eq]; simp
lemma oc_sq (a : ι) : oc S a*oc S a = oc S a:=by unfold oc; split <;> norm_num
lemma P0_ok : (P0 S).IsHermitian ∧ P0 S*P0 S = P0 S ∧ (P0 S).trace = ((Finset.univ.filter S).card : ℕ):=by
 refine ⟨?_,?_,?_⟩
 · unfold P0; rw [isHermitian_diagonal_iff]; intro a; exact Complex.conj_ofReal _
 · unfold P0; rw [diagonal_mul_diagonal]; congr 1; funext a; rw [←Complex.ofReal_mul,oc_sq]
 · unfold P0; rw [trace_diagonal,←Complex.ofReal_sum]; simp [oc]
variable (hV : V.IsHermitian) (g0 : 0<g) (h1 : ∀ a,S a → e a≤μ - g) (h2 : ∀ a,¬ S a → μ+g≤e a)
include g0 h1 h2 in
lemma dev {ε : ℝ} {γ : Matrix ι ι ℂ} (h : IsGround (Hm e V ε) (Finset.univ.filter S).card γ) (a b : ι) : ‖(γ - P0 S) a b‖≤(∑ a,∑ b,‖V a b‖)/g * |ε|:=by
 obtain ⟨k1,k2,k3,k4⟩:=h
 obtain ⟨p1,p2,p3⟩:=P0_ok (S:=S)
 have mn:=k4 _ p1 p2 p3
 set N:=(Finset.univ.filter S).card
 set δ:=γ - P0 S with hδ
 set D : ℝ:=∑ a,∑ b,‖δ a b‖^2 with hD
 have dh : δᴴ = δ:=by rw [hδ,conjTranspose_sub,k1.eq,p1.eq]
 set x : ι → ℝ:=fun a=>(γ a a).re with hx
 have x0 : ∀ a,0≤x a ∧ x a≤1:=by
  intro a
  have e1 : x a = ∑ b,‖γ a b‖^2:=by
   have : γ a a = ∑ b,γ a b*γ b a:=by
    conv_lhs=>rw [←k2]
    rfl
   show (γ a a).re = _
   rw [this,Complex.re_sum]
   refine sum_congr rfl fun b _=>?_
   rw [←k1.apply b a,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have p : 0≤x a:=by rw [e1]; positivity
  have q : x a^2≤x a:=by
   have : ‖γ a a‖^2≤x a:=by
    rw [e1]; exact single_le_sum (f:=fun b=>‖γ a b‖^2) (fun b _=>sq_nonneg _) (mem_univ a)
   have r:=Complex.abs_re_le_norm (γ a a)
   have : x a^2≤‖γ a a‖^2:=by
    rw [←sq_abs (x a)]; exact pow_le_pow_left₀ (abs_nonneg _) r 2
   linarith
  exact ⟨p,by nlinarith⟩
 have xs : ∑ a,x a = N:=by
  have:=congrArg Complex.re k3
  simpa [trace,Complex.re_sum,hx] using this
 have ns : ∑ a,oc S a = N:=by simp [oc,N]
 have Dv : D = ∑ a,(oc S a+x a - 2*(oc S a*x a)):=by
  rw [hD,←hs,dh,hδ,sub_mul,mul_sub,mul_sub,k2,p2,trace_sub,trace_sub,trace_sub,k3,p3,trace_mul_comm γ]
  have t : (P0 S*γ).trace.re = ∑ a,oc S a*x a:=by
   unfold P0
   simp [trace,Complex.re_sum,diagonal_mul,hx]
  simp only [Complex.sub_re,t,Complex.natCast_re]
  rw [sum_sub_distrib,sum_add_distrib,xs,ns,←mul_sum]; ring
 have en : (diagonal (fun a=>(e a : ℂ))*δ).trace.re = ∑ a,e a*(x a - oc S a):=by
  simp [trace,Complex.re_sum,diagonal_mul,hx,hδ,P0]
 have low : g*D≤∑ a,e a*(x a - oc S a):=by
  have : ∑ a,e a*(x a - oc S a) = ∑ a,(e a - μ)*(x a - oc S a):=by
   simp only [sub_mul,sum_sub_distrib,←mul_sum,xs,ns,sub_self,mul_zero,sub_zero]
  rw [this,Dv,mul_sum]
  refine sum_le_sum fun a _=>?_
  have:=x0 a
  unfold oc
  by_cases s : S a
  · have:=h1 a s; simp only [s,ite_true]; nlinarith
  · have:=h2 a s; simp only [s,ite_false]; nlinarith
 have D0 : 0≤D:=by positivity
 have ent : ∀ a b,‖δ a b‖≤√D:=by
  intro a b
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖δ a b‖^2≤∑ b,‖δ a b‖^2:=single_le_sum (f:=fun b=>‖δ a b‖^2) (fun b _=>sq_nonneg _) (mem_univ b)
      _≤D:=single_le_sum (f:=fun a=>∑ b,‖δ a b‖^2) (fun a _=>sum_nonneg fun b _=>sq_nonneg _) (mem_univ a)
 have Vb : |(V*δ).trace.re| ≤ (∑ a,∑ b,‖V a b‖)*√D:=by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [trace,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _=>?_)
  rw [diag_apply,mul_apply,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _=>?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ent b a) (norm_nonneg _)
 have key : g*D ≤ |ε| * ((∑ a,∑ b,‖V a b‖)*√D):=by
  have m : (Hm e V ε*δ).trace.re≤0:=by
   rw [hδ,mul_sub,trace_sub,Complex.sub_re]; linarith
  unfold Hm at m
  rw [add_mul,trace_add,Complex.add_re,en,smul_mul_assoc,trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at m
  have:=mul_le_mul_of_nonneg_left Vb (abs_nonneg ε)
  rw [←abs_mul] at this
  linarith [neg_abs_le (ε*(V*δ).trace.re)]
 refine (ent a b).trans ?_
 rw [div_mul_eq_mul_div,le_div_iff₀ g0]
 rcases (Real.sqrt_nonneg D).eq_or_lt with z | z
 · rw [←z,zero_mul]; positivity
 · have s:=Real.mul_self_sqrt D0
   have : √D*(√D*g)≤√D*((∑ a,∑ b,‖V a b‖) * |ε|):=by
    calc _ = g*D:=by rw [←mul_assoc,s,mul_comm]
        _≤_:=key
        _ = _:=by ring
   exact le_of_mul_le_mul_left this z
variable {γ : ℝ → Matrix ι ι ℂ} (h : ∀ ε,IsGround (Hm e V ε) (Finset.univ.filter S).card (γ ε))
include g0 h1 h2 h in
lemma dev_zero (a b : ι) : Tendsto (fun ε=>(γ ε - P0 S) a b) (𝓝[≠] 0) (𝓝 0):=by
 have t : Tendsto (fun ε : ℝ=>(∑ a,∑ b,‖V a b‖)/g * |ε|) (𝓝[≠] 0) (𝓝 0):=by
  have:=((continuous_abs.tendsto (0:ℝ)).const_mul ((∑ a,∑ b,‖V a b‖)/g)).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  simpa using this
 exact squeeze_zero_norm (fun ε=>dev g0 h1 h2 (h ε) a b) t
lemma block {G : Matrix ι ι ℂ} (k2 : G*G = G) {a b : ι} (s : S a ↔ S b) : (G - P0 S) a b = (1 - 2*oc S a : ℝ)*∑ c,(G - P0 S) a c*(G - P0 S) c b:=by
 have p2:=(P0_ok (S:=S)).2.1
 set δ:=G - P0 S with hδ
 have e1 : δ = P0 S*δ+δ*P0 S+δ*δ:=by
  have : G = δ+P0 S:=by rw [hδ]; abel
  rw [this,add_mul,mul_add,mul_add,p2] at k2
  have : δ = δ*δ+δ*P0 S+(P0 S*δ+P0 S) - P0 S:=by rw [k2]; abel
  conv_lhs=>rw [this]
  abel
 have e2:=congrFun (congrFun e1 a) b
 have o : oc S b = oc S a:=by unfold oc; simp only [s]
 simp only [Matrix.add_apply] at e2
 unfold P0 at e2
 rw [diagonal_mul,mul_diagonal,o,mul_apply] at e2
 set z:=∑ c,δ a c*δ c b
 have q : oc S a = 0 ∨ oc S a = 1:=by unfold oc; split <;> simp
 rcases q with q | q <;> rw [q] at e2 ⊢ <;> push_cast at e2 ⊢
 · linear_combination e2
 · linear_combination -e2
include g0 h1 h2 in
lemma e_ne {a b : ι} (s : ¬ (S a ↔ S b)) : e a - e b ≠ 0:=by
 intro z
 by_cases x : S a <;> by_cases y : S b
 · exact s (by simp [x,y])
 · linarith [h1 a x,h2 b y]
 · linarith [h1 b y,h2 a x]
 · exact s (by simp [x,y])
include hV g0 h1 h2 h in
lemma first (a b : ι) : Tendsto (fun ε : ℝ=>(γ ε - P0 S) a b/ε) (𝓝[≠] 0) (𝓝 (g1 e V S a b)):=by
 have z:=dev_zero g0 h1 h2 h
 by_cases s : S a ↔ S b
 · have gz : g1 e V S a b = 0:=by
    have : oc S a = oc S b:=by unfold oc; simp only [s]
    unfold g1; rw [this]; simp
   rw [gz]
   set C:=(∑ a,∑ b,‖V a b‖)/g
   have t : Tendsto (fun ε : ℝ=>∑ c,C*‖(γ ε - P0 S) c b‖) (𝓝[≠] 0) (𝓝 0):=by
    have:=tendsto_finsetSum Finset.univ fun c _=>((z c b).norm.const_mul C)
    simpa using this
   refine squeeze_zero_norm' ?_ t
   filter_upwards [self_mem_nhdsWithin] with ε e0
   have e0 : 0 < |ε|:=abs_pos.2 e0
   rw [block (h ε).2.1 s,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,div_le_iff₀ e0,sum_mul]
   have o : |1 - 2*oc S a| = 1:=by unfold oc; split <;> norm_num
   rw [o,one_mul]
   refine (norm_sum_le _ _).trans (sum_le_sum fun c _=>?_)
   rw [norm_mul]
   calc _≤C * |ε| * ‖(γ ε - P0 S) c b‖:=mul_le_mul_of_nonneg_right (dev g0 h1 h2 (h ε) a c) (norm_nonneg _)
       _ = _:=by ring
 · have ne:=e_ne g0 h1 h2 s
   have nab : a ≠ b:=by rintro rfl; exact s Iff.rfl
   have ge : ∀ c d,Tendsto (fun ε=>γ ε c d) (𝓝[≠] 0) (𝓝 (P0 S c d)):=by
    intro c d
    have:=(z c d).add_const (P0 S c d)
    rw [zero_add] at this
    exact this.congr fun ε=>by simp
   have t : Tendsto (fun ε : ℝ=>-(∑ c,V a c*γ ε c b - ∑ c,γ ε a c*V c b)/((e a - e b : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 (-(∑ c,V a c*P0 S c b - ∑ c,P0 S a c*V c b)/((e a - e b : ℝ) : ℂ))):=((tendsto_finsetSum _ fun c _=>(ge c b).const_mul _).sub (tendsto_finsetSum _ fun c _=>(ge a c).mul_const _)).neg.div_const _
   have v : -(∑ c,V a c*P0 S c b - ∑ c,P0 S a c*V c b)/((e a - e b : ℝ) : ℂ) = g1 e V S a b:=by
    have x1 : ∑ c,V a c*P0 S c b = V a b*oc S b:=by
     rw [←mul_apply]; unfold P0; rw [mul_diagonal]
    have x2 : ∑ c,P0 S a c*V c b = oc S a*V a b:=by
     rw [←mul_apply]; unfold P0; rw [diagonal_mul]
    rw [x1,x2]; unfold g1; push_cast; ring
   rw [v] at t
   refine t.congr' ?_
   filter_upwards [self_mem_nhdsWithin] with ε e0
   have e0 : (ε : ℂ) ≠ 0:=Complex.ofReal_ne_zero.2 e0
   have ne' : ((e a - e b : ℝ) : ℂ) ≠ 0:=Complex.ofReal_ne_zero.2 ne
   have c:=congrFun (congrFun ((h ε).comm (Hm_herm hV ε)) a) b
   unfold Hm at c
   rw [add_mul,mul_add,Matrix.add_apply,Matrix.add_apply,diagonal_mul,mul_diagonal,smul_mul_assoc,mul_smul_comm,Matrix.smul_apply,Matrix.smul_apply,mul_apply,mul_apply,smul_eq_mul,smul_eq_mul] at c
   have p : (γ ε - P0 S) a b = γ ε a b:=by
    unfold P0; rw [Matrix.sub_apply,diagonal_apply_ne _ nab,sub_zero]
   rw [p,div_eq_div_iff ne' e0]
   push_cast
   linear_combination -c
def g2 (e : ι → ℝ) (V : Matrix ι ι ℂ) (S : ι → Prop) [DecidablePred S] (a : ι) : ℂ:=(1 - 2*oc S a : ℝ)*∑ c,g1 e V S a c*g1 e V S c a
include hV g0 h1 h2 h in
lemma second (a : ι) : Tendsto (fun ε : ℝ=>(γ ε - P0 S) a a/(ε : ℂ)^2) (𝓝[≠] 0) (𝓝 (g2 e V S a)):=by
 have f:=first hV g0 h1 h2 h
 refine ((tendsto_finsetSum Finset.univ fun c _=>(f a c).mul (f c a)).const_mul ((1 - 2*oc S a : ℝ) : ℂ)).congr fun ε=>?_
 rw [block (h ε).2.1 (Iff.refl (S a)),mul_div_assoc,sum_div]
 congr 1
 exact sum_congr rfl fun c _=>by rw [div_mul_div_comm,sq]
/-- A quadratic form in the density matrix. -/
def Qf (w : ι → ι → ι → ι → ℝ) (G : Matrix ι ι ℂ) : ℂ:=∑ a,∑ b,∑ c,∑ d,(w a b c d : ℂ)*(G a b*conj (G c d))
include hV g0 h1 h2 h in
lemma Q_lim {w : ι → ι → ι → ι → ℝ} (w0 : ∀ a c d,c ≠ d → w a a c d = 0) (ws : ∀ a b c d,w a b c d = w c d a b) : Tendsto (fun ε : ℝ=>(Qf w (γ ε) - Qf w (P0 S))/(ε : ℂ)^2) (𝓝[≠] 0) (𝓝 ((∑ a,∑ c,((w a a c c*oc S a : ℝ) : ℂ)*(g2 e V S c+conj (g2 e V S c)))+∑ a,∑ b,∑ c,∑ d,(w a b c d : ℂ)*(g1 e V S a b*conj (g1 e V S c d)))):=by
 have f:=first hV g0 h1 h2 h
 have s:=second hV g0 h1 h2 h
 have cj : ∀ {u : ℝ → ℂ} {z : ℂ},Tendsto u (𝓝[≠] 0) (𝓝 z) → Tendsto (fun ε=>conj (u ε)) (𝓝[≠] 0) (𝓝 (conj z)):=fun t=>(Complex.continuous_conj.tendsto _).comp t
 refine ((tendsto_finsetSum _ fun a _=>tendsto_finsetSum _ fun c _=>((s c).add (cj (s c))).const_mul _).add (tendsto_finsetSum _ fun a _=>tendsto_finsetSum _ fun b _=>tendsto_finsetSum _ fun c _=>tendsto_finsetSum _ fun d _=>((f a b).mul (cj (f c d))).const_mul _)).congr fun ε=>?_
 set δ:=γ ε - P0 S with hδ
 have G : γ ε = P0 S+δ:=by rw [hδ]; abel
 have A : ∀ F : ι → ι → ℂ,∑ a,∑ b,(∑ c,∑ d,(w a b c d : ℂ)*(P0 S a b*F c d)) = ∑ a,∑ c,((w a a c c*oc S a : ℝ) : ℂ)*F c c:=by
  intro F
  refine sum_congr rfl fun a _=>?_
  rw [sum_eq_single a (fun b _ hb=>by
   refine sum_eq_zero fun c _=>sum_eq_zero fun d _=>?_
   unfold P0; rw [diagonal_apply_ne _ hb.symm]; ring) (fun h=>absurd (mem_univ a) h)]
  refine sum_congr rfl fun c _=>?_
  rw [sum_eq_single c (fun d _ hd=>by rw [w0 a c d hd.symm]; push_cast; ring) (fun h=>absurd (mem_univ c) h)]
  unfold P0; rw [diagonal_apply_eq]; push_cast; ring
 have rP : ∀ c d,conj (P0 S c d) = P0 S c d:=by
  intro c d; unfold P0; rw [diagonal_apply]; split <;> simp
 have B : ∀ F : ι → ι → ℂ,∑ a,∑ b,(∑ c,∑ d,(w a b c d : ℂ)*(F a b*conj (P0 S c d))) = ∑ a,∑ c,((w a a c c*oc S a : ℝ) : ℂ)*F c c:=by
  intro F
  rw [←A F]
  simp_rw [←sum_product' (s:=(Finset.univ : Finset ι)) (t:=(Finset.univ : Finset ι))]
  rw [sum_comm]
  refine sum_congr rfl fun p _=>sum_congr rfl fun q _=>?_
  rw [ws,rP]; ring
 have ex : Qf w (γ ε) - Qf w (P0 S) = (∑ a,∑ c,((w a a c c*oc S a : ℝ) : ℂ)*(δ c c+conj (δ c c)))+∑ a,∑ b,∑ c,∑ d,(w a b c d : ℂ)*(δ a b*conj (δ c d)):=by
  have a1:=A fun c d=>conj (δ c d)
  have b1:=B fun c d=>δ c d
  simp_rw [mul_add,sum_add_distrib]
  rw [←a1,←b1]
  unfold Qf; rw [G]
  simp_rw [←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>sum_congr rfl fun d _=>?_
  simp only [Matrix.add_apply,map_add]; ring
 rw [ex,add_div]
 simp_rw [sum_div]
 congr 1
 · refine sum_congr rfl fun a _=>sum_congr rfl fun c _=>?_
   simp only [map_div₀,map_pow,Complex.conj_ofReal]; ring
 · refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>sum_congr rfl fun d _=>?_
   simp only [map_div₀,Complex.conj_ofReal]; ring
end expand
/-- A minimiser exists. -/
theorem ground_exists (H : Matrix ι ι ℂ) (S : ι → Prop) [DecidablePred S] : ∃ γ,IsGround H (Finset.univ.filter S).card γ:=by
 set N:=(Finset.univ.filter S).card
 let K : Set (ι → ι → ℂ):={G | (of G).IsHermitian ∧ of G*of G = of G ∧ (of G).trace = N}
 have c1 : Continuous fun G : ι → ι → ℂ=>of G:=continuous_id
 have cl : IsClosed K:=by
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_eq c1.matrix_conjTranspose c1
  · exact isClosed_eq (c1.matrix_mul c1) c1
  · exact isClosed_eq c1.matrix_trace continuous_const
 have bd : Bornology.IsBounded K:=by
  refine (Metric.isBounded_closedBall (x:=(0 : ι → ι → ℂ)) (r:=1)).subset fun G hG=>?_
  obtain ⟨k1,k2,-⟩:=hG
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro b
  have e1 : (G a a).re = ∑ b,‖G a b‖^2:=by
   have : G a a = ∑ b,G a b*G b a:=by
    conv_lhs=>rw [show G a a = of G a a from rfl,←k2]
    rfl
   rw [this,Complex.re_sum]
   refine sum_congr rfl fun b _=>?_
   have : G b a = conj (G a b):=(k1.apply b a).symm
   rw [this,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have l : ∀ b,‖G a b‖^2≤(G a a).re:=fun b=>by
   rw [e1]; exact single_le_sum (f:=fun b=>‖G a b‖^2) (fun b _=>sq_nonneg _) (mem_univ b)
  have r:=(le_abs_self _).trans (Complex.abs_re_le_norm (G a a))
  have q:=l a
  have : ‖G a a‖≤1:=by nlinarith [norm_nonneg (G a a)]
  nlinarith [l b,norm_nonneg (G a b)]
 have cp : IsCompact K:=Metric.isCompact_of_isClosed_isBounded cl bd
 obtain ⟨γ,hγ,mn⟩:=cp.exists_isMinOn (f:=fun G=>(H*of G).trace.re) ⟨P0 S,P0_ok (S:=S)⟩ (Complex.continuous_re.comp ((continuous_const.matrix_mul c1).matrix_trace)).continuousOn
 exact ⟨of γ,hγ.1,hγ.2.1,hγ.2.2,fun γ' a b c=>mn (show (γ' : ι → ι → ℂ) ∈ K from ⟨a,b,c⟩)⟩
open R11.E11.Final (P nsq n en up v Ig)

/-! ### Electrons in a periodic box -/
/-- Labels of plane waves in a cube of side `L`. -/
abbrev Z:=ℤ × ℤ × ℤ
/-- The momentum `2π a / L`. -/
def pt (L : ℝ) (a : Z) : P:=((2*π/L*a.1,2*π/L*a.2.1),2*π/L*a.2.2)
/-- The label of the wave vector of the external potential, along the third axis. -/
def sh (M : ℤ) : Z:=(0,0,M)
/-- `2 cos(k z)`, `k = 2π M/L`, in plane waves: it connects `a` with `a ± sh M`. -/
def Vc (B : Finset Z) (M : ℤ) : Matrix B B ℂ:=of fun a b=>if (b : Z) = a+sh M ∨ (a : Z) = b+sh M then 1 else 0
/-- Kinetic energy `p²/2` plus `ε · 2 cos(k z)`. -/
def Hc (B : Finset Z) (L : ℝ) (M : ℤ) (ε : ℝ) : Matrix B B ℂ:=diagonal (fun a : B=>(en (pt L a) : ℂ))+(ε : ℂ) • Vc B M
/-- Number of plane waves with `|p| < 1` (`k_F = 1`), for one spin. -/
def Nc (B : Finset Z) (L : ℝ) : ℕ:=(Finset.univ.filter fun a : B=>nsq (pt L a)<1).card
/-- Exchange energy per volume of the determinant with density matrix `γ` for each of two spins:
`-(1/L³) ∫∫ |ρ(r,r')|² W(r-r')`, `ρ(r,r') = L⁻³ ∑ γ a b exp(i a·r - i b·r')`, `W` with Fourier
coefficients `4π/(q²+m²)`. -/
def Ex (B : Finset Z) (L m : ℝ) (γ : Matrix B B ℂ) : ℝ:=-(1/L^3)^2*(∑ a : B,∑ b : B,∑ c : B,∑ d : B,if (a : Z) - c = b - d then (v m (pt L a - pt L c) : ℂ)*(γ a b*conj (γ c d)) else 0).re
/-- Coefficient of `exp(-i k z)` in the density (two spins). -/
def rho (B : Finset Z) (L : ℝ) (M : ℤ) (γ : Matrix B B ℂ) : ℂ:=2/(L : ℂ)^3*∑ a : B,∑ b : B,if (b : Z) = a+sh M then γ a b else 0
/-- The basis contains the Fermi sphere and its translates by `± k`. -/
def Big (B : Finset Z) (L : ℝ) (M : ℤ) : Prop:=∀ a : Z,nsq (pt L a)<1 → a ∈ B ∧ a+sh M ∈ B ∧ a - sh M ∈ B
section
variable {B : Finset Z} {L m : ℝ} {M : ℤ}
def oz (L : ℝ) (a : Z) : ℝ:=n (pt L a)
def ez (L : ℝ) (a : Z) : ℝ:=en (pt L a)
def fz (L : ℝ) (M : ℤ) (a : Z) : ℝ:=oz L a - oz L (a+sh M)
def dz (L : ℝ) (M : ℤ) (a : Z) : ℝ:=ez L a - ez L (a+sh M)
def ph (L : ℝ) (M : ℤ) (a : Z) : ℝ:=fz L M a/dz L M a
lemma pt_up (a : Z) : up (2*π*M/L) (pt L a) = pt L (a+sh M):=by
 unfold up pt sh; ext <;> simp; ring
lemma pt_sub (a b : Z) : pt L a - pt L b = pt L (a - b):=by
 unfold pt; ext <;> simp <;> ring
lemma ph_mem (hB : Big B L M) {a : Z} (h : ph L M a ≠ 0) : a ∈ B ∧ a+sh M ∈ B:=by
 by_cases x : nsq (pt L a)<1
 · exact ⟨(hB a x).1,(hB a x).2.1⟩
 by_cases y : nsq (pt L (a+sh M))<1
 · have:=(hB _ y); rw [add_sub_cancel_right] at this; exact ⟨this.2.2,this.1⟩
 · exact absurd (by simp [ph,fz,oz,n,x,y]) h
lemma sh_ne (M0 : 0<M) (a : Z) : a ≠ a+sh M:=by
 intro h
 have:=congrArg (fun z : Z=>z.2.2) h
 simp [sh] at this; omega
lemma sh_ne2 (M0 : 0<M) {a b : Z} (h : b = a+sh M) : a ≠ b+sh M:=by
 intro h'
 rw [h] at h'
 have:=congrArg (fun z : Z=>z.2.2) h'
 simp [sh] at this; omega
abbrev Sc (B : Finset Z) (L : ℝ) (a : B) : Prop:=nsq (pt L a)<1
lemma oc_oz (a : B) : oc (Sc B L) a = oz L a:=rfl
local notation "𝔤" => g1 (fun a : B => ez L a) (Vc B M) (Sc B L)
lemma g1_val (M0 : 0<M) (a b : B) : 𝔤 a b = (if (b : Z) = a+sh M then (ph L M a : ℂ) else 0)+if (a : Z) = b+sh M then (ph L M b : ℂ) else 0:=by
 unfold g1 Vc
 rw [oc_oz,oc_oz,of_apply]
 show _*((((oz L a - oz L b)/(ez L a - ez L b) : ℝ)) : ℂ) = _
 by_cases h : (b : Z) = a+sh M
 · have h':=sh_ne2 M0 h
   rw [ite_eq_left (Or.inl h),ite_eq_left h,ite_eq_right h',h]
   unfold ph fz dz; simp
 · by_cases h' : (a : Z) = b+sh M
   · rw [ite_eq_left (Or.inr h'),ite_eq_right h,ite_eq_left h',h',one_mul,zero_add]
     unfold ph fz dz
     rw [←neg_div_neg_eq,neg_sub,neg_sub]
   · rw [ite_eq_right (by tauto),ite_eq_right h,ite_eq_right h']; simp
lemma link (hB : Big B L M) (F : Z → Z → ℂ) : ∑ a : B,∑ b : B,(if (b : Z) = a+sh M then (ph L M a : ℂ) else 0)*F a b = ∑ x ∈ B,(ph L M x : ℂ)*F x (x+sh M):=by
 rw [←sum_coe_sort B]
 refine sum_congr rfl fun a _=>?_
 by_cases z : ph L M a = 0
 · simp [z]
 · have m:=(ph_mem hB z).2
   rw [sum_eq_single (⟨a+sh M,m⟩ : B) (fun b _ hb=>by
    rw [ite_eq_right (fun h=>hb (Subtype.ext h)),zero_mul]) (fun h=>absurd (mem_univ _) h)]
   simp
lemma pair (M0 : 0<M) (hB : Big B L M) (F : Z → Z → ℂ) : ∑ a : B,∑ b : B,𝔤 a b*F a b = ∑ x ∈ B,(ph L M x : ℂ)*(F x (x+sh M)+F (x+sh M) x):=by
 simp_rw [g1_val M0,add_mul,mul_add,sum_add_distrib]
 congr 1
 · exact link hB F
 · rw [sum_comm]; exact link hB fun a b=>F b a
lemma shift (hB : Big B L M) (u : Z → ℝ) : ∑ y ∈ B,u (y - sh M)*oz L y = ∑ y ∈ B,u y*oz L (y+sh M):=by
 refine sum_bij_ne_zero (fun y _ _=>y - sh M) ?_ ?_ ?_ ?_
 · intro y _ h
   have : nsq (pt L y)<1:=by
    by_contra x; exact h (by simp [oz,n,x])
   exact (hB y this).2.2
 · intro a _ _ b _ _ h; exact sub_left_injective h
 · intro y _ h
   have : nsq (pt L (y+sh M))<1:=by
    by_contra x; exact h (by simp [oz,n,x])
   exact ⟨y+sh M,(hB _ this).1,by rwa [add_sub_cancel_right],add_sub_cancel_right _ _⟩
 · intro y _ _; rw [sub_add_cancel]
def vz (L m : ℝ) (a : Z) : ℝ:=v m (pt L a)
lemma vz_neg (a : Z) : vz L m (-a) = vz L m a:=by
 unfold vz v nsq pt; simp
end
end R12.E12C.Box
#print axioms R12.E12C.Box.Q_lim
#print axioms R12.E12C.Box.ground_exists