import LongTable.P_mybq7wrn_eqzbm1
/-!
Exchange gradient, Z17D file 2 of 4 (supporting). A pair interaction with `|u q| ≤ C/(1 + |q|²/2)` is bounded by the
kinetic energy plus the norm (`sq_W`); cutting to finite sets of plane waves (`cut_lim`). For `u ≥ 0` and even, its
expectation in a determinant is the direct plus the exchange energy (`core`, by the argument of myblexrx-fxi0w5).
Headlines and reader's form: file 4.
-/
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
section
open Finset Real Filter Topology
open scoped ComplexConjugate
namespace R17.Z17D.Form
open R14.E14A.Reader
open R13.E13B.Lat (wt w_sum ez_nn)
open R13.E13B.Orb (hw hw_nn)
variable {N : ℕ} {L : ℝ}

/-! ### The pair interaction -/
/-- Pair interaction with Fourier coefficients `u`. -/
def Wu (L : ℝ) (u : Z → ℝ) (Ψ : Cf N → ℂ) (x : Cf N) : ℂ:=
 1/(L : ℂ)^3*∑ i,∑ j ∈ univ.filter (i < ·),∑' q,(u q : ℂ)*Ψ (move x i j q)
/-- Its form. -/
def Wf (L : ℝ) (u : Z → ℝ) (Ψ Φ : Cf N → ℂ) : ℂ:=1/(L : ℂ)^3*∑ i,∑ j ∈ univ.filter (i < ·),
 G (fun p : Cf N × Z=>(u p.2 : ℂ)) Prod.fst (fun p=>move p.1 i j p.2) Ψ Φ
/-- The sum of the squares of `1/(1 + |q|²/2)`. -/
def S0 (L : ℝ) : ℝ:=∑' q,hw (wt L) q
lemma S0_nn : 0≤S0 L:=tsum_nonneg fun _=>hw_nn _

lemma schur (L0 : 0 < L) {u : Z → ℝ} {C : ℝ} (C0 : 0≤C) (hu : ∀ q,|u q| ≤ C*(1/wt L q)) (e : Z ≃ Z) :
  Summable (fun q=>|u q| * (1/wt L (e q))) ∧ ∑' q,|u q| * (1/wt L (e q))≤C*S0 L:=by
 have w:=w_sum L0
 have w' : Summable fun q=>hw (wt L) (e q):=e.summable_iff.2 w
 have t:=((w.add w').div_const 2).mul_left C
 have le : ∀ q,|u q| * (1/wt L (e q))≤C*((hw (wt L) q+hw (wt L) (e q))/2):=fun q=>by
  have a:=one_div_pos.2 (wt_pos (L:=L) q)
  have b:=one_div_pos.2 (wt_pos (L:=L) (e q))
  refine (mul_le_mul_of_nonneg_right (hu q) b.le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C0
  have e1 : ∀ a,hw (wt L) a = (1/wt L a)^2:=fun a=>by unfold hw; rw [div_pow,one_pow]
  rw [e1,e1]
  nlinarith [sq_nonneg (1/wt L q - 1/wt L (e q))]
 have s:=Summable.of_nonneg_of_le (fun q=>mul_nonneg (abs_nonneg _) (one_div_pos.2 (wt_pos _)).le) le t
 refine ⟨s,(s.tsum_le_tsum le t).trans_eq ?_⟩
 rw [tsum_mul_left,tsum_div_const,w.tsum_add w',show ∑' q,hw (wt L) (e q) = ∑' q,hw (wt L) q from e.tsum_eq _]
 unfold S0; ring

lemma prod_bd {X : Type*} {f : X → ℝ} {k : X → Z → ℝ} {K : ℝ} (f0 : ∀ x,0≤f x) (k0 : ∀ x q,0≤k x q) (hf : Summable f)
  (hk : ∀ x,Summable (k x)) (hK : ∀ x,∑' q,k x q≤K) :
  Summable (fun p : X × Z=>f p.1*k p.1 p.2) ∧ ∑' p : X × Z,f p.1*k p.1 p.2≤K*∑' x,f x:=by
 have s1 : Summable fun x=>∑' q,f x*k x q:=Summable.of_nonneg_of_le
  (fun x=>tsum_nonneg fun q=>mul_nonneg (f0 x) (k0 x q)) (fun x=>by
   rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hK x) (f0 x)) (hf.mul_right K)
 have s : Summable fun p : X × Z=>f p.1*k p.1 p.2:=
  (summable_prod_of_nonneg fun p=>mul_nonneg (f0 _) (k0 _ _)).2 ⟨fun x=>(hk x).mul_left (f x),s1⟩
 refine ⟨s,?_⟩
 rw [s.tsum_prod,mul_comm,← tsum_mul_right]
 exact s1.tsum_le_tsum (fun x=>(tsum_mul_left (f:=k x)).trans_le (mul_le_mul_of_nonneg_left (hK x) (f0 x))) (hf.mul_right K)

/-- Momentum transfer as a permutation of configurations and transfers. -/
def mv (i j : El N) : Cf N × Z ≃ Cf N × Z:=⟨fun p=>(move p.1 i j p.2,p.2),fun p=>(move p.1 i j (-p.2),p.2),fun p=>by
  refine Prod.ext (funext fun k=>?_) rfl
  unfold move
  by_cases h : k = i
  ·simp [h]
  ·by_cases h' : k = j
   ·subst h'; simp [h]
   ·simp [h,h'],fun p=>by
  refine Prod.ext (funext fun k=>?_) rfl
  unfold move
  by_cases h : k = i
  ·simp [h]
  ·by_cases h' : k = j
   ·subst h'; simp [h]
   ·simp [h,h']⟩
lemma comb {Pt : Type*} {C A B η : ℝ} {F T1 T2 : Pt → ℝ} (η0 : 0 < η) (F0 : ∀ p,0≤F p) (s1 : Summable T1)
  (b1 : ∑' p,T1 p≤C*A) (s2 : Summable T2) (b2 : ∑' p,T2 p≤C*B)
  (le : ∀ p,F p≤1/2*(η*T1 p+T2 p/η)) : Summable F ∧ ∑' p,F p≤C/2*(η*A+B/η):=by
 have t:=((s1.mul_left η).add (s2.div_const η)).mul_left (1/2)
 have s:=Summable.of_nonneg_of_le F0 le t
 refine ⟨s,(s.tsum_le_tsum le t).trans ?_⟩
 rw [tsum_mul_left,(s1.mul_left η).tsum_add (s2.div_const η),tsum_mul_left,tsum_div_const]
 have q1:=mul_le_mul_of_nonneg_left b1 η0.le
 have q2:=div_le_div_of_nonneg_right b2 η0.le
 calc _≤1/2*(η*(C*A)+C*B/η):=mul_le_mul_of_nonneg_left (add_le_add q1 q2) (by norm_num)
  _ = _:=by ring

/-- The weight of a configuration and a transfer. -/
def Tw (L : ℝ) (u : Z → ℝ) (e : Z → Z ≃ Z) (i : El N) (Ψ : Cf N → ℂ) (p : Cf N × Z) : ℝ:=
 om L p.1*‖Ψ p.1‖^2*(|u p.2| * (1/wt L (e (p.1 i).1 p.2)))
lemma Tw_sum (L0 : 0 < L) {u : Z → ℝ} {C : ℝ} (C0 : 0≤C) (hu : ∀ q,|u q| ≤ C*(1/wt L q)) (e : Z → Z ≃ Z) (i : El N)
  {Ψ : Cf N → ℂ} (h : Fk L Ψ) : Summable (Tw L u e i Ψ) ∧ ∑' p,Tw L u e i Ψ p≤C*S0 L*nk L Ψ:=
 prod_bd (X:=Cf N) (f:=fun x=>om L x*‖Ψ x‖^2) (k:=fun x q=>|u q| * (1/wt L (e (x i).1 q)))
  (K:=C*S0 L) (t_nn Ψ) (fun _ _=>mul_nonneg (abs_nonneg _) (one_div_pos.2 (wt_pos _)).le) h
  (fun x=>(schur L0 C0 hu (e (x i).1)).1) fun x=>(schur L0 C0 hu (e (x i).1)).2
lemma num {U F G a b oa ob η : ℝ} (U0 : 0≤U) (a0 : 0 < a) (b0 : 0 < b) (ha : a≤oa) (hb : b≤ob) (η0 : 0 < η) :
  U*(F*G)≤1/2*(η*(oa*F^2*(U*(1/b)))+ob*G^2*(U*(1/a))/η):=by
 have k:=amgm (η:=η*(a/b)) (by positivity) F G
 have k1 : η*(a/b)*F^2≤η*(oa*F^2*(1/b)):=by
  have:=mul_le_mul_of_nonneg_right ha (show 0≤η*F^2*(1/b) by positivity)
  calc _ = a*(η*F^2*(1/b)):=by ring
   _≤_:=this
   _ = _:=by ring
 have k2 : G^2/(η*(a/b))≤ob*G^2*(1/a)/η:=by
  have:=mul_le_mul_of_nonneg_right hb (show 0≤G^2*(1/a)/η by positivity)
  calc _ = b*(G^2*(1/a)/η):=by field_simp
   _≤_:=this
   _ = _:=by ring
 calc _≤U*(1/2*(η*(oa*F^2*(1/b))+ob*G^2*(1/a)/η)):=
    mul_le_mul_of_nonneg_left (by linarith) U0
  _ = _:=by ring
lemma pw {u : Z → ℝ} (i j : El N) (Ψ Φ : Cf N → ℂ) {η : ℝ} (η0 : 0 < η) (p : Cf N × Z) :
  ‖(u p.2 : ℂ)‖*(‖Ψ p.1‖*‖Φ (move p.1 i j p.2)‖) ≤
   1/2*(η*Tw L u Equiv.subLeft i Ψ p+Tw L u Equiv.addLeft i Φ (mv i j p)/η):=by
 obtain ⟨x,q⟩:=p
 have yi : (move x i j q i).1+q = (x i).1:=by unfold move; rw [ite_eq_left rfl]; exact sub_add_cancel _ _
 have yi' : (move x i j q i).1 = (x i).1 - q:=by rw [← yi]; exact (add_sub_cancel_right _ _).symm
 have b1:=om_wt (L:=L) (move x i j q) i
 rw [yi'] at b1
 have:=num (F:=‖Ψ x‖) (G:=‖Φ (move x i j q)‖) (abs_nonneg (u q)) (wt_pos (L:=L) (x i).1)
  (wt_pos (L:=L) ((x i).1 - q)) (om_wt x i) b1 η0
 rw [Complex.norm_real,norm_eq_abs]
 have e : Tw L u Equiv.addLeft i Φ (mv i j (x,q)) = om L (move x i j q)*‖Φ (move x i j q)‖^2*(|u q| * (1/wt L (x i).1)):=by
  rw [← yi]; rfl
 rw [e]; exact this

lemma bd_pair (L0 : 0 < L) {u : Z → ℝ} {C : ℝ} (C0 : 0≤C) (hu : ∀ q,|u q| ≤ C*(1/wt L q)) (i j : El N) :
  Bd L (C*S0 L) (fun p : Cf N × Z=>(u p.2 : ℂ)) Prod.fst fun p=>move p.1 i j p.2:=by
 intro Ψ Φ h1 h2 η η0
 obtain ⟨s1,b1⟩:=Tw_sum L0 C0 hu Equiv.subLeft i h1
 obtain ⟨s2,b2⟩:=Tw_sum L0 C0 hu Equiv.addLeft i h2
 exact comb η0 (T2:=fun p=>Tw L u Equiv.addLeft i Φ (mv i j p)) (fun p=>mul_nonneg (norm_nonneg _)
  (mul_nonneg (norm_nonneg _) (norm_nonneg _))) s1 b1 ((mv i j).summable_iff.2 s2)
  (((mv i j).tsum_eq (Tw L u Equiv.addLeft i Φ)).trans_le b2) (pw i j Ψ Φ η0)

/-- **The pair interaction is bounded by the kinetic energy.** -/
theorem sq_W (L0 : 0 < L) {u : Z → ℝ} {C : ℝ} (C0 : 0≤C) (hu : ∀ q,|u q| ≤ C*(1/wt L q)) :
  ∃ K,Sq L K (Wf (N:=N) L u):=
 ⟨_,(Sq.sum univ fun i _=>Sq.sum (univ.filter (i < ·)) fun j _=>
  Bd.toSq (mul_nonneg C0 S0_nn) (bd_pair L0 C0 hu i j)).smul _⟩

lemma W_form (L0 : 0 < L) {u : Z → ℝ} {C : ℝ} (C0 : 0≤C) (hu : ∀ q,|u q| ≤ C*(1/wt L q)) {Ψ : Cf N → ℂ}
  (h : Fk L Ψ) : HasSum (fun x=>conj (Ψ x)*Wu L u Ψ x) (Wf L u Ψ Ψ):=by
 have a:=(hasSum_sum fun i (_ : i ∈ (univ : Finset (El N)))=>hasSum_sum fun j (_ : j ∈ univ.filter (i < ·))=>
  ((bd_pair L0 C0 hu i j).sm h h).hasSum.prod_fiberwise fun x=>
   (((bd_pair L0 C0 hu i j).sm h h).prod_factor x).hasSum).mul_left (1/(L:ℂ)^3)
 refine a.congr_fun fun x=>?_
 unfold Wu
 rw [mul_left_comm,mul_sum]
 congr 1
 refine sum_congr rfl fun i _=>?_
 rw [mul_sum]
 refine sum_congr rfl fun j _=>?_
 rw [← tsum_mul_left]
 exact tsum_congr fun q=>by dsimp only; ring

/-! ### Cutting to a finite set of plane waves -/
open Classical in
/-- `Ψ` cut to the plane waves in `B`. -/
def cut (B : Finset Z) (Ψ : Cf N → ℂ) (x : Cf N) : ℂ:=if ∀ e,(x e).1 ∈ B then Ψ x else 0
lemma cut_supp (B : Finset Z) (Ψ : Cf N → ℂ) : R15.X15C.Free.Supp B (cut B Ψ):=fun x ⟨e,he⟩=>by
 unfold cut; exact ite_eq_right fun h=>he (h e)
lemma cut_anti (B : Finset Z) {Ψ : Cf N → ℂ} (h : R15.X15C.Fock.Anti Ψ) : R15.X15C.Fock.Anti (cut B Ψ):=fun σ x=>by
 unfold cut
 have : (∀ e,(x (σ e)).1 ∈ B) ↔ ∀ e,(x e).1 ∈ B:=⟨fun h e=>by simpa using h (σ⁻¹ e),fun h e=>h _⟩
 simp only [this]
 split_ifs
 ·exact h σ x
 ·simp
lemma cut_fk (B : Finset Z) {Ψ : Cf N → ℂ} (h : Fk L Ψ) : Fk L (cut B Ψ):=
 Summable.of_nonneg_of_le (t_nn _) (fun x=>by
  unfold cut; split_ifs
  ·exact le_rfl
  ·rw [norm_zero]; simpa using t_nn Ψ x) h
/-- What is cut away tends to zero. -/
lemma cut_lim {Ψ : Cf N → ℂ} (h : Fk L Ψ) :
  Tendsto (fun B=>nk L fun x=>cut B Ψ x+-1*Ψ x) atTop (𝓝 0):=by
 have t : Tendsto (fun B : Finset Z=>Fintype.piFinset fun _ : El N=>B ×ˢ (univ : Finset (Fin 2))) atTop atTop:=
  tendsto_atTop_finset_of_monotone (fun B C hBC=>Fintype.piFinset_subset _ _ fun _=>
   product_subset_product_left hBC) fun x=>⟨univ.image fun e=>(x e).1,Fintype.mem_piFinset.2 fun e=>
    mem_product.2 ⟨mem_image_of_mem (fun e=>(x e).1) (mem_univ e),mem_univ _⟩⟩
 have a:=(h.hasSum.comp t).const_sub (nk L Ψ)
 rw [show ∑' x,om L x*‖Ψ x‖^2 = nk L Ψ from rfl,sub_self] at a
 refine a.congr fun B=>?_
 have b : HasSum (fun x=>if x ∈ Fintype.piFinset fun _ : El N=>B ×ˢ (univ : Finset (Fin 2)) then om L x*‖Ψ x‖^2 else 0)
   (∑ x ∈ Fintype.piFinset fun _ : El N=>B ×ˢ (univ : Finset (Fin 2)),om L x*‖Ψ x‖^2):=by
  rw [← sum_congr rfl fun x hx=>(ite_eq_left hx : (if x ∈ _ then om L x*‖Ψ x‖^2 else (0:ℝ)) = _)]
  exact hasSum_sum_of_ne_finset_zero fun x hx=>ite_eq_right hx
 refine ((h.hasSum.sub b).congr_fun fun x=>?_).tsum_eq.symm
 have m : (x ∈ Fintype.piFinset fun _ : El N=>B ×ˢ (univ : Finset (Fin 2))) ↔ ∀ e,(x e).1 ∈ B:=by
  simp [Fintype.mem_piFinset]
 by_cases q : ∀ e,(x e).1 ∈ B
 ·have c : cut B Ψ x = Ψ x:=ite_eq_left q
  rw [ite_eq_left (m.2 q)]; simp only [c]; simp
 ·have c : cut B Ψ x = 0:=ite_eq_right q
  rw [ite_eq_right fun h=>q (m.1 h)]; simp only [c]; simp

end R17.Z17D.Form
end
section
open Filter Topology Real
open scoped ComplexConjugate
namespace R17.Z17D.Pair
open R14.E14A.Waves (El S Z P nsq pt so Psi move dm Orbitals A R D Q sh so_one sh_one so_on R_sh ov_sh sum_el psi_eq psi_move cc A_neg A_sum A_le R_sum R_le pairs move_neg D_eq prod_sum vR vA)
open R14.E14A.Slater
open R13.E13B.Lat (wt)
variable {L : ℝ} {N : ℕ} {φ : Fin N → Z → ℂ} {u : Z → ℝ}
/-- Pair interaction with Fourier coefficients `u`. -/
def Wu (L : ℝ) (u : Z → ℝ) (Ψ : (El N → S) → ℂ) (x : El N → S) : ℂ:=
 1/(L : ℂ)^3*∑ i,∑ j ∈ Finset.univ.filter (i < ·),∑' q,(u q : ℂ)*Ψ (move x i j q)
/-- The interactions admitted. -/
structure Ok (L : ℝ) (u : Z → ℝ) : Prop where
 nn : ∀ q,0≤u q
 ev : ∀ q,u (-q) = u q
 bd : ∃ C ≥ 0,∀ q,|u q| ≤ C*(1/wt L q)
lemma Ok.v1 (U : Ok L u) : ∃ C ≥ 0,∀ q,u q≤C*R14.E14A.Waves.v 1 (pt L q):=by
 obtain ⟨C,C0,h⟩:=U.bd
 refine ⟨C,C0,fun q=>(le_abs_self _).trans ((h q).trans (mul_le_mul_of_nonneg_left ?_ C0))⟩
 have n : 0≤nsq (pt L q):=by unfold nsq; positivity
 have e : wt L q = 1+nsq (pt L q)/2:=rfl
 have e2 : R14.E14A.Waves.v 1 (pt L q) = 4*π/(nsq (pt L q)+1^2):=rfl
 rw [e,e2,div_le_div_iff₀ (by positivity) (by positivity)]
 nlinarith [pi_gt_three,mul_nonneg n (sub_nonneg.2 pi_gt_three.le)]
lemma vRu (h : Orbitals L φ) (U : Ok L u) (L0 : 0 < L) (i j : Fin N) : Summable fun q=>u q*R φ q i j:=by
 obtain ⟨C,-,k⟩:=U.v1
 have r : ∀ q,0≤R φ q i j:=fun q=>tsum_nonneg fun _=>by positivity
 exact Summable.of_nonneg_of_le (fun q=>mul_nonneg (U.nn q) (r q)) (fun q=>
  (mul_le_mul_of_nonneg_right (k q) (r q)).trans_eq (mul_assoc _ _ _)) ((vR (φ:=φ) h L0 one_pos i j).mul_left C)
lemma vAu (h : Orbitals L φ) (U : Ok L u) (L0 : 0 < L) (i j : Fin N) : Summable fun q=>u q*‖A φ q i j‖^2:=by
 obtain ⟨C,-,k⟩:=U.v1
 exact Summable.of_nonneg_of_le (fun q=>mul_nonneg (U.nn q) (sq_nonneg _)) (fun q=>
  (mul_le_mul_of_nonneg_right (k q) (sq_nonneg _)).trans_eq (mul_assoc _ _ _)) ((vA (φ:=φ) h L0 one_pos i j).mul_left C)

/-! ### Interchange of the sums -/
/-- A term of the expectation: configuration `x`, momentum transfer `q`, electrons `i` and `j`. -/
def F (u : Z → ℝ) (φ : Fin N → Z → ℂ) (i j : El N) (p : Z × (El N → S)) : ℂ:=
 (u p.1 : ℂ)*(conj (Psi φ p.2)*Psi φ (move p.2 i j p.1))

lemma F_sum (h : Orbitals L φ) (U : Ok L u) (L0 : 0 < L) {i j : El N} (ij : i ≠ j) : Summable (F u φ i j):=by
 set c:=1/√((N*2).factorial : ℝ) with hc
 have b:=fun q=>amp_bound (ψ:=so φ) (χ:=act2 (so φ) (sh φ (-q)) (sh φ q) i j) (so_one h) (fun e o=>by
  unfold act2; split_ifs
  exacts [sh_one h _ o,sh_one h _ o,so_one h o]) j
 have e : ∀ q x,‖F u φ i j (q,x)‖ = u q*(c*c) *
   ‖conj (amp (fun _=>so φ) x)*amp (act2 (so φ) (sh φ (-q)) (sh φ q) i j) x‖:=fun q x=>by
  unfold F
  rw [psi_eq,psi_move x ij,← hc]
  have c0 : 0≤c:=by positivity
  simp only [norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg c0,Real.norm_of_nonneg (U.nn q)]
  ring
 refine Summable.of_norm ((summable_prod_of_nonneg fun p=>norm_nonneg _).2 ⟨fun q=>?_,?_⟩)
 ·simp_rw [e]; exact (b q).1.mul_left _
 ·simp_rw [e,tsum_mul_left]
  have s : Summable fun q=>∑ o : El N,∑ o' : El N,u q *
    R φ q (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o').1:=
   summable_sum fun o _=>summable_sum fun o' _=>vRu h U L0 _ _
  refine Summable.of_nonneg_of_le (fun q=>mul_nonneg (mul_nonneg (U.nn q) (mul_self_nonneg c))
   (tsum_nonneg fun _=>norm_nonneg _)) (fun q=>?_)
   (s.mul_left (c*c*(Fintype.card (Equiv.Perm (El N)) : ℝ)^2))
  have r : ∑ o,∑ o',∑' y,‖so φ o y‖*‖act2 (so φ) (sh φ (-q)) (sh φ q) i j j o' y‖ ≤
    ∑ o : El N,∑ o' : El N,R φ q (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o').1:=
   Finset.sum_le_sum fun o _=>Finset.sum_le_sum fun o' _=>by
    unfold act2; rw [ite_eq_right ij.symm,ite_eq_left rfl]; exact R_sh h q o o'
  have k : 0≤u q*(c*c):=mul_nonneg (U.nn q) (mul_self_nonneg c)
  refine (mul_le_mul_of_nonneg_left ((b q).2.trans (mul_le_mul_of_nonneg_left r (sq_nonneg _))) k).trans (le_of_eq ?_)
  simp_rw [← Finset.mul_sum]; ring

/-- Each momentum transfer, by the two-body rule. -/
lemma fiber (h : Orbitals L φ) (q : Z) : HasSum (fun x : El N → S=>∑ i,∑ j ∈ Finset.univ.erase i,F u φ i j (q,x))
  ((u q : ℂ)*Q φ q):=by
 set c : ℂ:=((1/√((N*2).factorial : ℝ) : ℝ) : ℂ) with hc
 have t:=(two_body (ψ:=so φ) (α:=sh φ (-q)) (β:=sh φ q) (fun o=>(so_one h o).summable) (so_on h)
  (fun o=>(sh_one h _ o).summable) (fun o=>(sh_one h _ o).summable)).mul_left ((u q : ℂ)*(c*c))
 convert t using 1
 ·funext x
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j hj=>?_
  unfold F
  dsimp only
  rw [psi_eq,psi_move x (Finset.ne_of_mem_erase hj).symm,← hc,map_mul,hc,Complex.conj_ofReal]; ring
 ·have d : ∀ q,∑ o : El N,ov (so φ o) (sh φ q o) = 2*D φ q:=fun q=>by
   simp_rw [ov_sh h,ite_eq_left]
   rw [sum_el fun o=>A φ q o.1 o.1,D,Finset.mul_sum]
   exact Finset.sum_congr rfl fun i _=>(two_mul _).symm
  have dn : D φ (-q) = conj (D φ q):=by
   unfold D; rw [map_sum]; exact Finset.sum_congr rfl fun i _=>A_neg q i i
  have x : ∑ o : El N,∑ o' : El N,ov (so φ o) (sh φ (-q) o')*ov (so φ o') (sh φ q o) =
    ((2*∑ i,∑ j,‖A φ q i j‖^2 : ℝ) : ℂ):=by
   have y : ∀ o o' : El N,ov (so φ o) (sh φ (-q) o')*ov (so φ o') (sh φ q o) =
     (fun a b : Fin N × Fin 2=>if a.2 = b.2 then ((‖A φ q b.1 a.1‖^2 : ℝ) : ℂ) else 0)
      (finProdFinEquiv.symm o) (finProdFinEquiv.symm o'):=fun o o'=>by
    rw [ov_sh h,ov_sh h]
    dsimp only
    by_cases e : (finProdFinEquiv.symm o).2 = (finProdFinEquiv.symm o').2
    ·rw [ite_eq_left e,ite_eq_left e.symm,ite_eq_left e,A_neg,Complex.conj_mul']; push_cast; rfl
    ·rw [ite_eq_right e,zero_mul,ite_eq_right e]
   simp_rw [y]
   rw [sum_el fun a=>∑ o' : El N,if a.2 = (finProdFinEquiv.symm o').2 then
    ((‖A φ q (finProdFinEquiv.symm o').1 a.1‖^2 : ℝ) : ℂ) else 0]
   have z : ∀ (i : Fin N) (s : Fin 2),∑ o' : El N,(if s = (finProdFinEquiv.symm o').2 then
     ((‖A φ q (finProdFinEquiv.symm o').1 i‖^2 : ℝ) : ℂ) else 0) = ∑ j,((‖A φ q j i‖^2 : ℝ) : ℂ):=fun i s=>by
    rw [sum_el fun b=>if s = b.2 then ((‖A φ q b.1 i‖^2 : ℝ) : ℂ) else 0]
    refine Finset.sum_congr rfl fun j _=>?_
    fin_cases s <;> simp
   simp_rw [z]
   rw [Finset.sum_congr rfl fun i _=>(two_mul (∑ j,((‖A φ q j i‖^2 : ℝ) : ℂ))).symm,← Finset.mul_sum,
    Finset.sum_comm]
   push_cast; rfl
  rw [d,d,x,dn]
  have n : conj (D φ q)*D φ q = ((‖D φ q‖^2 : ℝ) : ℂ):=by rw [Complex.conj_mul']; push_cast; rfl
  have k:=cc (N:=N)
  rw [← hc] at k
  have r : ((Q φ q : ℝ) : ℂ) = 4*(conj (D φ q)*D φ q) - ((2*∑ i,∑ j,‖A φ q i j‖^2 : ℝ) : ℂ):=by
   rw [n]; unfold Q; push_cast; ring
  rw [r]
  calc _ = (u q : ℂ)*(c*c*((Fintype.card (El N)).factorial : ℂ)) *
     (4*(conj (D φ q)*D φ q) - ((2*∑ i,∑ j,‖A φ q i j‖^2 : ℝ) : ℂ)):=by rw [k,mul_one]
   _ = _:=by ring

/-- The expectation as a sum over momentum transfers. -/
lemma mean_eq (h : Orbitals L φ) (U : Ok L u) (L0 : 0 < L) :
  Summable (fun q=>u q*Q φ q) ∧
  HasSum (fun x=>conj (Psi φ x)*Wu L u (Psi φ) x)
   (((1/L^3*(1/2*∑' q,u q*Q φ q) : ℝ)) : ℂ):=by
 have s : Summable fun p : Z × (El N → S)=>∑ i,∑ j ∈ Finset.univ.erase i,F u φ i j p:=
  summable_sum fun i _=>summable_sum fun j hj=>F_sum h U L0 (Finset.ne_of_mem_erase hj).symm
 have a:=s.hasSum.prod_fiberwise fun q=>fiber (u:=u) h q
 have a' : Summable fun q=>u q*Q φ q:=by
  have:=(Complex.hasSum_re a).summable
  refine this.congr fun q=>?_
  rw [← Complex.ofReal_mul,Complex.ofReal_re]
 have t : ∑' p : Z × (El N → S),∑ i,∑ j ∈ Finset.univ.erase i,F u φ i j p =
   ((∑' q,u q*Q φ q : ℝ) : ℂ):=by
  rw [← a.tsum_eq,Complex.ofReal_tsum]; exact tsum_congr fun q=>by push_cast; rfl
 have b:=((Equiv.prodComm (El N → S) Z).hasSum_iff.2 s.hasSum).prod_fiberwise (g:=fun x=>
  ∑ i,∑ j ∈ Finset.univ.erase i,∑' q,F u φ i j (q,x)) fun x=>hasSum_sum fun i _=>hasSum_sum fun j hj=>
   ((F_sum h U L0 (Finset.ne_of_mem_erase hj).symm).prod_symm.prod_factor x).hasSum
 rw [t] at b
 refine ⟨a',?_⟩
 convert b.mul_left (1/(L : ℂ)^3*(1/2)) using 1
 ·funext x
  rw [pairs]
  ·unfold Wu F
   dsimp only
   simp_rw [Finset.mul_sum,← tsum_mul_left]
   refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>tsum_congr fun q=>?_
   ring
  ·intro i j ij
   rw [← (Equiv.neg Z).tsum_eq]
   refine tsum_congr fun q=>?_
   unfold F
   simp only [Equiv.neg_apply]
   rw [move_neg x ij,U.ev]
 ·push_cast; ring

/-! ### The exchange term -/
/-- A term of the exchange energy. -/
def Xt (u : Z → ℝ) (γ : Z → Z → ℂ) (p : Z × Z × Z) : ℂ:=
 (u (p.1 - p.2.2) : ℂ)*(γ p.1 p.2.1*conj (γ p.2.2 (p.2.1 - p.1+p.2.2)))
/-- Exchange and direct energy per volume. -/
def Exu (L : ℝ) (u : Z → ℝ) (γ : Z → Z → ℂ) : ℝ:=-(1/L^3)^2*(∑' p,Xt u γ p).re
def Diu (L : ℝ) (u : Z → ℝ) (γ : Z → Z → ℂ) : ℝ:=1/2*∑' q,u q*‖R14.E14A.Waves.dens L γ q‖^2
lemma ex_sum (h : Orbitals L φ) (U : Ok L u) (L0 : 0 < L) :
  HasSum (Xt u (dm φ)) ((∑' q,u q*∑ i,∑ j,‖A φ q i j‖^2 : ℝ) : ℂ):=by
 let e : Z × (Z × Z) ≃ Z × Z × Z:=⟨fun p=>(p.2.1+p.1,p.2.2,p.2.1),fun r=>(r.1 - r.2.2,r.2.2,r.2.1),
  fun p=>by simp,fun p=>by simp⟩
 let G : Fin N → Fin N → Z × (Z × Z) → ℂ:=fun i j p=>
  (u p.1 : ℂ)*((conj (φ j p.2.1)*φ i (p.2.1+p.1))*(conj (φ i p.2.2)*φ j (p.2.2+-p.1)))
 have ge : ∀ p,Xt u (dm φ) (e p) = ∑ i,∑ j,G i j p:=fun ⟨q,c,b⟩=>by
  simp only [Xt,e,Equiv.coe_fn_mk,G,dm]
  rw [add_sub_cancel_left,show b - (c+q)+c = b+-q by abel,map_sum,Finset.sum_mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [map_mul,Complex.conj_conj]; ring
 have ns : ∀ q i j,Summable fun a=>‖conj (φ i a)*φ j (a+q)‖:=fun q i j=>
  (R_sum h q i j).congr fun a=>by rw [norm_mul,RCLike.norm_conj]
 have ne : ∀ q i j,∑' a,‖conj (φ i a)*φ j (a+q)‖ = R φ q i j:=fun q i j=>
  tsum_congr fun a=>by rw [norm_mul,RCLike.norm_conj]
 have nm : ∀ i j q (p : Z × Z),‖G i j (q,p)‖ = u q *
   (‖conj (φ j p.1)*φ i (p.1+q)‖*‖conj (φ i p.2)*φ j (p.2+-q)‖):=fun i j q p=>by
  simp only [G]; rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (U.nn q)]
 have gs : ∀ i j,Summable (G i j):=fun i j=>by
  refine Summable.of_norm ((summable_prod_of_nonneg fun p=>norm_nonneg _).2 ⟨fun q=>?_,?_⟩)
  ·simp_rw [nm]
   exact ((ns q j i).mul_of_nonneg (ns (-q) i j) (fun _=>norm_nonneg _) fun _=>norm_nonneg _).mul_left _
  ·refine Summable.of_nonneg_of_le (fun q=>tsum_nonneg fun _=>norm_nonneg _) (fun q=>?_) (vRu h U L0 j i)
   simp_rw [nm]
   rw [tsum_mul_left]
   refine mul_le_mul_of_nonneg_left ?_ (U.nn q)
   have:=(ns q j i).tsum_mul_tsum (ns (-q) i j)
    ((ns q j i).mul_of_nonneg (ns (-q) i j) (fun _=>norm_nonneg _) fun _=>norm_nonneg _)
   rw [← this,ne,ne]
   exact mul_le_of_le_one_right (tsum_nonneg fun _=>by positivity) (R_le h _ _ _)
 have s : Summable fun p=>∑ i,∑ j,G i j p:=summable_sum fun i _=>summable_sum fun j _=>gs i j
 have f : HasSum (fun q=>((u q*∑ i,∑ j,‖A φ q i j‖^2 : ℝ) : ℂ)) (∑' p,∑ i,∑ j,G i j p):=by
  refine s.hasSum.prod_fiberwise fun q=>?_
  have o : ∀ i j,HasSum (fun p : Z × Z=>G i j (q,p)) ((u q : ℂ)*((‖A φ q j i‖^2 : ℝ) : ℂ)):=
   fun i j=>by
    have:=(prod_sum (f:=fun a=>conj (φ j a)*φ i (a+q)) (g:=fun a=>conj (φ i a)*φ j (a+-q))
     (ns q j i) (ns (-q) i j)).mul_left (u q : ℂ)
    have z : (∑' a,conj (φ j a)*φ i (a+q))*(∑' a,conj (φ i a)*φ j (a+-q)) =
      ((‖A φ q j i‖^2 : ℝ) : ℂ):=by
     change A φ q j i*A φ (-q) i j = _
     rw [A_neg,Complex.mul_conj']; push_cast; rfl
    rw [z] at this
    exact this
  have t:=hasSum_sum fun i (_ : i ∈ Finset.univ)=>hasSum_sum fun j (_ : j ∈ Finset.univ)=>o i j
  have z : ((u q*∑ i,∑ j,‖A φ q i j‖^2 : ℝ) : ℂ) =
    ∑ i,∑ j,(u q : ℂ)*((‖A φ q j i‖^2 : ℝ) : ℂ):=by
   simp_rw [← Finset.mul_sum]
   rw [Finset.sum_comm]; push_cast; rfl
  rw [z]; exact t
 have k : HasSum (fun p=>Xt u (dm φ) (e p)) (∑' p,∑ i,∑ j,G i j p):=by
  simp_rw [ge]; exact s.hasSum
 rw [Complex.ofReal_tsum,f.tsum_eq]
 exact e.hasSum_iff.1 k

/-- The core statement, with convergence of every sum in it. -/
theorem core (h : Orbitals L φ) (U : Ok L u) (L0 : 0 < L) :
  HasSum (fun x=>conj (Psi φ x)*Wu L u (Psi φ) x) ((L^3*(Diu L u (dm φ)+Exu L u (dm φ)) : ℝ) : ℂ) ∧
  Summable (Xt u (dm φ)) ∧ Summable fun q=>u q*‖R14.E14A.Waves.dens L (dm φ) q‖^2:=by
 obtain ⟨s,t⟩:=mean_eq h U L0
 have x:=ex_sum h U L0
 have sx : Summable fun q=>u q*∑ i,∑ j,‖A φ q i j‖^2:=by
  simp_rw [Finset.mul_sum]; exact summable_sum fun i _=>summable_sum fun j _=>vAu h U L0 i j
 have dd : ∀ q,u q*‖R14.E14A.Waves.dens L (dm φ) q‖^2 =
   1/L^6*(u q*Q φ q+2*(u q*∑ i,∑ j,‖A φ q i j‖^2)):=fun q=>by
  have : ‖(2:ℂ)/(L:ℂ)^3‖ = 2/L^3:=by
   rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg L0.le,Complex.norm_ofNat]
  unfold R14.E14A.Waves.dens Q
  rw [D_eq h,norm_mul,this]; field_simp; ring
 have sd:=(s.add (sx.mul_left 2)).mul_left (1/L^6)
 refine ⟨?_,x.summable,sd.congr fun q=>(dd q).symm⟩
 convert t using 2
 unfold Diu Exu
 rw [x.tsum_eq,Complex.ofReal_re,tsum_congr dd,tsum_mul_left,s.tsum_add (sx.mul_left 2),tsum_mul_left]
 field_simp; ring
end R17.Z17D.Pair
end
#print axioms R17.Z17D.Form.sq_W
#print axioms R17.Z17D.Form.cut_lim
#print axioms R17.Z17D.Pair.core