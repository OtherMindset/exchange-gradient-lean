import LongTable.P_mybocmp8_vh7j8x
/-!
Exchange gradient, Z17D file 1 of 4 (supporting). Sesquilinear forms on functions of finite kinetic energy over all plane
waves, bounded by the kinetic energy plus the norm (`Sq`): the norm, the energy without interaction (`sq_H`). In a finite
set `B` of plane waves an antisymmetric function splits into its part along the lowest determinant and a rest that lies
above by a gap independent of `B` (`splitB`). Headlines and reader's form: file 4.
-/
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
section
open Finset
open scoped ComplexConjugate
namespace R17.Z17D.Gap
open R15.X15C.Fock
section
variable {ι X J : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
variable {h : X → X → ℂ} {u : J → X → ℂ} {e : J → ℝ} {Ψ : (ι → X) → ℂ}

/-- The determinant of the orbitals `j0`. -/
def Det (u : J → X → ℂ) (j0 : ι → J) (x : ι → X) : ℂ:=Matrix.det (Matrix.of fun o i=>u (j0 o) (x i))

lemma co_det (H : Eig h u e) (j0 j : ι → J) :
  co u (Det u j0) j = ∑ σ : Equiv.Perm ι,((σ.sign : ℤ) : ℂ)*if j = (fun i=>j0 (σ i)) then 1 else 0:=by
 have d : ∀ y : ι → X,Det u j0 y = ∑ σ : Equiv.Perm ι,((σ.sign : ℤ) : ℂ)*pr u (fun i=>j0 (σ i)) y:=
  fun y=>Matrix.det_apply' _
 unfold co
 simp_rw [d,mul_sum]
 rw [sum_comm]
 refine sum_congr rfl fun σ _=>?_
 rw [← pr_on H,mul_sum]
 exact sum_congr rfl fun x _=>by ring

lemma det_anti (j0 : ι → J) : Anti (Det u j0):=fun σ x=>by
 have:=Matrix.det_permute' σ (Matrix.of fun o i=>u (j0 o) (x i))
 exact this

/-- Splitting along the determinant of the filled levels. -/
theorem split (H : Eig h u e) (j0 : ι → J) (i0 : Function.Injective j0) {t g : ℝ}
  (h1 : ∀ i,e (j0 i)≤t) (h2 : ∀ j,(∀ i,j ≠ j0 i) → t+g≤e j) (g0 : 0≤g) (a : Anti Ψ) :
  ∃ z : ℂ,(∑ x,‖Ψ x‖^2 = ‖z‖^2*∑ x,‖Det u j0 x‖^2+∑ x,‖Ψ x - z*Det u j0 x‖^2) ∧
   (∑ x,conj (Ψ x)*op h Ψ x).re = ‖z‖^2*(∑ x,conj (Det u j0 x)*op h (Det u j0) x).re +
    (∑ x,conj (Ψ x - z*Det u j0 x)*op h (fun x=>Ψ x - z*Det u j0 x) x).re ∧
   (∑ i,e (j0 i)+g)*∑ x,‖Ψ x - z*Det u j0 x‖^2 ≤
    (∑ x,conj (Ψ x - z*Det u j0 x)*op h (fun x=>Ψ x - z*Det u j0 x) x).re:=by
 set z:=co u Ψ j0 with hz
 have dj : co u (Det u j0) j0 = 1:=by
  rw [co_det H,Fintype.sum_eq_single 1]
  ·simp
  ·intro σ hσ
   rw [ite_eq_right,mul_zero]
   intro q
   exact hσ (Equiv.ext fun i=>(i0 (congrFun q i)).symm)
 set χ : (ι → X) → ℂ:=fun x=>Ψ x - z*Det u j0 x with hχ
 have cχ : ∀ j,co u χ j = co u Ψ j - z*co u (Det u j0) j:=fun j=>by
  unfold co; rw [mul_sum,← sum_sub_distrib]; exact sum_congr rfl fun x _=>by simp only [hχ]; ring
 have aχ : Anti χ:=fun σ x=>by simp only [hχ]; rw [a,det_anti j0 σ x]; ring
 have off : ∀ j,univ.image j ≠ univ.image j0 → co u (Det u j0) j = 0:=fun j hj=>by
  rw [co_det H]
  refine sum_eq_zero fun σ _=>?_
  rw [ite_eq_right,mul_zero]
  rintro rfl
  refine hj ?_
  ext k; simp only [mem_image,mem_univ,true_and]
  exact ⟨fun ⟨i,q⟩=>⟨σ i,q⟩,fun ⟨i,q⟩=>⟨σ⁻¹ i,by simpa using q⟩⟩
 have on' : ∀ j,univ.image j = univ.image j0 → co u χ j = 0:=fun j q=>by
  by_cases i : Function.Injective j
  ·have m : ∀ i,∃ k,j0 k = j i:=fun i=>by
    have : j i ∈ univ.image j0:=q ▸ mem_image_of_mem j (mem_univ i)
    obtain ⟨k,-,hk⟩:=mem_image.1 this
    exact ⟨k,hk⟩
   choose s hs using m
   have si : Function.Injective s:=fun p q h=>i (by rw [← hs,← hs,h])
   let σ:=Equiv.ofBijective s (Finite.injective_iff_bijective.1 si)
   have e1 : j = fun i=>j0 (σ i):=funext fun i=>(hs i).symm
   rw [e1,co_perm aχ,cχ,dj,← hz]; ring
  ·exact co_inj aχ i
 have sq : ∀ j,‖co u Ψ j‖^2 = ‖z‖^2*‖co u (Det u j0) j‖^2+‖co u χ j‖^2:=fun j=>by
  by_cases q : univ.image j = univ.image j0
  ·have:=on' j q
   rw [this]
   rw [cχ,sub_eq_zero] at this
   rw [this,norm_mul]; simp [mul_pow]
  ·rw [cχ,off j q]; simp
 have gi:=gap_ineq H aχ (F:=univ.image j0) (by rw [card_image_of_injective _ i0]; rfl) g0
  (fun j hj=>by obtain ⟨i,-,rfl⟩:=mem_image.1 hj; exact h1 i)
  (fun j hj=>h2 j fun i q=>hj (q ▸ mem_image_of_mem j0 (mem_univ i)))
 rw [sum_image fun _ _ _ _ h=>i0 h,sum_filter] at gi
 have r : ∑ j : ι → J,(if univ.image j ≠ univ.image j0 then ‖co u χ j‖^2 else 0) = ∑ x,‖χ x‖^2:=by
  rw [nsum H]
  refine sum_congr rfl fun j _=>?_
  split_ifs with q
  ·rfl
  ·rw [on' j (not_not.1 q)]; simp
 rw [r] at gi
 refine ⟨z,?_,?_,by linarith⟩
 ·change _ = _+∑ x,‖χ x‖^2
  rw [nsum H Ψ,nsum H (Det u j0),nsum H χ,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _=>sq j
 ·change _ = _+(∑ x,conj (χ x)*op h χ x).re
  rw [energy H Ψ,energy H (Det u j0),energy H χ,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re,mul_sum,
   ← sum_add_distrib]
  exact sum_congr rfl fun j _=>by rw [sq j]; ring
end

section
variable {β : Type*} [Fintype β] [DecidableEq β] {A : Matrix β β ℂ} {w : β → β → ℂ} {l : β → ℝ}
/-- The lowest levels with the gap `d` above them. -/
theorem fill' (H : Eig A w l) {O : Finset β} {μ d : ℝ} (d0 : 0 < d) {N : ℕ} (N0 : O.card = N)
  (lo : ∀ ψ : β → ℂ,(∀ a ∉ O,ψ a = 0) → qf A ψ≤(μ - d)*∑ a,‖ψ a‖^2)
  (hi : ∀ ψ : β → ℂ,(∀ a ∈ O,ψ a = 0) → (μ+d)*∑ a,‖ψ a‖^2≤qf A ψ) :
  ∃ f : Fin N → β,Function.Injective f ∧ (∀ i,l (f i)≤μ - d/2) ∧ ∀ j,(∀ i,j ≠ f i) → μ - d/2+d≤l j:=by
 have nn : ∀ ψ : β → ℂ,0≤∑ a,‖ψ a‖^2:=fun ψ=>sum_nonneg fun _ _=>sq_nonneg _
 have c1:=count H (O:=O) (μ:=μ - d/2) (d:=d/2) (by positivity)
  (fun ψ hψ=>by have:=lo ψ hψ; convert this using 2; ring) (fun ψ hψ=>by have:=hi ψ hψ; nlinarith [nn ψ])
 have c2:=count H (O:=O) (μ:=μ+d/2) (d:=d/2) (by positivity)
  (fun ψ hψ=>by have:=lo ψ hψ; nlinarith [nn ψ]) (fun ψ hψ=>by have:=hi ψ hψ; convert this using 2; ring)
 have sub : (univ.filter fun j=>l j < μ - d/2) ⊆ univ.filter fun j=>l j < μ+d/2:=fun j hj=>by
  have:=(mem_filter.1 hj).2
  exact mem_filter.2 ⟨mem_univ _,by linarith⟩
 have eq:=eq_of_subset_of_card_le sub (c2.trans c1.symm).le
 set F:=univ.filter fun j=>l j < μ - d/2 with hF
 let q:=(F.equivFinOfCardEq (c1.trans N0)).symm
 refine ⟨fun i=>q i,fun a b h=>q.injective (Subtype.ext h),fun i=>((mem_filter.1 (q i).2).2).le,fun j hj=>?_⟩
 have : j ∉ F:=fun h=>hj (q.symm ⟨j,h⟩) (by simp)
 rw [eq] at this
 have : ¬ l j < μ+d/2:=by simpa using this
 linarith
end

open R14.E14A.Reader R15.X15C.Free
local notation "NF"=>R14.E14A.Reader.Ne
variable {B : Finset Z} {L ε : ℝ} {M : ℕ}

/-- Sum of `|Ψ|²`. -/
def pn {N : ℕ} (Ψ : (El N → S) → ℂ) : ℝ:=∑' x,‖Ψ x‖^2
lemma pn_box {N : ℕ} {Ψ : (El N → S) → ℂ} (h : Supp B Ψ) : pn Ψ = ∑ x : El N → B × Fin 2,‖Ψ (em x)‖^2:=
 (box_sum (B:=B) (f:=fun x=>‖Ψ x‖^2) fun x hx=>by rw [h x hx]; simp).tsum_eq

/-- **Splitting along the lowest determinant in `B`**, with a gap `g/2` that depends on the box only. -/
theorem splitB {μ g : ℝ} (g0 : 0 < g) (h1 : ∀ a : Z,nsq (pt L a) < 1 → nsq (pt L a)/2≤μ - g)
  (h2 : ∀ a : Z,¬ nsq (pt L a) < 1 → μ+g≤nsq (pt L a)/2) (hε : |ε| ≤ g/4) (hB : Big B L M) :
  ∃ φ : Fin (NF L) → Z → ℂ,In B L φ ∧ ∀ Ψ : (El (NF L) → S) → ℂ,Supp B Ψ → Anti Ψ → ∃ c : ℂ,
   pn Ψ = ‖c‖^2+pn (fun x=>Ψ x - c*Psi φ x) ∧
   free L M ε Ψ = ‖c‖^2*free L M ε (Psi φ)+free L M ε (fun x=>Ψ x - c*Psi φ x) ∧
   (free L M ε (Psi φ)+g/2)*pn (fun x=>Ψ x - c*Psi φ x)≤free L M ε (fun x=>Ψ x - c*Psi φ x):=by
 obtain ⟨w,l,H⟩:=eig_exists (A B L M ε) A_herm
 obtain ⟨f,fi,f1,f2⟩:=fill' H (O:=univ.filter fun a : B=>nsq (pt L a) < 1) (μ:=μ) (d:=g/2)
  (by positivity) (occ_card hB) (fun ψ hψ=>by
   have b:=(abs_le.1 (form (L:=L) (M:=M) (ε:=ε) ψ)).2
   have n : 0≤∑ a,‖ψ a‖^2:=sum_nonneg fun _ _=>sq_nonneg _
   have k : ∑ a : B,nsq (pt L a)/2*‖ψ a‖^2≤(μ - g)*∑ a,‖ψ a‖^2:=by
    rw [mul_sum]
    refine sum_le_sum fun a _=>?_
    by_cases q : nsq (pt L a) < 1
    ·exact mul_le_mul_of_nonneg_right (h1 a q) (sq_nonneg _)
    ·rw [hψ a (by simpa using q)]; simp
   nlinarith) (fun ψ hψ=>by
   have b:=(abs_le.1 (form (L:=L) (M:=M) (ε:=ε) ψ)).1
   have n : 0≤∑ a,‖ψ a‖^2:=sum_nonneg fun _ _=>sq_nonneg _
   have k : (μ+g)*∑ a,‖ψ a‖^2≤∑ a : B,nsq (pt L a)/2*‖ψ a‖^2:=by
    rw [mul_sum]
    refine sum_le_sum fun a _=>?_
    by_cases q : nsq (pt L a) < 1
    ·rw [hψ a (by simpa using q)]; simp
    ·exact mul_le_mul_of_nonneg_right (h2 a q) (sq_nonneg _)
   nlinarith)
 let φ : Fin (NF L) → Z → ℂ:=fun i a=>if h : a ∈ B then w (f i) ⟨a,h⟩ else 0
 have φB : ∀ i (a : B),φ i a = w (f i) a:=fun i a=>by simp [φ]
 have φ0 : ∀ i,∀ a ∉ B,φ i a = 0:=fun i a ha=>dite_eq_right ha
 have I : In B L φ:=⟨orbitals_of_finite L B φ0 fun i j=>by
  rw [← sum_coe_sort B fun a=>conj (φ i a)*φ j a]
  simp_rw [φB]
  rw [H.on]; simp only [fi.eq_iff],φ0⟩
 let j0 : El (NF L) → B × Fin 2:=fun o=>(f (finProdFinEquiv.symm o).1,(finProdFinEquiv.symm o).2)
 have i0 : Function.Injective j0:=fun o o' h=>finProdFinEquiv.symm.injective
  (Prod.ext (fi (congrArg (fun q : B × Fin 2=>q.1) h)) (congrArg (fun q : B × Fin 2=>q.2) h))
 set c : ℂ:=((1/√((NF L*2).factorial : ℝ) : ℝ) : ℂ) with hc
 have c0 : c ≠ 0:=by
  rw [hc]; refine Complex.ofReal_ne_zero.2 (one_div_ne_zero (Real.sqrt_ne_zero'.2 ?_))
  exact Nat.cast_pos.2 (Nat.factorial_pos _)
 have D : ∀ y : El (NF L) → B × Fin 2,Psi φ (R15.X15C.Free.em y) = c*Det (us w) j0 y:=fun y=>by
  unfold Psi Det
  congr 2
  ext o e
  simp only [Matrix.of_apply,so,us,R15.X15C.Free.em,φB,j0]
 have Hs:=spin H
 have st:=psi_state I
 have mul_op : ∀ (k : ℂ) (Φ : (El (NF L) → B × Fin 2) → ℂ) x,op (hs (A B L M ε)) (fun y=>k*Φ y) x =
   k*op (hs (A B L M ε)) Φ x:=fun k Φ x=>by
  unfold op; simp_rw [mul_sum]
  exact sum_congr rfl fun i _=>sum_congr rfl fun y _=>by ring
 have nD : ‖c‖^2*∑ x : El (NF L) → B × Fin 2,‖Det (us w) j0 x‖^2 = 1:=by
  rw [← st.sum,mul_sum]; exact sum_congr rfl fun x _=>by rw [D,norm_mul,mul_pow]
 have fD : free L M ε (Psi φ) = ‖c‖^2*(∑ x,conj (Det (us w) j0 x)*op (hs (A B L M ε)) (Det (us w) j0) x).re:=by
  rw [free_op st.1,← Complex.re_ofReal_mul,mul_sum]
  congr 1
  refine sum_congr rfl fun x _=>?_
  rw [show (fun y=>Psi φ (em y)) = fun y=>c*Det (us w) j0 y from funext D,mul_op,D,map_mul]
  have : ((‖c‖^2 : ℝ) : ℂ) = conj c*c:=by rw [Complex.conj_mul']; push_cast; rfl
  rw [this]; ring
 have E0 : free L M ε (Psi φ) = ∑ o,l (j0 o).1:=by
  have : (∑ x,conj (Det (us w) j0 x)*op (hs (A B L M ε)) (Det (us w) j0) x).re =
    (∑ o,l (j0 o).1)*∑ x,‖Det (us w) j0 x‖^2:=by
   have : ∀ x,conj (Det (us w) j0 x)*op (hs (A B L M ε)) (Det (us w) j0) x =
     (((∑ o,l (j0 o).1)*‖Det (us w) j0 x‖^2 : ℝ) : ℂ):=fun x=>by
    have o1 : op (hs (A B L M ε)) (Det (us w) j0) x = ((∑ o,l (j0 o).1 : ℝ) : ℂ)*Det (us w) j0 x:=op_det Hs j0 x
    rw [o1,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul']; ring
   simp_rw [this]
   rw [← Complex.ofReal_sum,Complex.ofReal_re,mul_sum]
  rw [fD,this,mul_left_comm,nD,mul_one]
 refine ⟨φ,I,fun Ψ sΨ aΨ=>?_⟩
 obtain ⟨z,s1,s2,s3⟩:=split Hs j0 i0 (Ψ:=fun y=>Ψ (em y)) (t:=μ - g/2/2) (g:=g/2) (fun o=>f1 _)
  (fun j hj=>f2 _ fun i q=>hj (finProdFinEquiv (i,j.2))
   (by simp only [j0,Equiv.symm_apply_apply]; exact Prod.ext q rfl)) (by positivity) (fun σ x=>aΨ σ (em x))
 have e1 : ∀ y : El (NF L) → B × Fin 2,Ψ (em y) - z/c*Psi φ (em y) = Ψ (em y) - z*Det (us w) j0 y:=fun y=>by
  rw [D]; field_simp
 have sχ : Supp B fun x=>Ψ x - z/c*Psi φ x:=fun x hx=>by simp only [sΨ x hx,st.1 x hx,mul_zero,sub_zero]
 have nz : ‖z/c‖^2 = ‖z‖^2*∑ x : El (NF L) → B × Fin 2,‖Det (us w) j0 x‖^2:=by
  have : ‖c‖ ≠ 0:=norm_ne_zero_iff.2 c0
  rw [norm_div,div_pow,div_eq_iff (pow_ne_zero 2 this)]
  linear_combination -(‖z‖^2)*nD
 refine ⟨z/c,?_,?_,?_⟩
 ·rw [pn_box sΨ,pn_box sχ,nz]
  simp_rw [e1]; exact s1
 ·rw [free_op sΨ,free_op sχ]
  simp_rw [e1]
  rw [s2,fD]
  congr 1
  rw [nz]
  linear_combination -(‖z‖^2*(∑ x,conj (Det (us w) j0 x)*op (hs (A B L M ε)) (Det (us w) j0) x).re)*nD
 ·rw [free_op sχ,pn_box sχ,E0]
  simp_rw [e1]; exact s3
end R17.Z17D.Gap
end
section
open Finset Real Filter Topology
open scoped ComplexConjugate
namespace R17.Z17D.Form
open R14.E14A.Reader
open R13.E13B.Lat (wt w_sum ez_nn)
open R13.E13B.Orb (hw hw_nn)
variable {N : ℕ} {L : ℝ}
abbrev Cf (N : ℕ):=El N → S

/-- One plus the kinetic energy of a configuration. -/
def om (L : ℝ) (x : Cf N) : ℝ:=1+∑ i,nsq (pt L (x i).1)/2
lemma nsq_nn (p : P) : 0≤nsq p:=by unfold nsq; positivity
lemma om_one (x : Cf N) : 1≤om L x:=by
 unfold om; linarith [sum_nonneg fun i (_ : i ∈ univ)=>div_nonneg (nsq_nn (pt L (x i).1)) zero_le_two]
lemma om_wt (x : Cf N) (i : El N) : wt L (x i).1≤om L x:=by
 have : wt L (x i).1 = 1+nsq (pt L (x i).1)/2:=rfl
 rw [this]; unfold om
 linarith [single_le_sum (f:=fun i=>nsq (pt L (x i).1)/2) (fun i _=>div_nonneg (nsq_nn _) zero_le_two) (mem_univ i)]
lemma wt_one (a : Z) : 1≤wt L a:=by unfold wt; linarith [ez_nn (L:=L) a]
lemma wt_pos (a : Z) : 0 < wt L a:=one_pos.trans_le (wt_one a)

/-- Finite norm and kinetic energy. -/
def Fk (L : ℝ) (Ψ : Cf N → ℂ) : Prop:=Summable fun x=>om L x*‖Ψ x‖^2
/-- Norm squared plus kinetic energy. -/
def nk (L : ℝ) (Ψ : Cf N → ℂ) : ℝ:=∑' x,om L x*‖Ψ x‖^2
lemma t_nn (Ψ : Cf N → ℂ) (x) : 0≤om L x*‖Ψ x‖^2:=mul_nonneg (zero_le_one.trans (om_one x)) (sq_nonneg _)
lemma nk_nn (Ψ : Cf N → ℂ) : 0≤nk L Ψ:=tsum_nonneg (t_nn Ψ)
lemma Fk.sq {Ψ : Cf N → ℂ} (h : Fk L Ψ) : Summable fun x=>‖Ψ x‖^2:=
 Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun x=>le_mul_of_one_le_left (sq_nonneg _) (om_one x)) h
lemma Fk.add {Ψ Φ : Cf N → ℂ} (h : Fk L Ψ) (h' : Fk L Φ) : Fk L fun x=>Ψ x+Φ x:=
 Summable.of_nonneg_of_le (t_nn _) (fun x=>by
  have o:=zero_le_one.trans (om_one (L:=L) x)
  have : ‖Ψ x+Φ x‖^2≤2*‖Ψ x‖^2+2*‖Φ x‖^2:=by
   have:=norm_add_le (Ψ x) (Φ x)
   nlinarith [norm_nonneg (Ψ x+Φ x),sq_nonneg (‖Ψ x‖ - ‖Φ x‖)]
  calc _≤om L x*(2*‖Ψ x‖^2+2*‖Φ x‖^2):=mul_le_mul_of_nonneg_left this o
   _ = 2*(om L x*‖Ψ x‖^2)+2*(om L x*‖Φ x‖^2):=by ring) ((h.mul_left 2).add (h'.mul_left 2))
lemma nk_mul (c : ℂ) (Ψ : Cf N → ℂ) : nk L (fun x=>c*Ψ x) = ‖c‖^2*nk L Ψ:=by
 unfold nk; rw [← tsum_mul_left]; exact tsum_congr fun x=>by rw [norm_mul]; ring
lemma Fk.mul {Ψ : Cf N → ℂ} (h : Fk L Ψ) (c : ℂ) : Fk L fun x=>c*Ψ x:=
 (h.mul_left (‖c‖^2)).congr fun x=>by rw [norm_mul]; ring

/-! ### Bounded sesquilinear forms -/
/-- Sesquilinear and bounded by the norm with kinetic energy. -/
structure Sq (L K : ℝ) (F : (Cf N → ℂ) → (Cf N → ℂ) → ℂ) : Prop where
 k0 : 0≤K
 addl : ∀ Ψ Ψ' Φ,Fk L Ψ → Fk L Ψ' → Fk L Φ → F (fun x=>Ψ x+Ψ' x) Φ = F Ψ Φ+F Ψ' Φ
 addr : ∀ Φ Ψ Ψ',Fk L Φ → Fk L Ψ → Fk L Ψ' → F Φ (fun x=>Ψ x+Ψ' x) = F Φ Ψ+F Φ Ψ'
 mull : ∀ (c : ℂ) Ψ Φ,F (fun x=>c*Ψ x) Φ = conj c*F Ψ Φ
 mulr : ∀ (c : ℂ) Ψ Φ,F Ψ (fun x=>c*Φ x) = c*F Ψ Φ
 bd : ∀ Ψ Φ,Fk L Ψ → Fk L Φ → ‖F Ψ Φ‖≤K*(√(nk L Ψ)*√(nk L Φ))

lemma opt {x K a b : ℝ} (K0 : 0≤K) (a0 : 0≤a) (b0 : 0≤b) (h : ∀ η > 0,x≤K/2*(η*a+b/η)) :
  x≤K*(√a*√b):=by
 have t : Tendsto (fun τ : ℝ=>K*(√(a+τ)*√(b+τ))) (𝓝[>] 0) (𝓝 (K*(√(a+0)*√(b+0)))):=by
  refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
  fun_prop
 rw [add_zero,add_zero] at t
 refine ge_of_tendsto t ?_
 filter_upwards [self_mem_nhdsWithin] with τ (τ0 : 0 < τ)
 have A : 0 < √(a+τ):=sqrt_pos.2 (by linarith)
 have B : 0 < √(b+τ):=sqrt_pos.2 (by linarith)
 have A2:=sq_sqrt (show 0≤a+τ by linarith)
 have B2:=sq_sqrt (show 0≤b+τ by linarith)
 refine (h (√(b+τ)/√(a+τ)) (by positivity)).trans ?_
 have e1 : √(b+τ)/√(a+τ)*a≤√(a+τ)*√(b+τ):=by
  rw [div_mul_eq_mul_div,div_le_iff₀ A]; nlinarith
 have e2 : b/(√(b+τ)/√(a+τ))≤√(a+τ)*√(b+τ):=by
  rw [div_div_eq_mul_div,div_le_iff₀ B]; nlinarith
 nlinarith

section
variable {Pt : Type*}
/-- The form with kernel `k` along the maps `a`, `b`. -/
def G (k : Pt → ℂ) (a b : Pt → Cf N) (Ψ Φ : Cf N → ℂ) : ℂ:=∑' p,k p*(conj (Ψ (a p))*Φ (b p))
/-- Absolute convergence and bound. -/
def Bd (L K : ℝ) (k : Pt → ℂ) (a b : Pt → Cf N) : Prop:=∀ Ψ Φ : Cf N → ℂ,Fk L Ψ → Fk L Φ → ∀ η > (0:ℝ),
 Summable (fun p=>‖k p‖*(‖Ψ (a p)‖*‖Φ (b p)‖)) ∧
  ∑' p,‖k p‖*(‖Ψ (a p)‖*‖Φ (b p)‖)≤K/2*(η*nk L Ψ+nk L Φ/η)
lemma n_eq (k : Pt → ℂ) (a b : Pt → Cf N) (Ψ Φ : Cf N → ℂ) (p) :
  ‖k p*(conj (Ψ (a p))*Φ (b p))‖ = ‖k p‖*(‖Ψ (a p)‖*‖Φ (b p)‖):=by rw [norm_mul,norm_mul,RCLike.norm_conj]
lemma Bd.sm {K : ℝ} {k : Pt → ℂ} {a b : Pt → Cf N} (h : Bd L K k a b) {Ψ Φ : Cf N → ℂ} (h1 : Fk L Ψ) (h2 : Fk L Φ) :
  Summable fun p=>k p*(conj (Ψ (a p))*Φ (b p)):=
 Summable.of_norm ((h Ψ Φ h1 h2 1 one_pos).1.congr fun p=>(n_eq _ _ _ _ _ p).symm)
lemma Bd.toSq {K : ℝ} {k : Pt → ℂ} {a b : Pt → Cf N} (K0 : 0≤K) (h : Bd L K k a b) : Sq L K (G k a b) where
 k0:=K0
 addl Ψ Ψ' Φ h1 h2 h3:=by
  unfold G; rw [← (h.sm h1 h3).tsum_add (h.sm h2 h3)]
  exact tsum_congr fun p=>by rw [map_add]; ring
 addr Φ Ψ Ψ' h1 h2 h3:=by
  unfold G; rw [← (h.sm h1 h2).tsum_add (h.sm h1 h3)]
  exact tsum_congr fun p=>by ring
 mull c Ψ Φ:=by unfold G; rw [← tsum_mul_left]; exact tsum_congr fun p=>by rw [map_mul]; ring
 mulr c Ψ Φ:=by unfold G; rw [← tsum_mul_left]; exact tsum_congr fun p=>by ring
 bd Ψ Φ h1 h2:=opt K0 (nk_nn _) (nk_nn _) fun η η0=>by
  obtain ⟨s,t⟩:=h Ψ Φ h1 h2 η η0
  refine le_trans ?_ t
  unfold G
  exact (norm_tsum_le_tsum_norm (s.congr fun p=>(n_eq _ _ _ _ _ p).symm)).trans_eq (tsum_congr fun p=>n_eq _ _ _ _ _ p)
end

lemma Sq.add {K K' : ℝ} {F F' : (Cf N → ℂ) → (Cf N → ℂ) → ℂ} (h : Sq L K F) (h' : Sq L K' F') :
  Sq L (K+K') fun Ψ Φ=>F Ψ Φ+F' Ψ Φ where
 k0:=add_nonneg h.k0 h'.k0
 addl Ψ Ψ' Φ a b c:=by rw [h.addl _ _ _ a b c,h'.addl _ _ _ a b c]; ring
 addr Ψ Ψ' Φ a b c:=by rw [h.addr _ _ _ a b c,h'.addr _ _ _ a b c]; ring
 mull c Ψ Φ:=by rw [h.mull,h'.mull]; ring
 mulr c Ψ Φ:=by rw [h.mulr,h'.mulr]; ring
 bd Ψ Φ a b:=(norm_add_le _ _).trans (by linarith [h.bd _ _ a b,h'.bd _ _ a b])
lemma Sq.smul {K : ℝ} {F : (Cf N → ℂ) → (Cf N → ℂ) → ℂ} (h : Sq L K F) (r : ℂ) :
  Sq L (‖r‖*K) fun Ψ Φ=>r*F Ψ Φ where
 k0:=mul_nonneg (norm_nonneg _) h.k0
 addl Ψ Ψ' Φ a b c:=by rw [h.addl _ _ _ a b c]; ring
 addr Ψ Ψ' Φ a b c:=by rw [h.addr _ _ _ a b c]; ring
 mull c Ψ Φ:=by rw [h.mull]; ring
 mulr c Ψ Φ:=by rw [h.mulr]; ring
 bd Ψ Φ a b:=by rw [norm_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left (h.bd _ _ a b) (norm_nonneg _)
lemma Sq.zero : Sq L 0 fun _ _ : Cf N → ℂ=>0:=by
 refine ⟨le_rfl,?_,?_,?_,?_,?_⟩ <;> intros <;> simp
lemma Sq.sum {κ : Type*} [DecidableEq κ] (s : Finset κ) {K : κ → ℝ} {F : κ → (Cf N → ℂ) → (Cf N → ℂ) → ℂ}
  (h : ∀ i ∈ s,Sq L (K i) (F i)) : Sq L (∑ i ∈ s,K i) fun Ψ Φ=>∑ i ∈ s,F i Ψ Φ:=by
 induction s using Finset.induction_on with
 | empty=>simpa using Sq.zero
 | insert i s hi ih=>
  simp only [sum_insert hi]
  exact (h i (mem_insert_self _ _)).add (ih fun j hj=>h j (mem_insert_of_mem hj))

/-! ### The kinetic energy, the norm and the potential -/
lemma amgm {η : ℝ} (η0 : 0 < η) (F G : ℝ) : F*G≤1/2*(η*F^2+G^2/η):=by
 have : 0≤(η*F - G)^2/η:=by positivity
 have e : (η*F - G)^2/η = η*F^2+G^2/η - 2*(F*G):=by field_simp; ring
 linarith

lemma bd_diag {k : Cf N → ℂ} (hk : ∀ x,‖k x‖≤om L x) : Bd L 1 k id id:=fun Ψ Φ h1 h2 η η0=>by
 have t:=((h1.mul_left η).add (h2.div_const η)).mul_left (1/2)
 have le : ∀ x,‖k x‖*(‖Ψ (id x)‖*‖Φ (id x)‖) ≤
   1/2*(η*(om L x*‖Ψ x‖^2)+om L x*‖Φ x‖^2/η):=fun x=>by
  calc _≤om L x*(1/2*(η*‖Ψ x‖^2+‖Φ x‖^2/η)):=
     mul_le_mul (hk x) (amgm η0 _ _) (by positivity) (zero_le_one.trans (om_one x))
   _ = _:=by ring
 have s:=Summable.of_nonneg_of_le (fun x=>by positivity) le t
 refine ⟨s,(s.tsum_le_tsum le t).trans_eq ?_⟩
 rw [tsum_mul_left,(h1.mul_left η).tsum_add (h2.div_const η),tsum_mul_left,tsum_div_const]; rfl

lemma bd_lift (i : El N) (q : Z) : Bd L 1 (fun _=>1) id fun x : Cf N=>lift x i q:=fun Ψ Φ h1 h2 η η0=>by
 let e : Cf N ≃ Cf N:=⟨fun x=>lift x i q,fun x=>lift x i (-q),fun x=>by
  funext k; unfold lift; by_cases h : k = i <;> simp [h],fun x=>by
  funext k; unfold lift; by_cases h : k = i <;> simp [h]⟩
 have s2 : Summable fun x=>‖Φ (lift x i q)‖^2:=e.summable_iff.2 h2.sq
 have t2 : ∑' x,‖Φ (lift x i q)‖^2 = ∑' x,‖Φ x‖^2:=e.tsum_eq fun x=>‖Φ x‖^2
 have le1 : ∀ Ψ : Cf N → ℂ,Fk L Ψ → ∑' x,‖Ψ x‖^2≤nk L Ψ:=fun Ψ h=>
  h.sq.tsum_le_tsum (fun x=>le_mul_of_one_le_left (sq_nonneg _) (om_one x)) h
 have t:=((h1.sq.mul_left η).add (s2.div_const η)).mul_left (1/2)
 have le : ∀ x,‖(1:ℂ)‖*(‖Ψ (id x)‖*‖Φ (lift x i q)‖)≤1/2*(η*‖Ψ x‖^2+‖Φ (lift x i q)‖^2/η):=
  fun x=>by rw [norm_one,one_mul]; exact amgm η0 _ _
 have s:=Summable.of_nonneg_of_le (fun x=>by positivity) le t
 refine ⟨s,(s.tsum_le_tsum le t).trans ?_⟩
 rw [tsum_mul_left,(h1.sq.mul_left η).tsum_add (s2.div_const η),tsum_mul_left,tsum_div_const,t2]
 exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (le1 _ h1) η0.le)
  (div_le_div_of_nonneg_right (le1 _ h2) η0.le)) (by norm_num)

/-- Scalar product. -/
def Ip (Ψ Φ : Cf N → ℂ) : ℂ:=G (fun _=>1) id id Ψ Φ
lemma sq_I : Sq L 1 (Ip (N:=N)):=
 Bd.toSq zero_le_one (bd_diag fun x=>by rw [norm_one]; exact om_one x)
/-- Form of the energy without interaction. -/
def Hf (L : ℝ) (M : ℕ) (ε : ℝ) (Ψ Φ : Cf N → ℂ) : ℂ:=
 G (fun x=>((∑ i,nsq (pt L (x i).1)/2 : ℝ) : ℂ)) id id Ψ Φ +
  (ε : ℂ)*∑ i,(G (fun _=>1) id (fun x=>lift x i (kv M)) Ψ Φ+G (fun _=>1) id (fun x=>lift x i (-kv M)) Ψ Φ)
lemma bd_kin : Bd L 1 (fun x : Cf N=>((∑ i,nsq (pt L (x i).1)/2 : ℝ) : ℂ)) id id:=bd_diag fun x=>by
 rw [Complex.norm_real,norm_of_nonneg (sum_nonneg fun i _=>div_nonneg (nsq_nn _) zero_le_two)]; unfold om; linarith
lemma sq_H (M : ℕ) (ε : ℝ) : Sq L (1+‖(ε:ℂ)‖*∑ _i : El N,(1+1)) (Hf (N:=N) L M ε):=
 (Bd.toSq zero_le_one bd_kin).add ((Sq.sum univ fun i _=>(Bd.toSq zero_le_one (bd_lift i (kv M))).add
  (Bd.toSq zero_le_one (bd_lift i (-kv M)))).smul _)

lemma T_form {M : ℕ} {ε : ℝ} {Ψ : Cf N → ℂ} (h : Fk L Ψ) :
  HasSum (fun x=>conj (Ψ x)*R15.X15C.Free.T L M ε Ψ x) (Hf L M ε Ψ Ψ):=by
 have a:=(bd_kin.sm h h).hasSum
 have b:=hasSum_sum fun i (_ : i ∈ (univ : Finset (El N)))=>
  ((bd_lift i (kv M)).sm h h).hasSum.add ((bd_lift i (-kv M)).sm h h).hasSum
 refine (a.add (b.mul_left (ε : ℂ))).congr_fun fun x=>?_
 unfold R15.X15C.Free.T
 rw [sum_add_distrib,← sum_mul,← mul_sum,← Complex.ofReal_sum]
 simp only [id,one_mul,← mul_add,← mul_sum]; ring

/-- The energy without interaction controls the kinetic energy. -/
lemma nk_le {M : ℕ} {ε : ℝ} {Ψ : Cf N → ℂ} (h : Fk L Ψ) :
  nk L Ψ≤(Hf L M ε Ψ Ψ).re+(1+2 * |ε| * (N*2))*∑' x,‖Ψ x‖^2:=by
 have p0 : 0≤∑' x,‖Ψ x‖^2:=tsum_nonneg fun _=>sq_nonneg _
 have k : nk L Ψ = (G (fun x=>((∑ i,nsq (pt L (x i).1)/2 : ℝ) : ℂ)) id id Ψ Ψ).re+∑' x,‖Ψ x‖^2:=by
  have a:=Complex.hasSum_re (bd_kin.sm h h).hasSum
  refine ((a.add h.sq.hasSum).congr_fun fun x=>?_).tsum_eq
  rw [id,Complex.re_ofReal_mul,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]; unfold om; ring
 have l : ∀ i q,‖G (fun _=>1) id (fun x=>lift x i q) Ψ Ψ‖≤∑' x,‖Ψ x‖^2:=fun i q=>by
  let e : Cf N ≃ Cf N:=⟨fun x=>lift x i q,fun x=>lift x i (-q),fun x=>by
   funext k; unfold lift; by_cases h : k = i <;> simp [h],fun x=>by
   funext k; unfold lift; by_cases h : k = i <;> simp [h]⟩
  have s2 : HasSum (fun x=>‖Ψ (lift x i q)‖^2) (∑' x,‖Ψ x‖^2):=e.hasSum_iff.2 h.sq.hasSum
  refine (tsum_of_norm_bounded ((h.sq.hasSum.add s2).div_const 2) fun x=>?_).trans_eq (by ring)
  rw [one_mul,norm_mul,RCLike.norm_conj,id]
  nlinarith [sq_nonneg (‖Ψ x‖ - ‖Ψ (lift x i q)‖)]
 have b : ‖(ε : ℂ)*∑ i,(G (fun _=>1) id (fun x=>lift x i (kv M)) Ψ Ψ+G (fun _=>1) id (fun x=>lift x i (-kv M)) Ψ Ψ)‖
   ≤ |ε| * (N*2*(2*∑' x,‖Ψ x‖^2)):=by
  rw [norm_mul,Complex.norm_real,norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((sum_le_sum fun i _=>(norm_add_le _ _).trans
   (add_le_add (l i _) (l i _))).trans_eq ?_)) (abs_nonneg _)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring
 have c:=(abs_le.1 ((Complex.abs_re_le_norm _).trans b)).1
 rw [k]; unfold Hf; rw [Complex.add_re]; linarith

end R17.Z17D.Form
end
#print axioms R17.Z17D.Gap.splitB
#print axioms R17.Z17D.Form.sq_H