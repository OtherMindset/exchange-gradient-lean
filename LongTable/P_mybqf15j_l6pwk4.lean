import LongTable.P_mybqbi9u_k3mff6
/-!
Exchange gradient, Z17D file 3 of 4 (supporting). Over all plane waves: the determinant of orbitals of finite kinetic
energy has finite kinetic energy and twice their one-body energy (`psi_energy`); a bounded form at a state of energy `δ`
above the lowest determinant differs from its value there by at most `K (√δ + δ)` (`key`), so the lowest determinant is
alone up to a phase (`unique`) and the energy has a first-order expansion in the form (`first_order`). Reader's form: file 4.
-/
open Finset Real Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
namespace R17.Z17D.Form
open R14.E14A.Reader
variable {N : ℕ} {L : ℝ}
/-- Bounded forms are continuous along the cuts. -/
lemma Sq.lim {K : ℝ} {F : (Cf N → ℂ) → (Cf N → ℂ) → ℂ} (h : Sq L K F) {Ψ : Cf N → ℂ} (hΨ : Fk L Ψ) :
  Tendsto (fun B=>F (cut B Ψ) (cut B Ψ)) atTop (𝓝 (F Ψ Ψ)):=by
 have d : ∀ B,Fk L fun x=>cut B Ψ x+-1*Ψ x:=fun B=>(cut_fk B hΨ).add (hΨ.mul _)
 have e : ∀ B,F (cut B Ψ) (cut B Ψ) - F Ψ Ψ = F (fun x=>cut B Ψ x+-1*Ψ x) (cut B Ψ) +
   F Ψ fun x=>cut B Ψ x+-1*Ψ x:=fun B=>by
  rw [h.addl _ _ _ (cut_fk B hΨ) (hΨ.mul _) (cut_fk B hΨ),h.addr _ _ _ hΨ (cut_fk B hΨ) (hΨ.mul _),h.mull,h.mulr]
  simp only [map_neg,map_one]; ring
 have le : ∀ B,nk L (cut B Ψ)≤nk L Ψ:=fun B=>(cut_fk B hΨ).tsum_le_tsum (fun x=>by
  unfold cut; split_ifs
  ·exact le_rfl
  ·rw [norm_zero]; simpa using t_nn Ψ x) hΨ
 rw [tendsto_iff_norm_sub_tendsto_zero]
 have z:=((continuous_sqrt.tendsto 0).comp (cut_lim hΨ)).const_mul (2*K*√(nk L Ψ))
 rw [sqrt_zero,mul_zero] at z
 refine squeeze_zero (fun _=>norm_nonneg _) (fun B=>?_) z
 rw [e]
 refine (norm_add_le _ _).trans ((add_le_add (h.bd _ _ (d B) (cut_fk B hΨ)) (h.bd _ _ hΨ (d B))).trans ?_)
 have:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le B))
  (sqrt_nonneg (nk L fun x=>cut B Ψ x+-1*Ψ x))) h.k0
 simp only [Function.comp]; linarith
end R17.Z17D.Form
namespace R17.Z17D.Key
open R14.E14A.Reader R17.Z17D.Form R17.Z17D.Gap
open R15.X15C.Fock (Anti)
open R15.X15C.Free (free Supp In Big psi_state free_psi)
local notation "NF"=>R14.E14A.Reader.Ne
variable {N : ℕ} {L ε : ℝ} {M : ℕ}

lemma free_H {Ψ : Cf N → ℂ} (h : Fk L Ψ) : free L M ε Ψ = (Hf L M ε Ψ Ψ).re:=by unfold free; rw [(T_form h).tsum_eq]
lemma pn_I {Ψ : Cf N → ℂ} (h : Fk L Ψ) : pn Ψ = (Ip Ψ Ψ).re:=by
 have:=Complex.hasSum_re ((bd_diag (L:=L) (k:=fun _ : Cf N=>(1:ℂ)) fun x=>by rw [norm_one]; exact om_one x).sm h h).hasSum
 refine (HasSum.congr_fun this fun x=>?_).tsum_eq
 rw [one_mul,id,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
lemma pn_nn (Ψ : Cf N → ℂ) : 0≤pn Ψ:=tsum_nonneg fun _=>sq_nonneg _
lemma supp_fk {B : Finset Z} {Ψ : Cf N → ℂ} (h : Supp B Ψ) : Fk L Ψ:=
 (R15.X15C.Free.box_sum (B:=B) (f:=fun x=>om L x*‖Ψ x‖^2) fun x hx=>by rw [h x hx]; simp).summable

/-! ### Closeness of a bounded form -/
lemma close {K : ℝ} {F : (Cf N → ℂ) → (Cf N → ℂ) → ℂ} (h : Sq L K F) {Ψ D χ : Cf N → ℂ} {c : ℂ} {X p δ G K1 M0 : ℝ}
  (e : Ψ = fun x=>c*D x+χ x) (hD : Fk L D) (hχ : Fk L χ) (hp : p = ‖c‖^2+X) (X0 : 0≤X) (G0 : 0 < G)
  (hX : G*X≤δ) (k1 : nk L χ≤K1*δ) (K10 : 0≤K1) (m0 : nk L D≤M0) :
  ‖F Ψ Ψ - (p : ℂ)*F D D‖≤(2*K*√M0*√K1+K*K1+K*M0/G)*(√p*√δ+δ):=by
 have K0:=h.k0
 have δ0 : 0≤δ:=(mul_nonneg G0.le X0).trans hX
 have M00:=(nk_nn D).trans m0
 have ex : F Ψ Ψ - (p : ℂ)*F D D = conj c*F D χ+c*F χ D+F χ χ - (X : ℂ)*F D D:=by
  have cc : conj c*c = ((‖c‖^2 : ℝ) : ℂ):=by rw [Complex.conj_mul']; push_cast; rfl
  rw [e,h.addl _ _ _ (hD.mul c) hχ ((hD.mul c).add hχ),h.addr _ _ _ (hD.mul c) (hD.mul c) hχ,
   h.addr _ _ _ hχ (hD.mul c) hχ,h.mull,h.mulr,h.mull,h.mulr,hp,Complex.ofReal_add,← cc]; ring
 have cp : ‖c‖≤√p:=le_sqrt_of_sq_le (by linarith)
 have s1 : √(nk L χ)≤√K1*√δ:=by rw [← sqrt_mul K10]; exact sqrt_le_sqrt k1
 have s2 : √(nk L D)≤√M0:=sqrt_le_sqrt m0
 have b1 : ‖F D χ‖≤K*(√M0*(√K1*√δ)):=(h.bd _ _ hD hχ).trans
  (mul_le_mul_of_nonneg_left (mul_le_mul s2 s1 (sqrt_nonneg _) (sqrt_nonneg _)) K0)
 have b2 : ‖F χ D‖≤K*(√M0*(√K1*√δ)):=(h.bd _ _ hχ hD).trans
  (mul_le_mul_of_nonneg_left ((mul_le_mul s1 s2 (sqrt_nonneg _) (by positivity)).trans_eq (mul_comm _ _)) K0)
 have b3 : ‖F χ χ‖≤K*(K1*δ):=(h.bd _ _ hχ hχ).trans
  (mul_le_mul_of_nonneg_left (by rw [mul_self_sqrt (nk_nn _)]; exact k1) K0)
 have b4 : ‖F D D‖≤K*M0:=(h.bd _ _ hD hD).trans
  (mul_le_mul_of_nonneg_left (by rw [mul_self_sqrt (nk_nn _)]; exact m0) K0)
 have b5 : X*‖F D D‖≤K*M0/G*δ:=by
  have : X≤δ/G:=by rw [le_div_iff₀ G0]; linarith
  calc _≤δ/G*(K*M0):=mul_le_mul this b4 (norm_nonneg _) (by positivity)
   _ = _:=by ring
 have c0 : ∀ z : ℂ,‖z‖≤K*(√M0*(√K1*√δ)) → ‖c‖*‖z‖≤K*√M0*√K1*(√p*√δ):=fun z hz=>by
  calc _≤√p*(K*(√M0*(√K1*√δ))):=mul_le_mul cp hz (norm_nonneg _) (sqrt_nonneg _)
   _ = _:=by ring
 rw [ex]
 refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
 rw [norm_mul,norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,norm_of_nonneg X0]
 have r1:=c0 _ b1
 have r2:=c0 _ b2
 have q0 : 0≤√p*√δ:=by positivity
 have q1 : 0≤2*K*√M0*√K1*δ:=by positivity
 have q2 : 0≤(K*K1+K*M0/G)*(√p*√δ):=by positivity
 linarith [show (2*K*√M0*√K1+K*K1+K*M0/G)*(√p*√δ+δ) = 2*(K*√M0*√K1*(√p*√δ)) +
  2*K*√M0*√K1*δ+(K*K1+K*M0/G)*(√p*√δ)+(K*(K1*δ)+K*M0/G*δ) by ring]

/-! ### The determinant of orbitals over all plane waves -/
section
open R14.E14A.Slater
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] {χ χ' : ι → ι → X → ℂ}
lemma overlap2 (h : ∀ e o,Summable fun y=>‖χ' e o y‖^2) (h' : ∀ e o,Summable fun y=>‖χ e o y‖^2) :
  HasSum (fun x=>conj (amp χ' x)*amp χ x)
   (∑ σ : Equiv.Perm ι,∑ τ : Equiv.Perm ι,((σ.sign : ℤ) : ℂ)*((τ.sign : ℤ) : ℂ) *
    ∏ e,ov (χ' e (σ e)) (χ e (τ e))):=by
 have : ∀ x,conj (amp χ' x)*amp χ x = ∑ σ : Equiv.Perm ι,∑ τ : Equiv.Perm ι,
   ((σ.sign : ℤ) : ℂ)*((τ.sign : ℤ) : ℂ)*∏ e,(conj (χ' e (σ e) (x e))*χ e (τ e) (x e)):=fun x=>by
  rw [amp_apply,amp_apply,map_sum,sum_mul_sum]
  refine sum_congr rfl fun σ _=>sum_congr rfl fun τ _=>?_
  rw [map_mul,map_prod,map_intCast,prod_mul_distrib]; ring
 simp_rw [this]
 refine hasSum_sum fun σ _=>hasSum_sum fun τ _=>HasSum.mul_left _ ?_
 exact hasSum_pi (f:=fun e y=>conj (χ' e (σ e) y)*χ e (τ e) y) fun e=>
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>mul_bd _ _) (((h _ _).add (h' _ _)).div_const 2)

/-- Expectation of a multiplication operator `r²` on each electron. -/
lemma diag_body {ψ : ι → X → ℂ} (r : X → ℝ) (h : ∀ o,Summable fun y=>‖ψ o y‖^2) (on : ON ψ)
  (hr : ∀ o,Summable fun y=>‖(r y : ℂ)*ψ o y‖^2) :
  HasSum (fun x=>(∑ i,r (x i)^2)*‖amp (fun _=>ψ) x‖^2)
   ((Fintype.card ι).factorial*∑ o,∑' y,‖(r y : ℂ)*ψ o y‖^2):=by
 let α : ι → X → ℂ:=fun o y=>(r y : ℂ)*ψ o y
 have su : ∀ i e o,Summable fun y=>‖act1 ψ α i e o y‖^2:=fun i e o=>by
  unfold act1; split_ifs
  ·exact hr o
  ·exact h o
 have k:=hasSum_sum fun i (_ : i ∈ (univ : Finset ι))=>overlap2 (su i) (su i)
 have am : ∀ i x,amp (act1 ψ α i) x = (r (x i) : ℂ)*amp (fun _=>ψ) x:=fun i x=>by
  rw [amp_apply,amp_apply,mul_sum]
  refine sum_congr rfl fun σ _=>?_
  rw [← mul_prod_erase univ _ (mem_univ i),← mul_prod_erase univ (fun e=>ψ (σ e) (x e)) (mem_univ i)]
  have : ∏ e ∈ univ.erase i,act1 ψ α i e (σ e) (x e) = ∏ e ∈ univ.erase i,ψ (σ e) (x e):=
   prod_congr rfl fun e he=>by unfold act1; rw [ite_eq_right (ne_of_mem_erase he)]
  rw [this]; unfold act1; rw [ite_eq_left rfl]; ring
 have va : ∀ i,∑ σ : Equiv.Perm ι,∑ τ : Equiv.Perm ι,((σ.sign : ℤ) : ℂ)*((τ.sign : ℤ) : ℂ) *
   ∏ e,ov (act1 ψ α i e (σ e)) (act1 ψ α i e (τ e)) = ∑ σ : Equiv.Perm ι,ov (α (σ i)) (α (σ i)):=fun i=>
  sum_congr rfl fun σ _=>by
   rw [perm_one (fun e o o'=>ov (act1 ψ α i e o) (act1 ψ α i e o')) i (fun e he o o'=>by
    unfold act1; rw [ite_eq_right he]; exact on o o') σ]
   unfold act1; rw [ite_eq_left rfl]
 simp_rw [va,am] at k
 rw [sum_comm] at k
 have c : ∀ σ : Equiv.Perm ι,∑ i,ov (α (σ i)) (α (σ i)) = ∑ o,ov (α o) (α o):=fun σ=>
  Equiv.sum_comp σ fun o=>ov (α o) (α o)
 simp_rw [c] at k
 rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul] at k
 have o : ∀ o,ov (α o) (α o) = ((∑' y,‖(r y : ℂ)*ψ o y‖^2 : ℝ) : ℂ):=fun o=>by
  unfold ov; rw [Complex.ofReal_tsum]
  exact tsum_congr fun y=>by rw [Complex.conj_mul']; push_cast; rfl
 simp_rw [o] at k
 have k:=Complex.hasSum_re k
 rw [← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re] at k
 refine k.congr_fun fun x=>?_
 rw [Complex.re_sum,sum_mul]
 refine sum_congr rfl fun i _=>?_
 rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,norm_mul,mul_pow,Complex.norm_real,norm_eq_abs,sq_abs]
end

variable {φ : Fin N → Z → ℂ}
lemma kin_psi (h : Orbitals L φ) : HasSum (fun x=>(∑ i,nsq (pt L (x i).1)/2)*‖Psi φ x‖^2)
  (2*∑ i,∑' a,nsq (pt L a)/2*‖φ i a‖^2):=by
 let r : S → ℝ:=fun p=>√(nsq (pt L p.1)/2)
 have r2 : ∀ p,r p^2 = nsq (pt L p.1)/2:=fun p=>sq_sqrt (div_nonneg (nsq_nn _) zero_le_two)
 have rs : ∀ o : El N,HasSum (fun p=>‖(r p : ℂ)*so φ o p‖^2)
   (∑' a,nsq (pt L a)/2*‖φ (finProdFinEquiv.symm o).1 a‖^2):=fun o=>by
  refine (R14.E14A.Waves.spin (finProdFinEquiv.symm o).2 (h.1 (finProdFinEquiv.symm o).1).2.hasSum).congr_fun fun p=>?_
  rw [norm_mul,mul_pow,Complex.norm_real,norm_eq_abs,sq_abs,r2]
  unfold so; split_ifs <;> simp
 have k:=(diag_body r (fun o=>(R14.E14A.Waves.so_one (φ:=φ) h o).summable) (R14.E14A.Waves.so_on (φ:=φ) h)
  fun o=>(rs o).summable).mul_left ((1/√((N*2).factorial : ℝ))^2)
 have f0 : (0:ℝ) < (N*2).factorial:=Nat.cast_pos.2 (Nat.factorial_pos _)
 convert k using 1
 ·funext x
  rw [show Psi φ x = ((1/√((N*2).factorial : ℝ) : ℝ) : ℂ)*R14.E14A.Slater.amp (fun _=>so φ) x from rfl,norm_mul,
   Complex.norm_real,mul_pow,norm_eq_abs,sq_abs]
  simp_rw [r2]; exact mul_left_comm _ _ _
 ·have q : ∀ o : El N,∑' y : S,‖(r y : ℂ)*R14.E14A.Waves.so φ o y‖^2 = _:=fun o=>(rs o).tsum_eq
  simp_rw [q]
  rw [Fintype.card_fin,div_pow,one_pow,sq_sqrt f0.le,← mul_assoc,one_div,inv_mul_cancel₀ f0.ne',one_mul,
   Equiv.sum_comp finProdFinEquiv.symm fun p : Fin N × Fin 2=>∑' a,nsq (pt L a)/2*‖φ p.1 a‖^2,
   Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun i _=>by rw [Fin.sum_univ_two]; ring

lemma psi_fk (h : Orbitals L φ) : Fk L (Psi φ):=
 ((normalised h).summable.add (kin_psi h).summable).congr fun x=>by unfold om; ring

/-- The energy of the determinant, over all plane waves. -/
lemma psi_energy (L0 : 0 < L) (h : Orbitals L φ) : free L M ε (Psi φ) = 2*Energy L M ε φ:=by
 have hk:=psi_fk h
 have k : G (fun x : Cf N=>((∑ i,nsq (pt L (x i).1)/2 : ℝ) : ℂ)) id id (Psi φ) (Psi φ) =
   ((2*∑ i,∑' a,nsq (pt L a)/2*‖φ i a‖^2 : ℝ) : ℂ):=by
  refine ((Complex.hasSum_ofReal.2 (kin_psi h)).congr_fun fun x=>?_).tsum_eq
  rw [id,Complex.conj_mul']; push_cast; rfl
 have s : ∀ q,∑ i,G (fun _=>1) id (fun x : Cf N=>lift x i q) (Psi φ) (Psi φ) = 2*∑ i,R14.E14A.Waves.A φ q i i:=fun q=>by
  have a:=hasSum_sum fun i (_ : i ∈ (univ : Finset (El N)))=>((bd_lift i q).sm hk hk).hasSum
  have b:=(density_is_expectation h q).mul_left ((L:ℂ)^3)
  have l3 : (L:ℂ)^3 ≠ 0:=pow_ne_zero _ (Complex.ofReal_ne_zero.2 L0.ne')
  have c:=a.unique (b.congr_fun fun x=>by
   simp only [id,one_mul,← mul_sum]
   rw [mul_left_comm,← mul_assoc ((L:ℂ)^3),mul_one_div_cancel l3,one_mul])
  refine Eq.trans c ?_
  unfold R14.E14A.Reader.dens dm
  rw [Summable.tsum_finsetSum fun i _=>?_]
  ·have : ∀ i,∑' a,φ i (a+q)*conj (φ i a) = R14.E14A.Waves.A φ q i i:=fun i=>
    tsum_congr fun a=>mul_comm _ _
   simp_rw [this]; rw [← mul_assoc,mul_div_cancel₀ _ l3]
  ·exact (R14.E14A.Waves.A_sum (φ:=φ) h q i i).congr fun a=>mul_comm _ _
 rw [free_H hk]
 unfold Hf
 rw [k,sum_add_distrib,s,s]
 have e : Energy L M ε φ = R13.E13B.Orb.Kin (fun a=>nsq (pt L a)/2) φ+ε*R13.E13B.Orb.Pot (kv M) φ:=
  R13.E13B.Orb.en_split (e:=fun a=>nsq (pt L a)/2) h
 rw [e]
 unfold R13.E13B.Orb.Kin R13.E13B.Orb.Pot
 simp_rw [R14.E14A.Waves.A_neg]
 have r : (∑ i,R14.E14A.Waves.A φ (kv M) i i+∑ i,conj (R14.E14A.Waves.A φ (kv M) i i)).re =
   ∑ i,2*(R14.E14A.Waves.A φ (kv M) i i).re:=by
  rw [Complex.add_re,Complex.re_sum,Complex.re_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _=>by rw [Complex.conj_re]; ring
 rw [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,← mul_add,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
  Complex.re_ofReal_mul,r]
 unfold R14.E14A.Waves.A; ring

/-! ### The key inequality -/
/-- Lowest orbitals over all plane waves. -/
def Gd (L : ℝ) (M : ℕ) (ε : ℝ) (φ : Fin (NF L) → Z → ℂ) : Prop:=
 Orbitals L φ ∧ ∀ φ' : Fin (NF L) → Z → ℂ,Orbitals L φ' → Energy L M ε φ≤Energy L M ε φ'

lemma big_ev (L0 : 0 < L) (M : ℕ) : ∀ᶠ B in (atTop : Filter (Finset Z)),Big B L M:=by
 obtain ⟨B0,h⟩:=R12.E12C.Reader.big_exists M L0
 have h : Big B0 L M:=h
 filter_upwards [eventually_ge_atTop B0] with B hB a ha
 exact ⟨hB (h a ha).1,hB (h a ha).2.1,hB (h a ha).2.2⟩

lemma psi_one (h : Orbitals L φ) : pn (Psi φ) = 1:=(normalised h).tsum_eq

/-- **Key inequality.** For small `ε` no state lies below the lowest determinant, and a bounded form differs from its
value there by at most `K₂ (√(p δ) + δ)`, `δ` the excess energy and `p` the norm squared. -/
theorem key (L0 : 0 < L) (M0 : 0 < M) : ∃ ε0 > 0,∀ ε,|ε| < ε0 → ∀ φ,Gd L M ε φ → ∀ {K : ℝ}
  {F : (Cf (NF L) → ℂ) → (Cf (NF L) → ℂ) → ℂ},Sq L K F → ∃ K2 ≥ 0,∀ Ψ : Cf (NF L) → ℂ,Fk L Ψ → Anti Ψ →
   0≤free L M ε Ψ - free L M ε (Psi φ)*pn Ψ ∧
   ‖F Ψ Ψ - (pn Ψ : ℂ)*F (Psi φ) (Psi φ)‖≤K2*(√(pn Ψ)*√(free L M ε Ψ - free L M ε (Psi φ)*pn Ψ) +
    (free L M ε Ψ - free L M ε (Psi φ)*pn Ψ)):=by
 obtain ⟨μ,g,_,_,_,H⟩:=R13.E13B.Lat.hyp L0 M0
 have g0:=H.g0
 have h1 : ∀ a : Z,nsq (pt L a) < 1 → nsq (pt L a)/2≤μ - g:=fun a ha=>H.lo a ((R13.E13B.Lat.mem_Sf L0 a).2 ha)
 have h2 : ∀ a : Z,¬ nsq (pt L a) < 1 → μ+g≤nsq (pt L a)/2:=fun a ha=>
  H.hi a fun h=>ha ((R13.E13B.Lat.mem_Sf L0 a).1 h)
 refine ⟨g/4,by positivity,fun ε hε φ hφ K F hF=>?_⟩
 set E0:=free L M ε (Psi φ) with hE0
 set κ:=1+2 * |ε| * (NF L*2 : ℝ) with hκ
 have κ0 : 0≤κ:=by positivity
 set Mb:=2*(|E0| + 1)+κ with hM
 have Mb0 : 0≤Mb:=by positivity
 set K1:=1+Mb/(g/2) with hK1
 have K10 : 0≤K1:=by positivity
 set K2:=2*K*√Mb*√K1+K*K1+K*Mb/(g/2) with hK2
 have K0:=hF.k0
 have K20 : 0≤K2:=by positivity
 have fφ:=psi_fk hφ.1
 have aφ : Anti (Psi φ):=antisymmetric φ
 let R : ℝ → ℝ → ℝ:=fun p δ=>K2*(√p*√δ+δ)
 -- in a large finite set
 have fin : ∀ᶠ B in (atTop : Filter (Finset Z)),Big B L M ∧ 1/2≤pn (cut B (Psi φ)) ∧
   free L M ε (cut B (Psi φ)) ≤ |E0| + 1:=by
  have t1:=(Complex.continuous_re.tendsto _).comp (sq_I.lim fφ)
  have t2:=(Complex.continuous_re.tendsto _).comp ((sq_H M ε).lim fφ)
  rw [← pn_I fφ,psi_one hφ.1] at t1
  rw [← free_H fφ] at t2
  filter_upwards [big_ev L0 M,t1.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num),
   t2.eventually_lt_const (show E0 < |E0| + 1 by linarith [le_abs_self E0])] with B b1 b2 b3
  refine ⟨b1,?_,?_⟩
  ·rw [pn_I (cut_fk B fφ)]; exact b2.le
  ·rw [free_H (cut_fk B fφ)]; exact b3.le
 have loc : ∀ B,Big B L M → 1/2≤pn (cut B (Psi φ)) → free L M ε (cut B (Psi φ)) ≤ |E0| + 1 →
   ∃ D : Cf (NF L) → ℂ,∀ Ψ : Cf (NF L) → ℂ,Supp B Ψ → Anti Ψ → 0≤free L M ε Ψ - E0*pn Ψ ∧
    ‖F Ψ Ψ - (pn Ψ : ℂ)*F D D‖≤R (pn Ψ) (free L M ε Ψ - E0*pn Ψ):=fun B hB b2 b3=>by
  obtain ⟨φB,I,hs⟩:=splitB g0 h1 h2 hε.le hB
  set D:=Psi φB
  set e:=free L M ε D with he
  have fD:=psi_fk I.1
  have eE : E0≤e:=by
   rw [hE0,he,psi_energy L0 hφ.1,psi_energy L0 I.1]; linarith [hφ.2 _ I.1]
  have ex : ∀ Ψ : Cf (NF L) → ℂ,Supp B Ψ → Anti Ψ → ∃ (c : ℂ) (χ : Cf (NF L) → ℂ),Supp B χ ∧
    (Ψ = fun x=>c*D x+χ x) ∧ pn Ψ = ‖c‖^2+pn χ ∧ free L M ε χ = free L M ε Ψ - e*pn Ψ+e*pn χ ∧
    g/2*pn χ≤free L M ε Ψ - e*pn Ψ:=fun Ψ s a=>by
   obtain ⟨c,c1,c2,c3⟩:=hs Ψ s a
   refine ⟨c,fun x=>Ψ x - c*D x,fun x hx=>?_,funext fun x=>by ring,c1,?_,?_⟩
   ·simp only [s x hx,(psi_state I).1 x hx,D,mul_zero,sub_zero]
   ·rw [c2,c1]; ring
   ·rw [c1,c2]; linarith
  have eM : e+κ≤Mb:=by
   obtain ⟨c,χ,-,-,-,-,d⟩:=ex _ (cut_supp B (Psi φ)) (cut_anti B aφ)
   have:=(mul_nonneg (by positivity : 0≤g/2) (pn_nn χ)).trans d
   have : e≤2*(|E0| + 1):=by
    by_contra k
    push Not at k
    nlinarith [abs_nonneg E0]
   linarith
  refine ⟨D,fun Ψ s a=>?_⟩
  obtain ⟨c,χ,sχ,d1,d2,d3,d4⟩:=ex Ψ s a
  set δ:=free L M ε Ψ - e*pn Ψ with hδ
  have δ0 : 0≤δ:=(mul_nonneg (by positivity) (pn_nn χ)).trans d4
  have δδ : δ≤free L M ε Ψ - E0*pn Ψ:=by rw [hδ]; nlinarith [pn_nn Ψ]
  refine ⟨δ0.trans δδ,?_⟩
  have n1 : nk L χ≤K1*δ:=by
   have:=nk_le (M:=M) (ε:=ε) (supp_fk (L:=L) sχ)
   rw [← free_H (supp_fk sχ),d3] at this
   have q : pn χ≤δ/(g/2):=by rw [le_div_iff₀ (by positivity)]; linarith
   have q2 : Mb*pn χ≤Mb*(δ/(g/2)):=mul_le_mul_of_nonneg_left q Mb0
   have q3 : (e+κ)*pn χ≤Mb*pn χ:=mul_le_mul_of_nonneg_right eM (pn_nn χ)
   have q4 : K1*δ = δ+Mb*(δ/(g/2)):=by rw [hK1]; ring
   have q5 : nk L χ≤δ+e*pn χ+κ*pn χ:=by rw [hκ]; exact this
   rw [q4]; linarith
  have n2 : nk L D≤Mb:=by
   have:=nk_le (M:=M) (ε:=ε) fD
   rw [← free_H fD,show ∑' x,‖Psi φB x‖^2 = 1 from psi_one I.1,mul_one] at this
   exact this.trans eM
  refine (close hF d1 fD (supp_fk sχ) d2 (pn_nn χ) (by positivity : 0 < g/2) d4 n1 K10 n2).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt δδ) (sqrt_nonneg _)) δδ) K20
 refine ⟨K2,K20,fun Ψ fΨ aΨ=>?_⟩
 have lim : ∀ Ψ : Cf (NF L) → ℂ,Fk L Ψ → Tendsto (fun B=>pn (cut B Ψ)) atTop (𝓝 (pn Ψ)) ∧
   Tendsto (fun B=>free L M ε (cut B Ψ)) atTop (𝓝 (free L M ε Ψ)) ∧
   Tendsto (fun B=>F (cut B Ψ) (cut B Ψ)) atTop (𝓝 (F Ψ Ψ)):=fun Ψ f=>by
  refine ⟨?_,?_,hF.lim f⟩
  ·rw [pn_I f]
   exact ((Complex.continuous_re.tendsto _).comp (sq_I.lim f)).congr fun B=>(pn_I (cut_fk B f)).symm
  ·rw [free_H f]
   exact ((Complex.continuous_re.tendsto _).comp ((sq_H M ε).lim f)).congr fun B=>(free_H (cut_fk B f)).symm
 obtain ⟨a1,a2,a3⟩:=lim Ψ fΨ
 obtain ⟨b1,b2,b3⟩:=lim _ fφ
 have a4:=a2.sub (a1.const_mul E0)
 have b4:=b2.sub (b1.const_mul E0)
 have rl : ∀ {p δ : Finset Z → ℝ} {p0 δ0 : ℝ},Tendsto p atTop (𝓝 p0) → Tendsto δ atTop (𝓝 δ0) →
   Tendsto (fun B=>R (p B) (δ B)) atTop (𝓝 (R p0 δ0)):=fun hp hd=>
  ((((continuous_sqrt.tendsto _).comp hp).mul ((continuous_sqrt.tendsto _).comp hd)).add hd).const_mul K2
 refine ⟨ge_of_tendsto a4 ?_,?_⟩
 ·filter_upwards [fin] with B ⟨c1,c2,c3⟩
  obtain ⟨D,hD⟩:=loc B c1 c2 c3
  exact (hD _ (cut_supp B Ψ) (cut_anti B aΨ)).1
 have pc : ∀ {p : Finset Z → ℝ} {p0 : ℝ},Tendsto p atTop (𝓝 p0) → Tendsto (fun B=>(p B : ℂ)) atTop (𝓝 (p0 : ℂ)):=
  fun h=>(Complex.continuous_ofReal.tendsto _).comp h
 have l:=(((pc b1).mul a3).sub ((pc a1).mul b3)).norm
 have r:=(b1.mul (rl a1 a4)).add (a1.mul (rl b1 b4))
 have z:=le_of_tendsto_of_tendsto l r (by
  filter_upwards [fin] with B ⟨c1,c2,c3⟩
  obtain ⟨D,hD⟩:=loc B c1 c2 c3
  have u:=(hD _ (cut_supp B Ψ) (cut_anti B aΨ)).2
  have w:=(hD _ (cut_supp B (Psi φ)) (cut_anti B aφ)).2
  set p:=pn (cut B Ψ)
  set p':=pn (cut B (Psi φ))
  have e : (p' : ℂ)*F (cut B Ψ) (cut B Ψ) - (p : ℂ)*F (cut B (Psi φ)) (cut B (Psi φ)) =
    (p' : ℂ)*(F (cut B Ψ) (cut B Ψ) - (p : ℂ)*F D D) - (p : ℂ)*(F (cut B (Psi φ)) (cut B (Psi φ)) - (p' : ℂ)*F D D):=by
   ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_of_nonneg (pn_nn _),norm_of_nonneg (pn_nn _)]
  exact add_le_add (mul_le_mul_of_nonneg_left u (pn_nn _)) (mul_le_mul_of_nonneg_left w (pn_nn _)))
 have r0 : R (pn (Psi φ)) (free L M ε (Psi φ) - E0*pn (Psi φ)) = 0:=by
  rw [psi_one hφ.1,mul_one,← hE0,sub_self]; simp [R]
 rw [r0,mul_zero,add_zero,psi_one hφ.1,one_mul,Complex.ofReal_one,one_mul] at z
 exact z

/-- **First order.** A quantity `free + lam · F` over normalised antisymmetric functions of finite kinetic energy: near
`lam = 0` it is bounded below, and its infimum is `E₀ + lam F(Ψ₀) + O(lam²)`. -/
theorem first_order (L0 : 0 < L) (M0 : 0 < M) : ∃ ε0 > 0,∀ ε,|ε| < ε0 → ∀ φ,Gd L M ε φ → ∀ {K : ℝ}
  {F : (Cf (NF L) → ℂ) → (Cf (NF L) → ℂ) → ℂ},Sq L K F → ∃ C ≥ 0,∃ l0 > 0,∀ lam : ℝ,|lam| < l0 →
   ∀ Ψ : Cf (NF L) → ℂ,Fk L Ψ → Anti Ψ → pn Ψ = 1 →
    free L M ε (Psi φ)+lam*(F (Psi φ) (Psi φ)).re - C*lam^2≤free L M ε Ψ+lam*(F Ψ Ψ).re:=by
 obtain ⟨ε0,e0,h⟩:=key L0 M0
 refine ⟨ε0,e0,fun ε hε φ hφ K F hF=>?_⟩
 obtain ⟨K2,K0,k⟩:=h ε hε φ hφ hF
 refine ⟨K2^2/2,by positivity,1/(2*(K2+1)),by positivity,fun lam hl Ψ f a n=>?_⟩
 obtain ⟨d0,d1⟩:=k Ψ f a
 rw [n,mul_one,Complex.ofReal_one,one_mul,sqrt_one,one_mul] at d1
 rw [n,mul_one] at d0
 set δ:=free L M ε Ψ - free L M ε (Psi φ) with hδ
 have d2:=(Complex.abs_re_le_norm _).trans d1
 rw [Complex.sub_re] at d2
 have l1 : |lam| * K2≤1/2:=by
  rw [lt_div_iff₀ (by positivity)] at hl; nlinarith [abs_nonneg lam]
 have s:=sq_sqrt d0
 have t : -(|lam| * (K2*(√δ+δ)))≤lam*((F Ψ Ψ).re - (F (Psi φ) (Psi φ)).re):=by
  refine le_trans (neg_le_neg ?_) (neg_abs_le _)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left d2 (abs_nonneg _)
 have q : |lam| * K2*δ≤1/2*δ:=mul_le_mul_of_nonneg_right l1 d0
 nlinarith [sq_nonneg (√δ - |lam| * K2),sq_abs lam]

/-- The form of the projection on `D`. -/
lemma sq_P {D : Cf N → ℂ} (hD : Fk L D) : Sq L (nk L D) fun Ψ Φ=>conj (Ip D Ψ)*Ip D Φ where
 k0:=nk_nn _
 addl Ψ Ψ' Φ a b c:=by rw [(sq_I (L:=L)).addr _ _ _ hD a b,map_add]; ring
 addr Φ Ψ Ψ' a b c:=by rw [(sq_I (L:=L)).addr _ _ _ hD b c]; ring
 mull c Ψ Φ:=by rw [(sq_I (L:=L)).mulr,map_mul]; ring
 mulr c Ψ Φ:=by rw [(sq_I (L:=L)).mulr]; ring
 bd Ψ Φ a b:=by
  rw [norm_mul,RCLike.norm_conj]
  refine (mul_le_mul (sq_I.bd _ _ hD a) (sq_I.bd _ _ hD b) (norm_nonneg _) (by positivity)).trans_eq ?_
  linear_combination (√(nk L Ψ)*√(nk L Φ))*mul_self_sqrt (nk_nn (L:=L) D)

/-- The lowest determinant is alone, up to a phase. -/
theorem unique (L0 : 0 < L) (M0 : 0 < M) : ∃ ε0 > 0,∀ ε,|ε| < ε0 → ∀ φ,Gd L M ε φ → ∀ Ψ : Cf (NF L) → ℂ,Fk L Ψ →
  Anti Ψ → pn Ψ = 1 → free L M ε (Psi φ)≤free L M ε Ψ ∧
   (free L M ε Ψ = free L M ε (Psi φ) → ∃ c : ℂ,‖c‖ = 1 ∧ ∀ x,Ψ x = c*Psi φ x):=by
 obtain ⟨ε0,e0,h⟩:=key L0 M0
 refine ⟨ε0,e0,fun ε hε φ hφ Ψ f a n=>?_⟩
 have fφ:=psi_fk hφ.1
 obtain ⟨K2,-,k⟩:=h ε hε φ hφ (sq_P fφ)
 obtain ⟨d0,d1⟩:=k Ψ f a
 rw [n,mul_one] at d0 d1
 refine ⟨by linarith,fun q=>?_⟩
 rw [q,sub_self,sqrt_zero,mul_zero,add_zero,mul_zero] at d1
 have d1:=sub_eq_zero.1 (norm_le_zero_iff.1 d1)
 have I1 : ∀ {Ψ : Cf (NF L) → ℂ},Fk L Ψ → pn Ψ = 1 → Ip Ψ Ψ = 1:=fun {Ψ} f n=>by
  have : Ip Ψ Ψ = ((pn Ψ : ℝ) : ℂ):=by
   unfold Ip G pn; rw [Complex.ofReal_tsum]
   exact tsum_congr fun x=>by rw [one_mul,id,Complex.conj_mul']; push_cast; rfl
  rw [this,n,Complex.ofReal_one]
 rw [I1 fφ (psi_one hφ.1),map_one,Complex.ofReal_one,one_mul,one_mul] at d1
 set c:=Ip (Psi φ) Ψ with hc
 have c1 : ‖c‖ = 1:=by
  have : ((‖c‖^2 : ℝ) : ℂ) = 1:=by rw [← d1,Complex.conj_mul']; push_cast; rfl
  have : ‖c‖^2 = 1:=by exact_mod_cast this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
 have sw : Ip Ψ (Psi φ) = conj c:=by
  rw [hc]; unfold Ip G; rw [Complex.conj_tsum]
  exact tsum_congr fun x=>by simp only [id,one_mul,map_mul,Complex.conj_conj]; ring
 have fc:=fφ.mul (-c)
 have z : Ip (fun x=>Ψ x+-c*Psi φ x) (fun x=>Ψ x+-c*Psi φ x) = 0:=by
  rw [(sq_I (L:=L)).addl _ _ _ f fc (f.add fc),(sq_I (L:=L)).addr _ _ _ f f fc,(sq_I (L:=L)).addr _ _ _ fc f fc,
   (sq_I (L:=L)).mull,(sq_I (L:=L)).mulr,(sq_I (L:=L)).mull,(sq_I (L:=L)).mulr,I1 f n,
   I1 fφ (psi_one hφ.1),sw,← hc,map_neg]
  linear_combination -d1
 have p0 : pn (fun x=>Ψ x+-c*Psi φ x) = 0:=by rw [pn_I (f.add fc),z,Complex.zero_re]
 refine ⟨c,c1,fun x=>?_⟩
 have:=((f.add fc).sq.hasSum_iff.2 p0)
 have:=(hasSum_zero_iff_of_nonneg fun x=>sq_nonneg _).1 this
 have:=congrFun this x
 have : Ψ x+-c*Psi φ x = 0:=by simpa using this
 linear_combination this
end R17.Z17D.Key
#print axioms R17.Z17D.Key.psi_energy
#print axioms R17.Z17D.Key.key
#print axioms R17.Z17D.Key.unique
#print axioms R17.Z17D.Key.first_order