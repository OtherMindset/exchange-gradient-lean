import LongTable.P_myb5ouut_63rmcb

/-!
Exchange gradient, E12C file 3 of 4 (supporting). The free response is Lindhard's function (`Pi0_eq`);
the kernel's local part and `81 μ = 12 - 72 K + o(1)` (`mu_of_K`); the infinite-volume limits of the box
sums of file 2 (`energy_limit`, `density_limit`).
-/
open intervalIntegral MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 800000
namespace R12.E12C.Grad
open R3.E3L

/-! ### The static response without interaction -/
open R11.E11.Final (P nsq n en up resp K Iloc)
variable {k m : ℝ}
/-- Static density response of the free gas (two spins), `k_F = 1`. -/
def Pi0 (k : ℝ) : ℝ:=2*∫ p : P,1/(2*π)^3*((n p - n (up k p))/(en p - en (up k p)))
/-- Lindhard's function. -/
def fL (k : ℝ) : ℝ:=1/2+(1 - k^2/4)/(2*k)*log ((2+k)/(2 - k))
lemma fL_eq (k0 : 0<k) (k1 : k≤1/2) : fL k = SmallK.f (k/2):=by
 unfold fL SmallK.f
 have h : (1+k/2)/(1 - k/2) = (2+k)/(2 - k):=by
  have : (2 - k) ≠ 0:=by linarith
  have : (1 - k/2) ≠ 0:=by linarith
  field_simp
 rw [h]; field_simp; ring
open R11.E11.Geo in
lemma J_val (k0 : 0<k) (k1 : k≤1/2) : ∫ q,J k q = 4*π*k*fL k:=by
 have R0 : ∀ x,0≤R5.E5L.Sum.R k x:=fun x=>sqrt_nonneg _
 have Rc : Continuous (R5.E5L.Sum.R k):=by unfold R5.E5L.Sum.R; fun_prop
 rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (J_nonneg k0)) (J_meas k).aestronglyMeasurable]
 have l:=lune k0 k1 (H:=fun _=>1) measurable_const
 simp only [mul_one] at l
 have e : (fun q=>ENNReal.ofReal (J k q)) = fun q=>ENNReal.ofReal (fk k q/q.2):=rfl
 rw [e,l]
 have i : ∀ x,(∫⁻ _ in Ioo (x - R5.E5L.Sum.R k x) (x+R5.E5L.Sum.R k x),∫⁻ _ in Ioo (-π) π,(1 : ℝ≥0∞)) = ENNReal.ofReal (4*π*R5.E5L.Sum.R k x):=by
  intro x
  rw [setLIntegral_const,setLIntegral_const,one_mul,Real.volume_Ioo,Real.volume_Ioo,←ENNReal.ofReal_mul (by linarith [pi_pos])]
  congr 1; ring
 simp_rw [i]
 have g : Continuous fun x=>4*π*R5.E5L.Sum.R k x:=by fun_prop
 rw [←ofReal_integral_eq_lintegral_ofReal ((g.integrableOn_Icc (a:=-(k/2)) (b:=k/2)).mono_set Ioo_subset_Icc_self) (ae_of_all _ fun x=>mul_nonneg (by positivity) (R0 x)),ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun x=>mul_nonneg (by positivity) (R0 x)),←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_const_mul,R5.E5L.Sum.int_R k0 k1,fL_eq k0 k1]
 ring
/-- **The free response is Lindhard's function.** -/
theorem Pi0_eq (k0 : 0<k) (k1 : k≤1/2) : Pi0 k = -(fL k/π^2):=by
 unfold Pi0
 rw [←integral_add_right_eq_self _ (((0:ℝ),(0:ℝ)),-(k/2))]
 have e : ∀ q : P,1/(2*π)^3*((n (q+((0,0),-(k/2))) - n (up k (q+((0,0),-(k/2)))))/(en (q+((0,0),-(k/2))) - en (up k (q+((0,0),-(k/2)))))) = -(1/((2*π)^3*k))*R11.E11.Geo.J k q:=by
  intro q
  have d : en (q+((0,0),-(k/2))) - en (up k (q+((0,0),-(k/2)))) = -(k*q.2):=by
   simp only [en,nsq,up,Prod.fst_add,Prod.snd_add]; ring
  have f : n (q+((0,0),-(k/2))) - n (up k (q+((0,0),-(k/2)))) = R11.E11.Geo.fk k q:=by
   unfold R11.E11.Geo.fk R11.E11.Geo.occ n nsq up
   simp only [Prod.fst_add,Prod.snd_add,add_zero]
   rw [show q.2 + -(k/2)+k = q.2+k/2 by ring,←sub_eq_add_neg]
  rw [d,f]; unfold R11.E11.Geo.J
  rw [div_neg,←div_div,one_div_mul_eq_div]
  simp only [div_eq_mul_inv,mul_inv]; ring
 simp_rw [e]
 rw [MeasureTheory.integral_const_mul,J_val k0 k1]
 have:=pi_pos
 field_simp; ring

/-! ### The exchange kernel and the coefficient -/
/-- The exchange kernel `Π₁/Π₀²`, `Π₁ = resp/π³`. -/
def Kx (k m : ℝ) : ℝ:=resp k m/π^3/Pi0 k^2
lemma f_tend : Tendsto (fun k=>(fL k - 1)/k^2) (𝓝[>] 0) (𝓝 (-(1/12))):=by
 refine SmallK.f_lim.congr' ?_
 filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with k hk
 rw [fL_eq hk.1 hk.2.le]
lemma sq0 : Tendsto (fun k : ℝ=>k^2) (𝓝[>] 0) (𝓝 0):=by
 have:=((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0 : ℝ)))
 simpa using this
lemma f_one : Tendsto fL (𝓝[>] 0) (𝓝 1):=by
 have:=(f_tend.mul sq0).add_const 1
 rw [mul_zero,zero_add] at this
 refine this.congr' ?_
 filter_upwards [self_mem_nhdsWithin] with k (k0 : 0<k)
 field_simp; ring
lemma Kx_eq (k0 : 0<k) (k1 : k≤1/2) (m : ℝ) : Kx k m = π*(resp k m/fL k^2):=by
 unfold Kx; rw [Pi0_eq k0 k1]
 have:=pi_pos
 rw [neg_sq,div_pow,div_div_eq_mul_div]
 field_simp
/-- **The local part**: the `k → 0` limit of the exchange kernel at fixed screening. -/
theorem kernel_local {m : ℝ} (m0 : 0<m) (m1 : m<1) : Tendsto (fun k=>Kx k m) (𝓝[>] 0) (𝓝 (π*Iloc m)):=by
 have:=((R11.E11.Final.local_term m0 m1).div (f_one.pow 2) (by norm_num)).const_mul π
 rw [one_pow,div_one] at this
 refine this.congr' ?_
 filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with k hk
 exact (Kx_eq hk.1 hk.2.le m).symm

/-! ### From `K` to the coefficient -/
abbrev O : Filter (ℝ × ℝ):=𝓝[Ioi 0 ×ˢ Ioi 0] (0,0)
lemma O_prod : O = 𝓝[>] (0:ℝ) ×ˢ 𝓝[>] (0:ℝ):=nhdsWithin_prod_eq _ _ _ _
lemma O_fst : Tendsto (fun p : ℝ × ℝ=>p.1) O (𝓝[>] 0):=by rw [O_prod]; exact tendsto_fst
lemma O_snd : Tendsto (fun p : ℝ × ℝ=>p.2) O (𝓝[>] 0):=by rw [O_prod]; exact tendsto_snd
lemma K_F : Tendsto (fun p : ℝ × ℝ=>K p.1 p.2 - Ray.F (p.1/p.2)) O (𝓝 0):=by
 set C : ℝ:=6*(12+10*31)
 have h : Ray.Close (fun k m=>if k<1/2 then K k m else Ray.F (k/m)) C:=by
  intro k hk m hm r
  by_cases k1 : k<1/2
  · have e:=R4.E4L.Response.error_bound (T:=R5.E5L.Sum.T) (B:=31) (by norm_num) (fun k hk=>R5.E5L.Red.phys_of_inner_first hk.1 hk.2.le (R6.E6.Inner.inner hk.1 hk.2.le) (R6.E6LA.Third.first hk.1 hk.2.le)) ⟨hk.1,k1⟩ hm.1 r
    have o : R4.E4L.Setup.K R5.E5L.Sum.T k m = K k m:=by
     rw [R11.E11.Final.K_old hk.1 k1.le hm.1]
     exact (congrFun (congrFun R6.E6LB.Final.K_eq k) m).symm
    rw [o] at e
    simpa only [ite_eq_left k1] using e
  · simp only [ite_eq_right k1,sub_self,abs_zero]
    have r0 : 0<k^2+m^2:=by have:=hk.1; positivity
    have : 0≤log (1/(k^2+m^2)):=log_nonneg (by rw [le_div_iff₀ r0]; linarith)
    positivity
 refine (Ray.diff_tendsto h).congr' ?_
 filter_upwards [O_fst (Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num))] with p hp
 have hp : 0<p.1 ∧ p.1<1/2:=hp
 simp only [ite_eq_left hp.2]
lemma Iloc_lim : Tendsto Iloc (𝓝[>] 0) (𝓝 (-1)):=by
 have c : Continuous fun m : ℝ=>-1+1/4*(m^2*log (m^2+4) - m^2*log (m^2)):=by
  have a : Continuous fun m : ℝ=>log (m^2+4):=Continuous.log (by fun_prop) fun m=>by positivity
  have b : Continuous fun m : ℝ=>m^2*log (m^2):=continuous_mul_log.comp (continuous_pow 2)
  fun_prop
 have t:=(c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 norm_num at t
 refine t.congr' ?_
 filter_upwards [self_mem_nhdsWithin] with m (m0 : 0<m)
 unfold Iloc
 have m2 : 0<m^2:=by positivity
 rw [show 1+4/m^2 = (m^2+4)/m^2 by field_simp,log_div (by positivity) m2.ne']
 norm_num
 ring
lemma mu_of_K : Tendsto (fun p : ℝ × ℝ=>81*(-(8/(9*π))*((Kx p.1 p.2 - π*Iloc p.2)/p.1^2)) - (12 - 72*K p.1 p.2)) O (𝓝 0):=by
 have f1:=f_one.comp O_fst
 have f2:=f_tend.comp O_fst
 have i:=Iloc_lim.comp O_snd
 have g : Tendsto (fun p : ℝ × ℝ=>(1/fL p.1^2 - 1)/p.1^2) O (𝓝 (1/6)):=by
  have:=((f2.mul (f1.add_const 1)).neg).div (f1.pow 2) (by norm_num)
  norm_num at this
  refine this.congr' ?_
  filter_upwards [f1.eventually_const_lt (show (1/2 : ℝ)<1 by norm_num),O_fst self_mem_nhdsWithin] with p hp k0
  have k0 : 0<p.1:=k0
  have hp : 1/2<fL p.1:=hp
  have : fL p.1 ≠ 0:=by linarith
  simp only [Pi.div_apply]
  field_simp; ring
 have z : Tendsto (fun p : ℝ × ℝ=>K p.1 p.2*(1/fL p.1^2 - 1)) O (𝓝 0):=by
  have a : Tendsto (fun p : ℝ × ℝ=>1/fL p.1^2 - 1) O (𝓝 0):=by
   have:=((tendsto_const_nhds (x:=(1:ℝ))).div (f1.pow 2) (by norm_num)).sub_const 1
   norm_num at this
   simpa using this
  have b : ∀ᶠ p : ℝ × ℝ in O,‖K p.1 p.2‖≤2:=by
   have e:=K_F.eventually (Metric.ball_mem_nhds (0:ℝ) one_pos)
   filter_upwards [e,O_fst self_mem_nhdsWithin,O_snd self_mem_nhdsWithin] with p h k0 m0
   have k0 : 0<p.1:=k0
   have m0 : 0<p.2:=m0
   have h : |K p.1 p.2 - Ray.F (p.1/p.2)| < 1:=by simpa [Real.dist_eq] using h
   have F:=Ray.F_bounds (div_pos k0 m0).le
   have:=abs_lt.1 h
   rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [F.1,F.2]
  exact Filter.Tendsto.zero_mul_isBoundedUnder_le a (isBoundedUnder_of_eventually_le b) |>.congr fun p=>mul_comm _ _
 have all:=((z.add (i.mul g)).const_mul (-72)).sub_const 12
 norm_num at all
 refine all.congr' ?_
 filter_upwards [O_fst (Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num))] with p hp
 have hp : 0<p.1 ∧ p.1<1/2:=hp
 have k0:=hp.1
 rw [Kx_eq k0 hp.2.le]
 have r : resp p.1 p.2 = Iloc p.2+K p.1 p.2*p.1^2:=by unfold K; field_simp; ring
 rw [r]
 have:=pi_pos
 generalize fL p.1 = f
 simp only [div_eq_mul_inv]
 have k2 : p.1^2*(p.1^2)⁻¹ = 1:=mul_inv_cancel₀ (by positivity)
 have pp : π*π⁻¹ = 1:=mul_inv_cancel₀ this.ne'
 rw [mul_inv]
 linear_combination (72*K p.1 p.2*(f^2)⁻¹)*k2+(72*((Iloc p.2+K p.1 p.2*p.1^2)*(f^2)⁻¹ - Iloc p.2)*(p.1^2)⁻¹)*pp
end R12.E12C.Grad
namespace R12.E12C.Limit
open R11.E11.Final (P nsq n en up v Ig resp fJ Ig_shift)
open R11.E11.Geo (occ fk J J_meas J_int J_nonneg fk_meas Fk vv vv_bd vv_meas dist2 dist2_nonneg E1 E2 E1_int E2_int E2_val first)
open R12.E12C.Box (Z pt sh Big)
variable {k m : ℝ} {j : ℕ}
/-- Side of the box in which `k` is the `j`-th wave number along the axis. -/
def sd (k : ℝ) (j : ℕ) : ℝ:=2*π*j/k
lemma sd_dl (k0 : 0<k) (j0 : 0<j) : 2*π/sd k j = dl k j ∧ 2*π*((j : ℤ) : ℝ)/sd k j = k ∧ 1/sd k j^3 = dl k j^3/(2*π)^3:=by
 have : (0:ℝ)<j:=Nat.cast_pos.2 j0
 have p:=pi_pos
 unfold sd dl
 refine ⟨?_,?_,?_⟩
 · field_simp
 · push_cast; field_simp
 · field_simp
lemma pt_qz (k0 : 0<k) (j0 : 0<j) (a : Z) : pt (sd k j) a = qz k j a+((0,0),-(k/2)):=by
 unfold pt qz; rw [(sd_dl k0 j0).1]; ext <;> simp
lemma mem_of_fk (k0 : 0<k) (j0 : 0<j) {B : Finset Z} (hB : Big B (sd k j) j) {a : Z} (h : fk k (qz k j a) ≠ 0) : a ∈ B:=by
 have e : fk k (qz k j a) = n (pt (sd k j) a) - n (pt (sd k j) (a+sh j)):=by
  rw [←R12.E12C.Box.pt_up,(sd_dl k0 j0).2.1,pt_qz k0 j0]
  unfold fk occ n nsq up
  simp only [Prod.fst_add,Prod.snd_add,add_zero]
  rw [show (qz k j a).2 + -(k/2)+k = (qz k j a).2+k/2 by ring,←sub_eq_add_neg]
 rw [e] at h
 by_cases x : nsq (pt (sd k j) a)<1
 · exact (hB a x).1
 by_cases y : nsq (pt (sd k j) (a+sh j))<1
 · have:=(hB _ y).2.2; rwa [add_sub_cancel_right] at this
 · exact absurd (by simp [n,x,y]) h
lemma J_ne {k : ℝ} {q : P} (h : J k q ≠ 0) : fk k q ≠ 0:=by
 intro z; apply h; unfold J; rw [z,zero_div]
lemma mJ (k0 : 0<k) (j0 : 0<j) {B : Finset Z} (hB : Big B (sd k j) j) {a : Z} {x : ℝ} (h : J k (qz k j a)*x ≠ 0) : a ∈ B:=mem_of_fk k0 j0 hB (J_ne (left_ne_zero_of_mul h))
/-- Lattice potentials. -/
def Gj (k m : ℝ) (j : ℕ) (q : P) : ℝ:=∫ y,J k (Qr k j y)*((Qr k j y).2*vv m q (Qr k j y))
def Hj (k m : ℝ) (j : ℕ) (q : P) : ℝ:=∫ y,J k (Qr k j y)*vv m q (Qr k j y)
lemma box_int (k0 : 0<k) (j0 : 0<j) {B : Finset Z} (hB : Big B (sd k j) j) : 2*∑ p ∈ B,∑ p' ∈ B,(1/sd k j^3)^2*(Ig (2*π*((j : ℤ) : ℝ)/sd k j) m 0 (pt (sd k j) p) (pt (sd k j) p')).re = 8*π/(k^2*(2*π)^6)*∫ x,J k (Qr k j x)*(Gj k m j (Qr k j x)/(Qr k j x).2 - Hj k m j (Qr k j x)):=by
 have g : ∀ q,Gj k m j q = dl k j^3*∑ b ∈ B,J k (qz k j b)*((qz k j b).2*vv m q (qz k j b)):=fun q=>sum_int k0 j0 B (fun b=>J k (qz k j b)*((qz k j b).2*vv m q (qz k j b))) fun _=>mJ k0 j0 hB
 have h : ∀ q,Hj k m j q = dl k j^3*∑ b ∈ B,J k (qz k j b)*vv m q (qz k j b):=fun q=>sum_int k0 j0 B (fun b=>J k (qz k j b)*vv m q (qz k j b)) fun _=>mJ k0 j0 hB
 have o : ∫ x,J k (Qr k j x)*(Gj k m j (Qr k j x)/(Qr k j x).2 - Hj k m j (Qr k j x)) = _:=sum_int k0 j0 B (fun a=>J k (qz k j a)*(Gj k m j (qz k j a)/(qz k j a).2 - Hj k m j (qz k j a))) fun _=>mJ k0 j0 hB
 rw [o,(sd_dl k0 j0).2.2,(sd_dl k0 j0).2.1]
 simp only [Finset.mul_sum]
 refine Finset.sum_congr rfl fun a _=>?_
 rw [g,h]
 simp only [Finset.mul_sum,Finset.sum_div,←Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl fun b _=>?_
 rw [pt_qz k0 j0,pt_qz k0 j0,Ig_shift]
 have r : 4*(π : ℂ)*(((fk k (qz k j a)*(fk k (qz k j b)*vv m (qz k j a) (qz k j b)) : ℝ) : ℂ)/(0 - k*(qz k j a).2)*(1/(0 - k*(qz k j a).2) - 1/(0 - k*(qz k j b).2))) = ((4*π*(fk k (qz k j a)*(fk k (qz k j b)*vv m (qz k j a) (qz k j b))/(0 - k*(qz k j a).2)*(1/(0 - k*(qz k j a).2) - 1/(0 - k*(qz k j b).2))) : ℝ) : ℂ):=by
  push_cast; rfl
 rw [r,Complex.ofReal_re,←mul_assoc (J k (qz k j b)),←fJ]
 unfold J
 have p : (2*π)^6 = (2*π)^3*(2*π)^3:=by ring
 rw [p]
 simp only [zero_sub,div_eq_mul_inv,one_mul,inv_neg,mul_inv]
 ring

/-! ### Uniform bounds -/
lemma dom_le (k0 : 0<k) (k1 : k≤1/2) (j0 : 0<j) {C : ℝ} {K : P → ℝ} (h : ∀ y,J k (Qr k j y) ≠ 0 → |K y| ≤ C) : |∫ y,J k (Qr k j y)*K y| ≤ (∫ y,DD k y) * |C|:=by
 rw [←MeasureTheory.integral_mul_const,←Real.norm_eq_abs]
 refine norm_integral_le_of_norm_le ((DD_int k).mul_const _) ?_
 filter_upwards [J_dom k0 k1] with x hx
 rw [Real.norm_eq_abs,abs_mul]
 by_cases z : J k (Qr k j x) = 0
 · rw [z,abs_zero,zero_mul]
   exact mul_nonneg ((abs_nonneg _).trans (hx j j0)) (abs_nonneg _)
 · exact mul_le_mul (hx j j0) ((h x z).trans (le_abs_self C)) (abs_nonneg _) ((abs_nonneg _).trans (hx j j0))
lemma vv_abs {m : ℝ} (m0 : 0<m) (q q' : P) : |vv m q q'| ≤ 1/m^2:=by
 rw [abs_of_nonneg (vv_bd m0 _ _).1]; exact (vv_bd m0 _ _).2
/-- Reflection in the plane midway. -/
def Rf (q : P) : P:=(q.1,-q.2)
def rf (j : ℕ) (a : Z) : Z:=(a.1,a.2.1,-a.2.2 - j)
lemma rf_qz (k0 : 0<k) (j0 : 0<j) (a : Z) : qz k j (rf j a) = Rf (qz k j a):=by
 have : (j:ℝ) ≠ 0:=by positivity
 unfold qz rf Rf dl; ext <;> simp
 field_simp; ring
lemma J_Rf (k : ℝ) (q : P) : J k (Rf q) = J k q:=by
 unfold J fk occ Rf
 simp only
 rw [show (-q.2 - k/2)^2 = (q.2+k/2)^2 by ring,show (-q.2+k/2)^2 = (q.2 - k/2)^2 by ring,div_neg,←neg_div,neg_sub]
lemma vv_refl {m : ℝ} (m0 : 0<m) (q q' : P) : |vv m q q' - vv m q (Rf q')| ≤ 4/m^4*(|q.2| * |q'.2|):=by
 have m2 : 0<m^2:=by positivity
 have a:=dist2_nonneg q' q
 have b:=dist2_nonneg (Rf q') q
 have e : vv m q q' - vv m q (Rf q') = 4*(q.2*q'.2)*(vv m q q'*vv m q (Rf q')):=by
  have d : dist2 (Rf q') q = dist2 q' q+4*(q.2*q'.2):=by unfold dist2 Rf; ring
  have al : ∀ A B : ℝ,0<A → 0<B → 1/A - 1/B = (B - A)*(1/A*(1/B)):=by
   intro A B a b; field_simp
  unfold vv
  rw [al _ _ (by positivity) (by positivity),d]; ring
 rw [e,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
 have:=mul_le_mul (vv_abs m0 q q') (vv_abs m0 q (Rf q')) (abs_nonneg _) (by positivity)
 calc _≤4*(|q.2| * |q'.2|)*(1/m^2*(1/m^2)):=mul_le_mul_of_nonneg_left this (by positivity)
     _ = _:=by field_simp
lemma G_bd (k0 : 0<k) (k1 : k≤1/2) (m0 : 0<m) (j0 : 0<j) {B : Finset Z} (hB : Big B (sd k j) j) (q : P) : |Gj k m j q/q.2| ≤ (∫ y,DD k y)*(25/4/m^4):=by
 have D0 : 0≤∫ y,DD k y:=MeasureTheory.integral_nonneg fun x=>by
  unfold DD; exact mul_nonneg (by norm_num) (mul_nonneg (ps_nonneg _ _) (ps_nonneg _ _))
 have g : Gj k m j q = dl k j^3*∑ b ∈ B,J k (qz k j b)*((qz k j b).2*vv m q (qz k j b)):=sum_int k0 j0 B (fun b=>J k (qz k j b)*((qz k j b).2*vv m q (qz k j b))) fun _=>mJ k0 j0 hB
 have inv : ∀ a,rf j (rf j a) = a:=by intro a; unfold rf; ext <;> simp
 have mm : ∀ a,J k (qz k j a) ≠ 0 → rf j a ∈ B:=fun a h=>mem_of_fk k0 j0 hB (J_ne (by rwa [rf_qz k0 j0,J_Rf]))
 have r : ∑ b ∈ B,J k (qz k j b)*((qz k j b).2*vv m q (qz k j b)) = ∑ b ∈ B,-(J k (qz k j b)*((qz k j b).2*vv m q (Rf (qz k j b)))):=by
  refine Finset.sum_bij_ne_zero (fun a _ _=>rf j a) (fun a _ h=>mm a (left_ne_zero_of_mul h)) (fun a _ _ b _ _ h=>by rw [←inv a,h,inv]) (fun b hb h=>?_) (fun a _ _=>?_)
  · have h':=left_ne_zero_of_mul (neg_ne_zero.1 h)
    refine ⟨rf j b,mm b h',?_,inv b⟩
    rw [rf_qz k0 j0,J_Rf]
    intro z; apply h
    have : (Rf (qz k j b)).2 = -(qz k j b).2:=rfl
    rw [this] at z; linarith
  · rw [rf_qz k0 j0,J_Rf]
    have : Rf (Rf (qz k j a)) = qz k j a:=by unfold Rf; simp
    rw [this]; unfold Rf; ring
 have t : 2*Gj k m j q = ∫ y,J k (Qr k j y)*((Qr k j y).2*(vv m q (Qr k j y) - vv m q (Rf (Qr k j y)))):=by
  have s:=sum_int k0 j0 B (fun b=>J k (qz k j b)*((qz k j b).2*(vv m q (qz k j b) - vv m q (Rf (qz k j b))))) fun _=>mJ k0 j0 hB
  refine Eq.trans ?_ s.symm
  rw [g,two_mul,←mul_add]
  congr 1
  nth_rewrite 2 [r]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _=>by ring
 have b:=dom_le k0 k1 j0 (C:=25/4/m^4 * |q.2|) (K:=fun y=>(Qr k j y).2*(vv m q (Qr k j y) - vv m q (Rf (Qr k j y)))) fun y hy=>by
  have h:=(supp k0 k1 (J_ne hy)).2.2.1
  rw [abs_mul]
  calc _ ≤ |(Qr k j y).2| * (4/m^4*(|q.2| * |(Qr k j y).2|)):=mul_le_mul_of_nonneg_left (vv_refl m0 _ _) (abs_nonneg _)
      _ = 4/m^4 * |q.2| * (|(Qr k j y).2| * |(Qr k j y).2|):=by ring
      _≤4/m^4 * |q.2| * (5/4*(5/4)):=by gcongr
      _ = _:=by ring
 rw [←t,abs_mul,abs_of_pos two_pos,abs_of_nonneg (by positivity : 0≤25/4/m^4 * |q.2|)] at b
 by_cases z : q.2 = 0
 · rw [z,div_zero,abs_zero]; positivity
 rw [abs_div,div_le_iff₀ (abs_pos.2 z)]
 have : 0≤(∫ y,DD k y)*(25/4/m^4 * |q.2|):=by positivity
 linarith
lemma vv_cont {m : ℝ} (m0 : 0<m) : Continuous fun w : P × P=>vv m w.1 w.2:=by
 unfold vv dist2
 exact continuous_const.div (by fun_prop) fun w=>by positivity

/-! ### The infinite-volume limit -/
lemma resp_val (k0 : 0<k) (k1 : k≤1/2) (m0 : 0<m) : (∫ q,E1 k m q) - ∫ r,E2 k m r ∂(volume.prod volume) = 8*π^2*k^2*resp k m:=by
 have f1 : ∫ q,E1 k m q = _:=first k0 k1 m0
 have ib : IntervalIntegrable (fun y=>R5.E5L.Sum.TB k (√y)/(y+m^2)) volume 0 ((2+k)^2):=R11.E11.Geo.wt m0 (R11.E11.Final.TB_m k0) fun y _=>R5.E5L.Red.TB_abs k0
 have ia : IntervalIntegrable (fun y=>R5.E5L.Sum.TA k (√y)/(y+m^2)) volume 0 ((2+k)^2):=by
  have h:=R6.E6LB.Final.I_integrable k0 k1 m0
  rw [R6.E6LB.Final.T_eq] at h
  refine (h.sub ib).congr fun y _=>?_
  simp only [R5.E5L.Sum.T]; ring
 have s : resp k m = (∫ y in (0:ℝ)..(2+k)^2,R5.E5L.Sum.TA k (√y)/(y+m^2))+∫ y in (0:ℝ)..(2+k)^2,R5.E5L.Sum.TB k (√y)/(y+m^2):=by
  rw [R11.E11.Final.response_eq k0 k1 m0,R11.E11.Final.T_eq,←intervalIntegral.integral_add ia ib]
  exact intervalIntegral.integral_congr fun y _=>by simp only [R5.E5L.Sum.T]; ring
 rw [f1,E2_val k0 k1 m0,s]; ring
lemma md (k : ℝ) (g : P → ℝ) (j : ℕ) : Measurable fun x=>g (Qr k j x):=(Measurable.of_discrete (f:=fun a=>g (qz k j a))).comp (rr_meas k j)
lemma vl (k0 : 0<k) (m0 : 0<m) (x y : P) : Tendsto (fun j=>vv m (Qr k j x) (Qr k j y)) atTop (𝓝 (vv m x y)):=by
 have h : Tendsto (fun j=>(Qr k j x,Qr k j y)) atTop (𝓝 (x,y)):=(Qr_lim k0 x).prodMk_nhds (Qr_lim k0 y)
 have c : Tendsto (fun w : P × P=>vv m w.1 w.2) (𝓝 (x,y)) (𝓝 (vv m x y)):=(vv_cont m0).tendsto (x,y)
 exact Tendsto.comp (g:=fun w : P × P=>vv m w.1 w.2) (f:=fun j=>(Qr k j x,Qr k j y)) c h
lemma gl (k0 : 0<k) (k1 : k≤1/2) (m0 : 0<m) (x : P) : Tendsto (fun j=>Gj k m j (Qr k j x)) atTop (𝓝 (Fk k m x)):=by
 have h:=dct (C:=5/4*(1/m^2)) k0 k1 (K:=fun j y=>(Qr k j y).2*vv m (Qr k j x) (Qr k j y)) (K':=fun y=>y.2*vv m x y) (fun j=>md k (fun q=>q.2*vv m (Qr k j x) q) j) (fun j _ y hy=>by
  rw [abs_mul]
  exact mul_le_mul (supp k0 k1 (J_ne hy)).2.2.1 (vv_abs m0 _ _) (abs_nonneg _) (by norm_num)) (ae_of_all _ fun y=>((continuous_snd.tendsto y).comp (Qr_lim k0 y)).mul (vl k0 m0 x y))
 have e : ∫ y,J k y*(y.2*vv m x y) = Fk k m x:=by
  unfold Fk
  refine integral_congr_ae (ae_of_all _ fun y=>?_)
  show J k y*(y.2*vv m x y) = fk k y*vv m x y
  rw [fJ y]; ring
 rw [e] at h; exact h
lemma hl (k0 : 0<k) (k1 : k≤1/2) (m0 : 0<m) (x : P) : Tendsto (fun j=>Hj k m j (Qr k j x)) atTop (𝓝 (∫ y,J k y*vv m x y)):=dct (C:=1/m^2) k0 k1 (K:=fun j y=>vv m (Qr k j x) (Qr k j y)) (K':=fun y=>vv m x y) (fun j=>md k (fun q=>vv m (Qr k j x) q) j) (fun _ _ _ _=>vv_abs m0 _ _) (ae_of_all _ fun y=>vl k0 m0 x y)
lemma out_val (k0 : 0<k) (k1 : k≤1/2) (m0 : 0<m) : ∫ x,J k x*(Fk k m x/x.2 - ∫ y,J k y*vv m x y) = 8*π^2*k^2*resp k m:=by
 have e2:=E2_int k0 k1 m0
 have s : ∀ x,J k x*(Fk k m x/x.2 - ∫ y,J k y*vv m x y) = E1 k m x - ∫ y,E2 k m (x,y):=by
  intro x
  rw [mul_sub,←MeasureTheory.integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y=>?_)
  show J k x*(J k y*vv m x y) = J k x*J k y*vv m x y
  ring
 rw [integral_congr_ae (ae_of_all _ s),MeasureTheory.integral_sub (E1_int k0 k1 m0) e2.integral_prod_left,←integral_prod _ e2]
 exact resp_val k0 k1 m0
/-- **Infinite volume, energy.** -/
theorem energy_limit (k0 : 0<k) (k1 : k≤1/2) (m0 : 0<m) {B : ℕ → Finset Z} (hB : ∀ j,0<j → Big (B j) (sd k j) j) : Tendsto (fun j=>2*∑ p ∈ B j,∑ p' ∈ B j,(1/sd k j^3)^2*(Ig (2*π*((j : ℤ) : ℝ)/sd k j) m 0 (pt (sd k j) p) (pt (sd k j) p')).re) atTop (𝓝 (resp k m/π^3)):=by
 have o:=dct (C:=(∫ y,DD k y)*(25/4/m^4)+(∫ y,DD k y) * |1/m^2|) k0 k1 (K:=fun j x=>Gj k m j (Qr k j x)/(Qr k j x).2 - Hj k m j (Qr k j x)) (K':=fun x=>Fk k m x/x.2 - ∫ y,J k y*vv m x y) (fun j=>md k (fun q=>Gj k m j q/q.2 - Hj k m j q) j) (fun j j0 x _=>by
  have a:=abs_le.1 (G_bd k0 k1 m0 j0 (hB j j0) (Qr k j x))
  have b : |Hj k m j (Qr k j x)| ≤ _:=dom_le k0 k1 j0 fun y _=>vv_abs m0 (Qr k j x) (Qr k j y)
  have b:=abs_le.1 b
  exact abs_le.2 ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩) (by
  filter_upwards [J_lim k0] with x hx
  exact ((gl k0 k1 m0 x).div ((continuous_snd.tendsto x).comp (Qr_lim k0 x)) hx.1).sub (hl k0 k1 m0 x))
 rw [out_val k0 k1 m0] at o
 have f:=o.const_mul (8*π/(k^2*(2*π)^6))
 have p:=pi_pos
 rw [show 8*π/(k^2*(2*π)^6)*(8*π^2*k^2*resp k m) = resp k m/π^3 by
  field_simp; ring] at f
 refine f.congr' ?_
 filter_upwards [eventually_gt_atTop 0] with j j0
 exact (box_int k0 j0 (hB j j0)).symm
/-- **Infinite volume, density.** -/
theorem density_limit (k0 : 0<k) (k1 : k≤1/2) {B : ℕ → Finset Z} (hB : ∀ j,0<j → Big (B j) (sd k j) j) : Tendsto (fun j=>2*∑ p ∈ B j,1/sd k j^3*((n (pt (sd k j) p) - n (up (2*π*((j : ℤ) : ℝ)/sd k j) (pt (sd k j) p)))/(en (pt (sd k j) p) - en (up (2*π*((j : ℤ) : ℝ)/sd k j) (pt (sd k j) p))))) atTop (𝓝 (Grad.Pi0 k)):=by
 have o:=dct (C:=1) k0 k1 (K:=fun _ _=>1) (K':=fun _=>1) (fun _=>measurable_const) (fun _ _ _ _=>by norm_num) (ae_of_all _ fun _=>tendsto_const_nhds)
 simp only [mul_one] at o
 have p:=pi_pos
 have f:=o.const_mul (-(2/((2*π)^3*k)))
 rw [Grad.J_val k0 k1,show -(2/((2*π)^3*k))*(4*π*k*Grad.fL k) = Grad.Pi0 k by
  rw [Grad.Pi0_eq k0 k1]; field_simp; ring] at f
 refine f.congr' ?_
 filter_upwards [eventually_gt_atTop 0] with j j0
 have s : ∫ x,J k (Qr k j x) = _:=sum_int k0 j0 (B j) (fun a=>J k (qz k j a)) fun a h=>mem_of_fk k0 j0 (hB j j0) (J_ne h)
 rw [s,(sd_dl k0 j0).2.2,(sd_dl k0 j0).2.1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun a _=>?_
 rw [pt_qz k0 j0]
 set q:=qz k j a
 have d : en (q+((0,0),-(k/2))) - en (up k (q+((0,0),-(k/2)))) = -(k*q.2):=by
  simp only [en,nsq,up,Prod.fst_add,Prod.snd_add]; ring
 have f : n (q+((0,0),-(k/2))) - n (up k (q+((0,0),-(k/2)))) = fk k q:=by
  unfold fk occ n nsq up
  simp only [Prod.fst_add,Prod.snd_add,add_zero]
  rw [show q.2 + -(k/2)+k = q.2+k/2 by ring,←sub_eq_add_neg]
 rw [d,f]; unfold J
 simp only [div_eq_mul_inv,mul_inv,inv_neg]; ring
end R12.E12C.Limit
#print axioms R12.E12C.Grad.Pi0_eq
#print axioms R12.E12C.Limit.energy_limit
#print axioms R12.E12C.Limit.density_limit