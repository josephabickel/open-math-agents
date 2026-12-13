import OMAReductions.R_arxiv_2606_04014_R1
import Mathlib

-- Step arxiv-2606.04014.R1.H1: Plane curve case (n = 2) of the F-pure threshold bound
-- Credit: @josephabickel
-- Proof following Y. Svoray, "A lower bound on the F-pure threshold of isolated singularities",
-- arXiv:2606.04014, Section 5 (Theorem 5.1, Lemmas 5.2–5.4 & 5.6, Propositions 5.5 & 5.7,
-- together with Section 2 and Section 4).

namespace SvorayPlaneCurve

open OMA.S_arxiv_2606_04014 OMA.R_arxiv_2606_04014_R1
open OMA.S_arxiv_2606_04014 renaming variablePowerIdeal->U0,fPureThreshold->U1,MilnorAlgebra->U2,jacobian->U3
open AlgEquiv renaming symm_apply_apply->z0L
open AlgHom renaming toLinearMap_apply->yq,comp_apply->z0J
open CharP renaming cast_eq_zero_iff->zO,cast_eq_zero->Yw
open Derivation renaming leibniz_pow->Ze,leibniz->ZB
open ENat renaming coe_toNat->Z9,natCast_toNat->z07
open Fin renaming prod_univ_two->zL,ext->Z3,prod_univ_eq_prod_range->Y3,prod_univ_one->Yv,sum_univ_eq_sum_range->z0r
open Finset renaming mem_filter->zc,sum_eq_zero->zl,mem_univ->zo,sum_congr->zp,sum_eq_single->zz,range->zT,mem_range->zV,prod_congr->zX,single_le_sum->ZH,mul_sum->ZI,mem_product->ZS,mul_prod_erase->ZU,mem_image_of_mem->ZY,induction_on->ZZ,prod_insert->y0,mem_erase->y3,sum_le_sum->y4,sum_insert->y9,mem_image->yb,sum_const->yk,inf'_le->yr,card_univ->ys,prod_eq_zero->yA,sum_add_distrib->yS,prod_ne_zero_iff->Y1,add_sum_erase->Y2,min'_le->Y6,prod_mul_distrib->Yk,prod_range_add->Yt,min'_mem->Yu,univ_nonempty_iff->YN,mem_coe->YP,prod_empty->YS,prod_range_one->YT,mem_finsuppAntidiag->YZ,card_range->z01,prod_pow->z0k,sum_mul->z0n,sum_range_add->z0q,mem_union_left->z0v,univ_eq_empty->z0x,sum_subset->z0B,sum_lt_sum->z0G,exists_min_image->z1b,exists_ne_zero_of_sum_ne_zero->z1h,erase_insert->z1l,erase_insert_of_ne->z1m,prod_const->z1n,card_erase_of_mem->z1o,sum_lt_sum_of_nonempty->z1u,sum_range_one->z1G,sum_filter_add_sum_filter_not->z1M,mem_union_right->z1O
open Finsupp renaming single->z9,weight->zP,degree->Z8,add_apply->Zs,prod_fintype->Zw,single_eq_same->ZC,single_eq_of_ne->ZR,tsub_apply->yo,degree_apply->yy,smul_apply->yz,coe_zero->yR,degree_single->yT,weight_apply->Yy,finsetSum_apply->z0D,single_apply->z0E,sum_fintype->z0F,smul_single->z12
open Function renaming update->zS,Injective->Zj,update_of_ne->yg,Surjective->yp,update_self->Yo,comp_apply->z1J
open Ideal renaming span->zd,mul_mem_left->zE,subset_span->zJ,map->zR,add_mem->Zy,mul_mem_right->ZN,mem_span_pair->ZT,pow_le_pow_right->ya,mem_span_singleton->yc,map_span->yd,span_le->yn,mem_map_of_mem->yD,map_pow->yF,mul_mem_mul->yG,sum_mem->yU,mem_sup_right->yY,sub_mem->Yg,zero_mem->Yx,pow_mem_pow->YG,jacobson->z05,mem_sup_left->z08,map_sup->z0c,map_le_iff_le_comap->z0M,mem_jacobson_bot->z0N,mul_le_right->z11
open LinearMap renaming mem_ker->ZK,ker->yI,coe_mk->Ye,comp_apply->YD,mulRight->z0R,mulRight_apply->z0S,ker_eq_bot->z0T,range->z0V,mem_range->z0W,finrank_le_finrank_of_surjective->z10
open Matrix renaming cons_val_zero->zn,cons_val_one->zs,head_cons->Yl
open Module renaming finrank->z8,finite_of_finrank_pos->z0d
open Multiset renaming mem_toFinset->YO
open MvPolynomial renaming X->z0,C->z1,coeff->z4,monomial->z6,pderiv->z7,mem_support_iff->ze,homogeneousComponent->zf,eval->zg,coeff_monomial->zj,monomial_pow->zk,coeff_homogeneousComponent->zm,coeff_coe->zw,isHomogeneous_X->zx,aeval->zC,coeff_mul->zG,X_ne_zero->zH,monomial_mul->zK,coeff_zero->zQ,coeff_monomial_mul'->zZ,coeff_sum->Z0,eval_X->Z1,pderiv_C->Z7,algebraMap_eq->Zc,C_mul_monomial->Zd,constantCoeff->Zi,coeff_C_mul->Zl,support_nonempty->Zm,coeff_C->Zn,notMem_support_iff->Zp,aeval_monomial->Zr,homogeneousComponent_isHomogeneous->Zu,isHomogeneous_zero->Zx,eval_C->ZD,coeff_pderiv->ZG,aeval_X->ZV,aeval_C->ZW,coeff_add->y1,isHomogeneous_C->ye,C_injective->yf,coe_pow->yh,coe_mul->ym,pderiv_X_of_ne->yt,pderiv_X_self->yu,coeff_sub->yJ,coeff_X->yZ,constantCoeff_eq->Yd,homogeneousSubmodule->Yi,isHomogeneous_one->Yn,eval_eq'->YJ,algHom_ext->YK,coe_add->z03,ringHom_ext->z0f,mem_homogeneousSubmodule->z17,C_mul->z1R
open MvPowerSeries renaming X->z2,C->z3,coeff->z5,pderiv->za,weightedOrder->zb,subst->zh,constantCoeff->zq,substAlgHom_apply->zr,hasSubst_of_constantCoeff_zero->zt,coeff_monomial->zu,monomial_pow->zM,coeff_pderiv->zU,subst_X->zY,coeff_trunc->Z5,order_eq_top_iff->Zk,coeff_C_mul->Zo,trunc->Zz,monomial->ZE,coeff_mul->ZJ,weightedHomogeneousComponent->ZO,substAlgHom->ZP,subst_self->ZQ,subst_C->y7,coeff_weightedHomogeneousComponent->yj,HasSubst->yl,subst_coe->yx,coeff_zero_eq_constantCoeff->yB,subst_comp_subst_apply->yE,weightedOrder_eq_top_iff->yK,le_order->yQ,coeff_zero_eq_constantCoeff_apply->Y5,coeff_pow->Y9,coeff_eq_zero_of_lt_weightedOrder->Yb,coeff_zero->YW,coeff_subst->z02,coeff_X->z04,order_le->z0b,order_eq_nat->z0z,le_order_mul->z0H,isUnit_iff_constantCoeff->z0O,monomial_mul_monomial->z13,order_zero->z16,order->z1L
open Nat renaming sub_add_cancel->zi,mul_add_div->zA,div_eq_of_lt->zB,mul_le_mul_right->zD,mul_le_mul_left->zF,add_lt_add_left->zI,mul_div_cancel_left->zN,mod_lt->zW,mul_pos->Z2,zero_le->Z4,mul_sub_left_distrib->Z6,cast_sub->Za,pos_of_ne_zero->Zf,div_lt_of_lt_mul->Zg,div_add_mod->Zq,one_le_pow->Zt,mul_le_mul->Zv,cast_lt->ZA,mul_div_cancel'->ZF,mul_add_mod->ZL,le_mul_of_pos_right->ZM,Coprime->ZX,mod_eq_of_lt->y2,cast_sum->y5,cast_nonneg->y6,le_of_mul_le_mul_left->y8,mul_lt_mul_of_pos_left->yi,find_spec->yv,add_sub_assoc->yw,cast_add->yC,even_mul_succ_self->yH,succ_mul->yL,find->yM,cast_one->yN,mod_mod->yO,pow_le_pow_right->Y0,mul_lt_mul_of_pos_right->Y4,le_of_dvd->Y7,add_sub_of_le->Ya,sub_zero->Yc,cast_le->Yf,find_min'->Ym,cast_mul->Ys,cast->YI,add_sub_cancel'->YL,mod_mod_of_dvd->YU,le_mul_of_pos_left->YV,lt_one_iff->YX,eq_of_mul_eq_mul_left->z00,div_le_div_right->z0i,find_min->z0j,cast_max->z0m,dvd_of_mod_eq_zero->z0t,lt_of_not_ge->z0w,lt_of_mul_lt_mul_left->z0A,strong_induction_on->z1j,eq_one_of_dvd_one->z1T
open Polynomial renaming X->zv,C->Zb,eval_sub->Yp,eval_pow->Yq,eval_X->Yr,degree_X_pow->YM,eval₂->YQ,eval₂_C->YR,coeff_C_mul->z0e,mem_roots->z0o,eval_one->z0p,finsetSum_coeff->z1d,coeff_X_pow->z1e,evalRingHom->z1f,degree_sub_eq_left_of_degree_lt->z1r,degree_C_le->z1s,eval_C->z1t,derivative->z1w,monic_X_pow_sub_C->z1x,natDegree_X_pow_sub_C->z1y,monic_X_sub_C->z1z,leadingCoeff->z1A,eval₂_sub->z1B,eval₂_X_pow->z1C,eval₂_finsetProd->z1D,eval₂_X->z1E,eval₂_mul->z1N
open Prod renaming ext->Zh
open Real renaming sqrt->zy,sqrt_le_sqrt->yP,sqrt_sq->YY,sq_sqrt->z0u,sqrt_one->z0y
open RingHom renaming comp_apply->Yj,congr_fun->z0g,id_apply->z1a
open Set renaming image_singleton->Yh,mem_insert_iff->Yz,mem_singleton_iff->YA,mem_range->YB,image_pair->YH
open Submodule renaming add_mem_sup->yV,restrictScalars_mem->yW,quotEquivOfEq->yX,span_induction->Y8,liftQ->YC,mkQ_surjective->YE,mkQ_apply->YF,mul_induction_on->z06,mem_sup->z09,neg_mem->z0a,eq_bot_iff->z0U,mem_map->z0X,finrank_quotient_add_finrank->z0Y,coe_add->z18,coe_smul_of_tower->z19
open Finset
abbrev S2 (K : Type):=Series K 2
abbrev P2 (K : Type) [CommSemiring K]:=MvPolynomial (Fin 2) K
noncomputable def q0 (i j : ℕ) : Fin 2 →₀ ℕ :=
  z9 0 i+z9 1 j
@[simp] lemma mkExp_zero (i j : ℕ) : q0 i j 0=i:=by
  simp [q0]
@[simp] lemma mkExp_one (i j : ℕ) : q0 i j 1=j:=by
  simp [q0]
lemma q1 (d : Fin 2 →₀ ℕ) : d=q0 (d 0) (d 1):=by
  ext k
  fin_cases k <;> simp [q0]
lemma q2 (i₁ j₁ i₂ j₂ : ℕ) :
    q0 i₁ j₁+q0 i₂ j₂=q0 (i₁+i₂) (j₁+j₂):=by
  ext k
  fin_cases k <;> simp [q0]
lemma q3 (n i j : ℕ) : n • q0 i j=q0 (n*i) (n*j):=by
  ext k
  fin_cases k <;> simp [q0]
lemma q4 {n : ℕ} (d : Fin n →₀ ℕ) : d.degree=∑ i : Fin n,d i:=by
  rw [yy];exact z0B (Finset.subset_univ _) (fun i _ hi=>Finsupp.notMem_support_iff.mp hi)
lemma q5 (d : Fin 2 →₀ ℕ) : d.degree=d 0+d 1:=by
  rw [q4,Fin.sum_univ_two]
lemma q6 {n : ℕ} (d : Fin n →₀ ℕ) (i : Fin n) : d i≤d.degree:=by
  rw [q4];exact ZH (fun _ _=>Z4 _) (zo i)
noncomputable def q7 (n N : ℕ) : Fin n →₀ ℕ :=
  ∑ i : Fin n,z9 i N
@[simp] lemma constExp_apply (n N : ℕ) (j : Fin n) : q7 n N j=N:=by
  simp [q7,z0D,z0E]
lemma q8 {n : ℕ} [NeZero n] {d b : Fin n →₀ ℕ} (h : ∀ i,d i<b i) :
    d<b:=by
  rw [lt_iff_le_and_ne]
  refine ⟨fun i=>(h i).le,fun heq=>?_⟩
  have h0:=h ⟨0,NeZero.pos n⟩;rw [heq] at h0;exact lt_irrefl _ h0
lemma q9 {K : Type} [Field K] {p : ℕ} [CharP K p] {n : ℕ} :
    CharP (Series K n) p :=
  charP_of_injective_ringHom (z3 (σ:=Fin n) (R:=K)).injective p
lemma qa {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) [CharP R p]
    {ι : Type*} (s : Finset ι) (f : ι→R) :
    (∑ i ∈ s,f i)^p=∑ i ∈ s,f i^p:=by
  have : Fact p.Prime:=⟨hp⟩
  classical
  induction s using ZZ with
  | empty=>simp [zero_pow hp.ne_zero]
  | @insert a t ha ih =>
    rw [y9 ha,y9 ha,add_pow_char,ih]
lemma qb {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {n : ℕ} {g : Series K n} {q : ℕ} (hg : g ∈ U0 q) :
    g^p ∈ U0 (p*q):=by
  have : CharP (Series K n) p:=q9;have : Fact p.Prime:=⟨hp⟩;rw [U0] at hg ⊢
  refine Y8 (p:=fun x _=>x^p ∈ zd
    (Set.range fun i : Fin n=>(z2 i : Series K n)^(p*q))) ?_ ?_ ?_ ?_ hg
  . rintro _ ⟨i,rfl⟩
    rw [← pow_mul,mul_comm q p];exact zJ ⟨i,rfl⟩
  . rw [zero_pow hp.ne_zero];exact Yx _
  . intro x y _ _ hx hy
    rw [add_pow_char];exact Zy _ hx hy
  . intro r x _ hx
    rw [smul_eq_mul,mul_pow];exact zE _ _ hx
lemma qc {K : Type} [Field K] {p : ℕ} (hp : p.Prime)
    [CharP K p] {n : ℕ} {g : Series K n} (hg : g ∈ U0 1) (e : ℕ) :
    g^(p^e) ∈ U0 (p^e):=by
  induction e with
  | zero=>simpa using hg
  | succ e ih =>
    rw [pow_succ',mul_comm p (p^e),pow_mul,mul_comm (p^e) p];exact qb hp ih
lemma qd {K : Type} [CommSemiring K] {n : ℕ} [NeZero n]
    (g : Series K n) (m : ℕ) (d : Fin n →₀ ℕ) :
    z5 d (g^m) =
      z5 d (((Zz K (d+q7 n 1) g :
        MvPolynomial (Fin n) K) : Series K n)^m):=by
  let b : Fin n →₀ ℕ:=d+q7 n 1;rw [Y9,Y9]
  refine zp rfl fun l hl=>?_
  refine zX rfl fun i hi=>?_
  have hle : ∀ j,l i j≤d j:=fun j=>by
    have v0:=congrArg (fun f : Fin n →₀ ℕ=>f j) (YZ.mp hl).1;rw [z0D] at v0;rw [← v0];exact ZH (f:=fun x=>l x j) (fun _ _=>Z4 _) hi
  have hlt : l i<b:=q8 fun j=>by
    have h1:=hle j;simp only [b,Zs,constExp_apply];omega
  rw [zw,Z5,if_pos hlt]
lemma qe {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {n : ℕ} [NeZero n] (g : Series K n) (a : Fin n →₀ ℕ) :
    z5 (p • a) (g^p)=(z5 a g)^p:=by
  let b : Fin n →₀ ℕ:=p • a+q7 n 1;let P : MvPolynomial (Fin n) K:=Zz K b g;have h1:=qd g p (p • a);change z5 (p • a) (g^p)=z5 (p • a) ((P : Series K n)^p) at h1;rw [h1,← yh,zw];have hP : P=∑ e ∈ P.support,z6 e (P.coeff e):=P.as_sum
  conv_lhs=>rw [hP]
  have : CharP (MvPolynomial (Fin n) K) p :=
    charP_of_injective_ringHom (z1 (σ:=Fin n) (R:=K)).injective p
  rw [qa hp];simp only [Z0,zk,zj]
  have v0 : a<b:=q8 fun j=>by
    simp only [b,Zs,yz,smul_eq_mul,constExp_apply];have hp1 : 1≤p:=hp.one_le;nlinarith
  rw [zz a]
  . simp only [↓reduceIte]
    rw [Z5,if_pos v0]
  . intro e _ hea
    rw [if_neg];intro heq;apply hea
    ext j
    have hj:=congrArg (fun f : Fin n →₀ ℕ=>f j) heq;simp only [yz,smul_eq_mul] at hj;exact z00 hp.pos hj
  . intro v1
    rw [if_pos rfl];have hcz : P.coeff a=0:=Zp.mp v1;rw [hcz,zero_pow hp.ne_zero]
lemma qf {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {n : ℕ} [NeZero n] {g : Series K n} {q : ℕ} :
    g^p ∈ U0 (p*q) ↔ g ∈ U0 q:=by
  constructor
  . intro h
    by_contra v1
    obtain ⟨a,ha,hca⟩:=exists_coeff_ne_zero_of_not_mem v1
    have v0:=coeff_eq_zero_of_mem_variablePowerIdeal h (p • a) (fun i=>by
      simp only [yz,smul_eq_mul]
      exact yi (ha i) hp.pos)
    rw [qe hp] at v0;exact hca (eq_zero_of_pow_eq_zero v0)
  . exact qb hp
lemma qg {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p] {n : ℕ}
    {f : Series K n} (hf : f ∈ U0 1) (e : ℕ) :
    f^(nu p f e+1) ∈ U0 (p^e):=by
  by_cases hlt : nu p f e+1≤p^e - 1
  . by_contra v0
    have hle:=le_nu hlt v0;omega
  . have hnu:=nu_le p f e
    have hpe : 1≤p^e:=Zt e p hp.pos;have heq : nu p f e+1=p^e:=by omega
    rw [heq];exact qc hp hf e
lemma qh {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p] {n : ℕ} [NeZero n]
    (f : Series K n) (e : ℕ) :
    p*nu p f e≤nu p f (e+1):=by
  have v2:=pow_nu_not_mem hp.one_le f e
  have v0 : f^(p*nu p f e) ∉ U0 (p^(e+1)):=by
    rw [mul_comm,pow_mul,pow_succ'];intro hm;exact v2 ((qf hp).mp hm)
  have v1 : p*nu p f e≤p^(e+1) - 1:=by
    have hnu:=nu_le p f e;have hpe : 1≤p^e:=Zt e p hp.pos;rw [pow_succ'];have h1 : p*nu p f e≤p*(p^e - 1):=zF p hnu
    have h2 : p*(p^e - 1)=p*p^e - p:=by
      simpa using Z6 p (p^e) 1
    have h3 : 2≤p:=hp.two_le;omega
  exact le_nu v1 v0
lemma qi {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p] {n : ℕ}
    {f : Series K n} (hf : f ∈ U0 1) (e : ℕ) :
    nu p f (e+1)+1≤p*(nu p f e+1):=by
  have v1:=qg hp hf e
  have v3 : f^(p*(nu p f e+1)) ∈ U0 (p^(e+1)):=by
    rw [mul_comm,pow_mul,pow_succ'];exact qb hp v1
  by_contra! hgt
  have v0:=pow_nu_not_mem hp.one_le f (e+1)
  have v2 : f^(nu p f (e+1))=f^(p*(nu p f e+1))*f^(nu p f (e+1) - p*(nu p f e+1)):=by
    rw [← pow_add,Ya (by omega)]
  rw [v2] at v0;exact v0 (ZN _ _ v3)
lemma qj {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p] {n : ℕ} [NeZero n]
    (f : Series K n) {e₁ e₂ : ℕ} (h : e₁≤e₂) :
    (nu p f e₁ : ℝ) / (p : ℝ)^e₁≤(nu p f e₂ : ℝ) / (p : ℝ)^e₂:=by
  induction h with
  | refl=>exact le_rfl
  | @step m hm ih =>
    refine ih.trans ?_
    have hstep : (p : ℝ)*(nu p f m : ℝ)≤(nu p f (m+1) : ℝ):=by
      exact_mod_cast qh hp f m
    have v0 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
    have v1 : (0 : ℝ)<(p : ℝ)^m:=pow_pos v0 m;rw [div_le_div_iff₀ v1 (pow_pos v0 (m+1)),pow_succ'];nlinarith
lemma qk {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p] {n : ℕ}
    {f : Series K n} (hf : f ∈ U0 1) {e₁ e₂ : ℕ} (h : e₁≤e₂) :
    ((nu p f e₂ : ℝ)+1) / (p : ℝ)^e₂≤((nu p f e₁ : ℝ)+1) / (p : ℝ)^e₁:=by
  induction h with
  | refl=>exact le_rfl
  | @step m hm ih =>
    refine le_trans ?_ ih
    have hstep : (nu p f (m+1) : ℝ)+1≤(p : ℝ)*((nu p f m : ℝ)+1):=by
      exact_mod_cast qi hp hf m
    have v0 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
    have v1 : (0 : ℝ)<(p : ℝ)^m:=pow_pos v0 m;rw [div_le_div_iff₀ (pow_pos v0 (m+1)) v1,pow_succ'];nlinarith
lemma ql {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {n : ℕ} [NeZero n] {f : Series K n} (hf : f ∈ U0 1) {e m : ℕ}
    (hm : f^m ∈ U0 (p^e)) :
    U1 p f≤(m : ℝ) / (p : ℝ)^e:=by
  have v1 : nu p f e+1≤ m:=by
    by_contra! hlt
    have v0:=pow_nu_not_mem hp.one_le f e
    have v2 : f^nu p f e=f^m*f^(nu p f e - m):=by
      rw [← pow_add,Ya (by omega)]
    rw [v2] at v0;exact v0 (ZN _ _ hm)
  unfold U1
  refine ciSup_le fun k=>?_
  have v3 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
  have h1 : (nu p f k : ℝ) / (p : ℝ)^k≤((nu p f e : ℝ)+1) / (p : ℝ)^e:=by
    rcases le_total k e with hke | hek
    . calc (nu p f k : ℝ) / (p : ℝ)^k
          ≤ (nu p f e : ℝ) / (p : ℝ)^e:=qj hp f hke
        _≤((nu p f e : ℝ)+1) / (p : ℝ)^e:=by
            gcongr;linarith
    . calc (nu p f k : ℝ) / (p : ℝ)^k
          ≤ ((nu p f k : ℝ)+1) / (p : ℝ)^k:=by gcongr;linarith
        _≤((nu p f e : ℝ)+1) / (p : ℝ)^e:=qk hp hf hek
  refine h1.trans ?_
  have hm' : (nu p f e : ℝ)+1≤(m : ℝ):=by exact_mod_cast v1
  exact div_le_div_of_nonneg_right hm' (pow_nonneg v3.le e)
lemma qm {K : Type} [Field K] {p : ℕ} (hp : p.Prime)
    {n : ℕ} {f : Series K n} {c : ℝ}
    (h : ∀ e : ℕ,1≤e→c≤((nu p f e : ℝ)+1) / (p : ℝ)^e) :
    c≤U1 p f:=by
  apply le_of_forall_sub_inv_pow_le hp.two_le;intro e
  by_cases he : e=0
  . subst he
    have h1:=h 1 le_rfl
    have hle1 : ((nu p f 1 : ℝ)+1) / (p : ℝ)^1≤1:=by
      have hnu : nu p f 1≤p - 1:=by simpa using nu_le p f 1
      have v0 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
      rw [pow_one,div_le_one v0];have hp1 : 1≤p:=hp.one_le;have : nu p f 1+1≤p:=by omega
      exact_mod_cast this
    have hnonneg:=fPureThreshold_nonneg hp.two_le f;simp only [pow_zero,div_one];linarith
  . have hge:=h e (Nat.one_le_iff_ne_zero.mpr he)
    have hle:=nu_div_le_fPureThreshold hp.two_le f e
    have : ((nu p f e : ℝ)+1) / (p : ℝ)^e - 1 / (p : ℝ)^e=(nu p f e : ℝ) / (p : ℝ)^e:=by
      ring
    linarith
def wVec (a c : ℕ) : Fin 2→ℕ:=![a,c]
@[simp] lemma qn (a c : ℕ) : wVec a c 0=a:=rfl
@[simp] lemma wVec_one (a c : ℕ) : wVec a c 1=c:=rfl
lemma weight_wVec (a c : ℕ) (d : Fin 2 →₀ ℕ) :
    zP (wVec a c) d=a*d 0+c*d 1:=by
  simp [Yy,z0F,Fin.sum_univ_two,wVec,mul_comm]
lemma qo {K : Type} [CommSemiring K]
    (w : Fin 2→ℕ) {f : S2 K} {D : ℕ}
    (v3 : (D : ENat)≤zb w f) (N : ℕ) (d : Fin 2 →₀ ℕ)
    (hd : zP w d=N*D) :
    z5 d (f^N) =
      z5 d ((ZO w D f)^N):=by
  rw [Y9,Y9]
  refine zp rfl fun l hl=>?_
  have v2 : ∑ i ∈ zT N,l i=d:=(YZ.mp hl).1
  have hwt_sum : ∑ i ∈ zT N,zP w (l i)=N*D:=by
    rw [← map_sum,v2,hd]
  by_cases v0 : ∀ i ∈ zT N,zP w (l i)=D
  . refine zX rfl fun i hi=>?_
    rw [yj,if_pos (v0 i hi)]
  . push Not at v0
    obtain ⟨i₀,hi₀,hne⟩:=v0
    have hex : ∃ i ∈ zT N,zP w (l i)<D:=by
      by_contra! hge
      have hgt : D<zP w (l i₀):=lt_of_le_of_ne (hge i₀ hi₀) hne.symm
      have v1 : ∑ i ∈ zT N,D<∑ i ∈ zT N,zP w (l i) :=
        z0G hge ⟨i₀,hi₀,hgt⟩
      simp [yk,z01,smul_eq_mul] at v1;omega
    obtain ⟨j,hj,hlt⟩:=hex
    have hz1 : z5 (l j) f=0 :=
      Yb w
        (lt_of_lt_of_le (ZA.mpr hlt) v3)
    have hz2 : z5 (l j) (ZO w D f)=0:=by
      rw [yj,if_neg hlt.ne]
    rw [yA hj hz1,yA hj hz2]
lemma qp {K : Type} [CommSemiring K]
    (w : Fin 2→ℕ) (f : S2 K) (D N : ℕ) (d : Fin 2 →₀ ℕ)
    (hne : zP w d≠N*D) :
    z5 d ((ZO w D f)^N)=0:=by
  rw [Y9]
  refine zl fun l hl=>?_
  have v1 : ∑ i ∈ zT N,l i=d:=(YZ.mp hl).1
  have hex : ∃ i ∈ zT N,zP w (l i)≠D:=by
    by_contra! v0
    apply hne;rw [← v1,map_sum,zp rfl v0,yk,z01,smul_eq_mul]
  obtain ⟨i,hi,v2⟩:=hex
  refine yA hi ?_
  rw [yj,if_neg v2]
theorem qq {K : Type} [Field K] {p : ℕ} (hp : 2≤p)
    (w : Fin 2→ℕ) {f : S2 K} {D : ℕ}
    (v3 : (D : ENat)≤zb w f) :
    U1 p (ZO w D f)≤U1 p f:=by
  let g:=ZO w D f
  have hnu : ∀ e : ℕ,nu p g e≤nu p f e:=fun e=>by
    have hp1 : 1≤p:=by omega
    have v2:=pow_nu_not_mem (p:=p) hp1 g e;obtain ⟨d,hd,hcd⟩:=exists_coeff_ne_zero_of_not_mem v2
    have hwt : zP w d=nu p g e*D:=by
      by_contra hne
      exact hcd (qp w f D (nu p g e) d hne)
    have v1 : z5 d (f^nu p g e)≠0:=by
      rw [qo w v3 (nu p g e) d hwt];exact hcd
    have v0 : f^nu p g e ∉ U0 (p^e):=fun hm =>
      v1 (coeff_eq_zero_of_mem_variablePowerIdeal hm d hd)
    exact le_nu (nu_le p g e) v0
  unfold U1
  refine ciSup_le fun e=>?_
  have hle : (nu p g e : ℝ) / (p : ℝ)^e≤(nu p f e : ℝ) / (p : ℝ)^e:=by
    have : (nu p g e : ℝ)≤(nu p f e : ℝ):=by exact_mod_cast hnu e
    exact div_le_div_of_nonneg_right this (by positivity)
  exact hle.trans (nu_div_le_fPureThreshold hp f e)
lemma qr {K : Type} [CommRing K] {n : ℕ}
    {g : Series K n} (hg : zq g=0) :
    (1 : ENat)≤g.order:=by
  apply yQ;intro d hd
  have hd0 : d.degree=0:=by
    have : d.degree<1:=ZA.mp hd;omega
  have : d=0:=by
    ext i
    have hle:=q6 d i;simp only [yR,Pi.zero_apply];omega
  subst this;simpa [yB] using hg
lemma qs {K : Type} [Semiring K] {n : ℕ}
    {f : Series K n} {d : Fin n →₀ ℕ} (h : (d.degree : ENat)<f.order) :
    z5 d f=0:=by
  have hw : zP (fun _ : Fin n=>(1 : ℕ)) d=d.degree:=by
    simp [Yy,q4,z0F]
  have v0 : zb (fun _ : Fin n=>(1 : ℕ)) f=f.order:=rfl;rw [← hw,← v0] at h;exact Yb _ h
lemma qt {K : Type} [CommRing K] {n : ℕ}
    {a : Fin n→Series K n} (ha0 : ∀ i,zq (a i)=0)
    (d e : Fin n →₀ ℕ) (hlt : e.degree<d.degree) :
    z5 e (d.prod fun s k=>a s^k)=0:=by
  have v2 : ∀ s,(1 : ENat)≤(a s).order:=fun s=>qr (ha0 s)
  have v0 : ∀ S : Finset (Fin n),
      ((∑ s ∈ S,d s : ℕ) : ENat)≤(∏ s ∈ S,a s^d s).order:=fun S=>by
    induction S using ZZ with
    | empty=>simp
    | @insert s S hs ih =>
      rw [y0 hs,y9 hs]
      have h1 : ((d s : ℕ) : ENat)≤(a s^d s).order:=by
        induction d s with
        | zero=>simp
        | succ k ihk =>
          rw [pow_succ]
          refine le_trans ?_ z0H
          calc ((k+1 : ℕ) : ENat)=(k : ENat)+1:=by push_cast;rfl
            _≤(a s^k).order+(a s).order:=add_le_add ihk (v2 s)
      refine le_trans ?_ z0H
      rw [yC];exact add_le_add h1 ih
  have v1 : (d.degree : ENat)≤(d.prod fun s k=>a s^k).order:=by
    rw [Finsupp.prod,yy];exact v0 d.support
  exact qs (lt_of_lt_of_le (ZA.mpr hlt) v1)
lemma qu {K : Type} [CommRing K] {n : ℕ} [NeZero n]
    {a : Fin n→Series K n} (ha0 : ∀ i,zq (a i)=0)
    (f : Series K n) (e : Fin n →₀ ℕ) (N : ℕ) (hN : e.degree<N) :
    z5 e (zh a f) =
      z5 e (zh a
        ((Zz K (q7 n N) f : MvPolynomial (Fin n) K) : Series K n)):=by
  have ha : yl a:=zt ha0;rw [z02 ha,z02 ha]
  congr 1
  ext d
  by_cases hd : e.degree<d.degree
  . rw [qt ha0 d e hd,smul_zero,smul_zero]
  . have hlt : d<q7 n N:=q8 fun j=>by
      rw [constExp_apply]
      have:=q6 d j
      omega
    rw [zw,Z5,if_pos hlt]
lemma qv {K : Type} [CommRing K] {n : ℕ}
    {a : Fin n→Series K n} (ha : yl a)
    (P : MvPolynomial (Fin n) K) (j : Fin n) :
    za K j (zh a (P : Series K n)) =
      ∑ i : Fin n,zh a (za K i (P : Series K n)) *
        za K j (a i):=by
  let φ:=ZP (R:=K) ha
  suffices h : za K j (φ (P : Series K n)) =
      ∑ i : Fin n,φ (za K i (P : Series K n))*za K j (a i) by
    simpa only [φ,zr] using h
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hC : ((z1 c : MvPolynomial (Fin n) K) : Series K n)=algebraMap K (Series K n) c:=by
      simp;rfl
    rw [hC,AlgHom.commutes];simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    simp only [z03,map_add,add_mul,yS,hp,hq]
  | mul_X p k hp =>
    have hφX : φ (z2 k)=a k:=by
      simp [φ,zr,zY ha]
    simp only [ym,MvPolynomial.coe_X,map_mul,map_add,ZB,
      smul_eq_mul,hp,MvPowerSeries.pderiv_X,hφX]
    have v0 :
        ∑ i : Fin n,(φ ↑p*φ (Pi.single (M:=fun _=>Series K n) i (1 : Series K n) k) +
          a k*φ (za K i p)) *
          za K j (a i) =
        φ p*za K j (a k) +
          a k*∑ i : Fin n,φ (za K i p)*za K j (a i):=by
      simp only [add_mul,yS]
      congr 1
      . rw [zz k]
        . simp [Pi.single_eq_same]
        . intro i _ hik
          simp [Pi.single_eq_of_ne hik.symm]
        . intro hk;exact (hk (zo k)).elim
      . rw [ZI]
        refine zp rfl fun i _=>by ring
    exact v0.symm
theorem qw {K : Type} [CommRing K] {n : ℕ} [NeZero n]
    {a : Fin n→Series K n} (ha0 : ∀ i,zq (a i)=0)
    (f : Series K n) (j : Fin n) :
    za K j (zh a f) =
      ∑ i : Fin n,zh a (za K i f) *
        za K j (a i):=by
  let ha : yl a:=zt ha0
  ext e
  let N:=e.degree+3;let P : MvPolynomial (Fin n) K:=Zz K (q7 n N) f
  have v1 : z5 e (za K j (zh a f)) =
      z5 e (za K j (zh a (P : Series K n))):=by
    rw [zU,zU]
    have v2 : (e+z9 j 1).degree<N:=by
      rw [map_add,yT];omega
    rw [qu ha0 f (e+z9 j 1) N v2]
  have v3 : z5 e
      (∑ i : Fin n,zh a (za K i f)*za K j (a i)) =
      z5 e
      (∑ i : Fin n,zh a (za K i (P : Series K n))*za K j (a i)):=by
    simp only [map_sum]
    refine zp rfl fun i _=>?_
    rw [ZJ,ZJ]
    refine zp rfl fun pq hpq=>?_
    congr 1
    have hp_le : pq.1.degree≤e.degree:=by
      have v4 : pq.1+pq.2=e:=mem_antidiagonal.mp hpq;rw [← v4,map_add];exact Nat.le_add_right _ _
    have v0 : pq.1.degree<e.degree+1:=by omega
    rw [qu ha0 (za K i f) pq.1 (e.degree+1) v0,
        qu ha0 (za K i (P : Series K n)) pq.1 (e.degree+1) v0]
    congr 2
    ext d
    rw [zw,zw]
    by_cases hd : d<q7 n (e.degree+1)
    . rw [Z5,if_pos hd,Z5,if_pos hd,
          zU,zU]
      have hd1 : d+z9 i 1<q7 n N:=q8 fun k=>by
        simp only [Zs,constExp_apply,z0E];have hk : d k≤q7 n (e.degree+1) k:=hd.le k;rw [constExp_apply] at hk;have hNdef : N=e.degree+3:=rfl
        split_ifs <;> omega
      rw [zw,Z5,if_pos hd1]
    . rw [Z5,if_neg hd,Z5,if_neg hd]
  rw [v1,v3,qv ha P j]
lemma qx {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p] {n : ℕ}
    {a : Fin n→Series K n} (ha0 : ∀ i,zq (a i)=0)
    {g : Series K n} {e : ℕ} (hg : g ∈ U0 (p^e)) :
    zh a g ∈ U0 (p^e):=by
  let ha : yl a:=zt ha0;let φ:=ZP (R:=K) ha
  suffices h : φ g ∈ U0 (p^e) by
    simpa only [φ,zr] using h
  have v0 : ∀ i,a i ∈ U0 1:=fun i=>by
    apply mem_variablePowerIdeal_of_coeff;intro d hd
    have hd0 : d=0:=by
      ext j;have:=hd j;simp only [yR,Pi.zero_apply];omega
    subst hd0;simpa [yB] using ha0 i
  rw [U0] at hg
  refine Y8 (p:=fun x _=>φ x ∈ U0 (p^e)) ?_ ?_ ?_ ?_ hg
  . rintro _ ⟨i,rfl⟩
    rw [map_pow,zr,zY ha];exact qc hp (v0 i) e
  . rw [map_zero];exact Yx _
  . intro x y _ _ hx hy;rw [map_add];exact Zy _ hx hy
  . intro r x _ hx;rw [smul_eq_mul,map_mul];exact zE _ _ hx
lemma qy {K : Type} [Field K] {n : ℕ} [NeZero n]
    {a : Fin n→Series K n} (ha0 : ∀ i,zq (a i)=0)
    (f : Series K n) :
    U3 (zh a f) ≤
      zR (ZP (R:=K) (zt ha0))
        (U3 f):=by
  rw [U3,yn];rintro _ ⟨j,rfl⟩;dsimp only;rw [qw ha0]
  refine yU _ fun i _=>ZN _ _ ?_
  rw [← zr (R:=K) (zt ha0)];exact yD _ (zJ (Set.mem_range_self i))
structure U5 (K : Type) [Field K] (n : ℕ) where
  a : Fin n→Series K n
  b : Fin n→Series K n
  ha0 : ∀ i,zq (a i)=0
  hb0 : ∀ i,zq (b i)=0
  ab : ∀ i,zh a (b i)=z2 i
  ba : ∀ i,zh b (a i)=z2 i
namespace U5
variable {K : Type} [Field K] {n : ℕ} [NeZero n] (Φ : U5 K n)
noncomputable def toAlgEquiv : Series K n ≃ₐ[K] Series K n :=
  AlgEquiv.ofAlgHom
    (ZP (R:=K) (zt Φ.ha0))
    (ZP (R:=K) (zt Φ.hb0))
    (by
      ext1 f
      simp only [z0J,AlgHom.id_apply,zr]
      rw [yE
        (zt Φ.hb0)
        (zt Φ.ha0)]
      have : (fun s=>zh Φ.a (Φ.b s))=z2:=funext Φ.ab
      rw [this,ZQ];rfl)
    (by
      ext1 f
      simp only [z0J,AlgHom.id_apply,zr]
      rw [yE
        (zt Φ.ha0)
        (zt Φ.hb0)]
      have : (fun s=>zh Φ.b (Φ.a s))=z2:=funext Φ.ba
      rw [this,ZQ];rfl)
omit [NeZero n] in
lemma apply_eq (f : Series K n) : Φ.toAlgEquiv f=zh Φ.a f:=by
  simp [toAlgEquiv,zr]
omit [NeZero n] in
lemma symm_apply_eq (f : Series K n) : Φ.toAlgEquiv.symm f=zh Φ.b f:=by
  simp [toAlgEquiv,zr]
omit [NeZero n] in
lemma fPureThreshold_eq {p : ℕ} (hp : p.Prime) [CharP K p] (f : Series K n) :
    U1 p (Φ.toAlgEquiv f)=U1 p f:=by
  have v0 : ∀ e N,(Φ.toAlgEquiv f)^N ∈ U0 (p^e) ↔
      f^N ∈ U0 (p^e):=fun e N=>by
    constructor
    . intro h
      have h1:=qx hp Φ.hb0 h;rw [← Φ.symm_apply_eq,map_pow,z0L] at h1;exact h1
    . intro h
      have h1:=qx hp Φ.ha0 h;rw [← Φ.apply_eq,map_pow] at h1;exact h1
  have hnu : ∀ e,nu p (Φ.toAlgEquiv f) e=nu p f e:=fun e=>by
    unfold nu
    congr 1
    ext N
    exact not_congr (v0 e N)
  simp only [U1,hnu]
lemma jacobian_map (f : Series K n) :
    zR (Φ.toAlgEquiv : Series K n →+* Series K n) (U3 f) =
      U3 (Φ.toAlgEquiv f):=by
  apply le_antisymm
  . rw [z0M]
    intro x hx;have h:=qy Φ.hb0 (Φ.toAlgEquiv f);have h2 : Φ.toAlgEquiv.symm (Φ.toAlgEquiv f)=f:=Φ.toAlgEquiv.symm_apply_apply f;rw [← Φ.symm_apply_eq,h2] at h;have hx':=h hx;change Φ.toAlgEquiv x ∈ U3 (Φ.toAlgEquiv f);have v1 : zR (Φ.toAlgEquiv : Series K n →+* Series K n)
        (zR (ZP (R:=K) (zt Φ.hb0) :
          Series K n →+* Series K n) (U3 (Φ.toAlgEquiv f)))≤U3 (Φ.toAlgEquiv f):=by
      rw [Ideal.map_map];have v0 : (Φ.toAlgEquiv : Series K n →+* Series K n).comp
          (ZP (R:=K) (zt Φ.hb0) :
            Series K n →+* Series K n)=RingHom.id _ :=
        RingHom.ext fun y=>Φ.toAlgEquiv.apply_symm_apply y
      rw [v0,Ideal.map_id]
    exact v1 (yD _ hx')
  . rw [Φ.apply_eq]
    exact qy Φ.ha0 f
noncomputable def milnorEquiv (f : Series K n) :
    U2 f ≃ₗ[K] U2 (Φ.toAlgEquiv f):=by
  let e : U2 f ≃+* U2 (Φ.toAlgEquiv f) :=
    Ideal.quotientEquiv (U3 f) (U3 (Φ.toAlgEquiv f)) Φ.toAlgEquiv.toRingEquiv
      (by rw [← Φ.jacobian_map];rfl)
  exact
    { toEquiv:=e.toEquiv
      map_add':=e.map_add
      map_smul':=fun c x=>by
        induction x using Quotient.inductionOn' with
        | _ g =>
          change e (Ideal.Quotient.mk (U3 f) (c • g)) =
            c • e (Ideal.Quotient.mk (U3 f) g)
          have he : ∀ y,e (Ideal.Quotient.mk (U3 f) y) =
              Ideal.Quotient.mk (U3 (Φ.toAlgEquiv f)) (Φ.toAlgEquiv y):=fun _=>rfl
          rw [he,he,map_smul]
          exact map_smul (Ideal.Quotient.mkₐ K (U3 (Φ.toAlgEquiv f))) c (Φ.toAlgEquiv g) }
lemma module_finite_iff (f : Series K n) :
    Module.Finite K (U2 (Φ.toAlgEquiv f)) ↔ Module.Finite K (U2 f) :=
  ⟨fun _=>Module.Finite.equiv (Φ.milnorEquiv f).symm,
   fun _=>Module.Finite.equiv (Φ.milnorEquiv f)⟩
lemma finrank_milnor_eq (f : Series K n) :
    z8 K (U2 (Φ.toAlgEquiv f)) =
      z8 K (U2 f) :=
  (Φ.milnorEquiv f).symm.finrank_eq
omit [NeZero n] in
lemma mem_m_sq_iff (f : Series K n) :
    Φ.toAlgEquiv f ∈ (U0 1 : Ideal (Series K n))^2 ↔
      f ∈ (U0 1 : Ideal (Series K n))^2:=by
  have hm : ∀ (a : Fin n→Series K n) (ha0 : ∀ i,zq (a i)=0)
      {g : Series K n},g ∈ (U0 1 : Ideal (Series K n))^2 →
      zh a g ∈ (U0 1 : Ideal (Series K n))^2:=by
    intro a ha0 g hg;let ha:=zt ha0;let ψ:=ZP (R:=K) ha
    have h1 : zR (ψ : Series K n →+* Series K n) (U0 1)≤U0 1:=by
      rw [z0M,U0,yn];rintro _ ⟨i,rfl⟩;change ψ (z2 i^1) ∈ U0 1;rw [pow_one,zr,zY ha];apply mem_variablePowerIdeal_of_coeff;intro d hd;have hd0 : d=0:=by ext k;have:=hd k;simp only [yR,Pi.zero_apply];omega
      subst hd0;simpa [yB] using ha0 i
    have h2 : zR (ψ : Series K n →+* Series K n) ((U0 1)^2)≤(U0 1)^2:=by
      rw [yF];exact Ideal.pow_right_mono h1 2
    have v0 : ψ g ∈ (U0 1 : Ideal (Series K n))^2 :=
      h2 (yD _ hg)
    simpa only [ψ,zr] using v0
  constructor
  . intro h
    have h':=hm Φ.b Φ.hb0 h;rw [← Φ.symm_apply_eq,z0L] at h';exact h'
  . intro h
    rw [Φ.apply_eq];exact hm Φ.a Φ.ha0 h
end U5
noncomputable abbrev qz (K : Type) [Field K] : Ideal (S2 K) :=
  U0 1
noncomputable def qA (K : Type) [Field K] : Ideal (P2 K) :=
  zd {z0 0,z0 1}
lemma qB {K : Type} [CommSemiring K] {n : ℕ} (g : Series K n) (i : Fin n)
    (d : Fin n →₀ ℕ) :
    z5 d (g*z2 i) =
      if z9 i 1≤d then z5 (d - z9 i 1) g else 0:=by
  rw [ZJ]
  by_cases hle : z9 i 1≤d
  . rw [if_pos hle]
    rw [zz (d - z9 i 1,z9 i 1)]
    . rw [z04,if_pos rfl,mul_one]
    . intro pq hpq hne
      rw [z04]
      split_ifs with hq
      . exfalso;apply hne
        have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq
        have h1 : pq.1=d - z9 i 1:=by
          rw [← v0,hq,add_tsub_cancel_right]
        exact Zh h1 hq
      . rw [mul_zero]
    . intro v1;exfalso;apply v1
      rw [HasAntidiagonal.mem_antidiagonal,tsub_add_cancel_of_le hle]
  . rw [if_neg hle]
    refine zl fun pq hpq=>?_
    rw [z04]
    split_ifs with hq
    . exfalso;apply hle
      have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;rw [← v0,← hq];exact le_add_self
    . rw [mul_zero]
lemma qC {K : Type} [Field K] {g : S2 K} :
    g ∈ qz K ↔ zq g=0:=by
  rw [qz,mem_variablePowerIdeal_iff]
  constructor
  . intro h
    simpa [yB] using h 0 (fun _=>by simp)
  . intro h d hd
    have hd0 : d=0:=by
      ext i;have:=hd i;simp only [yR,Pi.zero_apply];omega
    subst hd0;simpa [yB] using h
lemma qD {K : Type} [Field K] :
    qz K≤z05 ⊥:=by
  intro x hx;rw [z0N];intro y;rw [z0O];have hx0 : zq x=0:=qC.mp hx;simp [map_add,map_mul,hx0]
lemma qE {K : Type} [Field K] : (qz K).FG:=by
  classical
  refine ⟨{(z2 0 : S2 K),(z2 1 : S2 K)},?_⟩
  rw [qz,U0]
  congr 1
  ext f
  simp only [Finset.coe_insert,Finset.coe_singleton,Yz,YA,
    YB,pow_one]
  constructor
  . rintro (rfl | rfl)
    . exact ⟨0,rfl⟩
    . exact ⟨1,rfl⟩
  . rintro ⟨i,rfl⟩
    fin_cases i
    . exact Or.inl rfl
    . exact Or.inr rfl
lemma qF {K : Type} [Field K] (k : ℕ) (g : S2 K) :
    g ∈ qz K^k ↔ ∀ d : Fin 2 →₀ ℕ,d.degree<k→z5 d g=0:=by
  induction k generalizing g with
  | zero =>
    simp only [pow_zero,Ideal.one_eq_top,Submodule.mem_top,not_lt_zero,IsEmpty.forall_iff,
      implies_true]
  | succ k ih =>
    constructor
    . intro hg
      rw [pow_succ] at hg
      refine z06 hg (fun a ha b hb d hd=>?_) (fun x y hx hy d hd=>?_)
      . rw [ZJ]
        refine zl fun pq hpq=>?_
        have v5 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;have hdeg : pq.1.degree+pq.2.degree=d.degree:=by rw [← map_add,v5]
        by_cases hp1 : pq.1.degree<k
        . rw [(ih a).mp ha pq.1 hp1,zero_mul]
        . have hq0 : pq.2=0:=by
            ext i;have:=q6 pq.2 i
            simp only [yR,Pi.zero_apply];omega
          rw [hq0,yB,qC.mp hb,mul_zero]
      . rw [map_add,hx d hd,hy d hd,add_zero]
    . intro hg
      let g₀ : S2 K:=fun d=>z5 (d+z9 (0 : Fin 2) (1 : ℕ)) g;let g₁ : S2 K:=fun d=>if d 0=0 then z5 (d+z9 (1 : Fin 2) (1 : ℕ)) g else 0
      have v9 : g=g₀*z2 0+g₁*z2 1:=by
        ext d
        rw [map_add,qB,qB]
        by_cases h0 : d 0=0
        . have v2 : ¬ (z9 (0 : Fin 2) 1≤d):=by
            intro hle;have:=hle 0;simp at this;omega
          rw [if_neg v2,zero_add]
          by_cases h1 : d 1=0
          . have v7 : ¬ (z9 (1 : Fin 2) (1 : ℕ)≤d):=by
              intro hle;have:=hle 1;simp at this;omega
            rw [if_neg v7];have hd0 : d.degree=0:=by rw [q5];omega
            exact hg d (by omega)
          . have v0 : z9 (1 : Fin 2) (1 : ℕ)≤d:=fun i=>by
              fin_cases i
              . simp
              . simp;omega
            rw [if_pos v0]
            have va : z5 (d - z9 (1 : Fin 2) (1 : ℕ)) g₁ =
                z5 d g:=by
              have v3 : (d - z9 (1 : Fin 2) (1 : ℕ)) 0=0:=by
                rw [yo,ZR (by decide : (0 : Fin 2)≠1),Yc,h0]
              dsimp only [g₁]
              change (if (d - z9 (1 : Fin 2) (1 : ℕ)) 0=0 then
                z5 ((d - z9 (1 : Fin 2) (1 : ℕ))+z9 (1 : Fin 2) (1 : ℕ)) g else 0)=_
              rw [if_pos v3,tsub_add_cancel_of_le v0]
            exact va.symm
        . have v1 : z9 (0 : Fin 2) 1≤d:=fun i=>by
            fin_cases i
            . simp;omega
            . simp
          rw [if_pos v1]
          have v4 : z5 (d - z9 (0 : Fin 2) (1 : ℕ)) g₀ =
              z5 d g:=by
            change z5 ((d - z9 (0 : Fin 2) (1 : ℕ))+z9 (0 : Fin 2) (1 : ℕ)) g=_;rw [tsub_add_cancel_of_le v1]
          have v6 : (if z9 (1 : Fin 2) (1 : ℕ)≤d then
              z5 (d - z9 (1 : Fin 2) (1 : ℕ)) g₁ else 0)=0:=by
            split_ifs with v0
            . have v8 : (d - z9 (1 : Fin 2) (1 : ℕ)) 0≠0:=by
                rw [yo,ZR (by decide : (0 : Fin 2)≠1),Yc]
                exact h0
              dsimp only [g₁];change (if (d - z9 (1 : Fin 2) (1 : ℕ)) 0=0 then _ else 0)=0;rw [if_neg v8]
            . rfl
          rw [v4,v6,add_zero]
      have hg0 : g₀ ∈ qz K^k:=(ih g₀).mpr fun d hd=>by
        change z5 (d+z9 (0 : Fin 2) (1 : ℕ)) g=0;apply hg;rw [map_add,yT];omega
      have hg1 : g₁ ∈ qz K^k:=(ih g₁).mpr fun d hd=>by
        change (if d 0=0 then z5 (d+z9 (1 : Fin 2) (1 : ℕ)) g else 0)=0
        split_ifs
        . apply hg;rw [map_add,yT];omega
        . rfl
      rw [v9,pow_succ];exact Zy _
        (yG hg0 (qC.mpr (by simp)))
        (yG hg1 (qC.mpr (by simp)))
lemma qG {K : Type} [Field K] {P : P2 K} :
    P ∈ qA K ↔ Zi P=0:=by
  constructor
  . intro hP
    rw [qA] at hP
    refine Y8 (p:=fun x _=>Zi x=0) ?_ ?_ ?_ ?_ hP
    . rintro x (rfl | rfl) <;> simp
    . simp
    . intro x y _ _ hx hy;simp [hx,hy]
    . intro r x _ hx;simp [smul_eq_mul,hx]
  . intro hP
    rw [P.as_sum]
    refine yU _ fun d hd=>?_
    have hd0 : d≠0:=by
      intro h;subst h;rw [Yd] at hP;exact ze.mp hd hP
    have hex : ∃ i : Fin 2,0<d i:=by
      by_contra! v0
      apply hd0;ext i;fin_cases i
      . have:=v0 0;simp;omega
      . have:=v0 1;simp;omega
    obtain ⟨i,hi⟩:=hex
    have hle : z9 i 1≤d:=fun j=>by
      by_cases hj : j=i
      . subst hj;rw [ZC];omega
      . rw [ZR hj];exact Z4 _
    have v1 : z6 d (P.coeff d) =
        z6 (d - z9 i 1) (P.coeff d)*z0 i:=by
      rw [z0,zK,mul_one,tsub_add_cancel_of_le hle]
    rw [v1]
    refine zE _ _ (zJ ?_)
    fin_cases i <;> simp
lemma qH {K : Type} [Field K] (k : ℕ) (P : P2 K) :
    P ∈ qA K^k ↔ ∀ d : Fin 2 →₀ ℕ,d.degree<k→z4 d P=0:=by
  induction k generalizing P with
  | zero=>simp
  | succ k ih =>
    constructor
    . intro hP
      rw [pow_succ] at hP
      refine z06 hP (fun a ha b hb d hd=>?_) (fun x y hx hy d hd=>?_)
      . rw [zG]
        refine zl fun pq hpq=>?_
        have v3 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;have v2 : pq.1.degree+pq.2.degree=d.degree:=by rw [← map_add,v3]
        by_cases hp1 : pq.1.degree<k
        . rw [(ih a).mp ha pq.1 hp1,zero_mul]
        . have hq0 : pq.2=0:=by
            ext i;have:=q6 pq.2 i
            simp only [yR,Pi.zero_apply];omega
          have hb0:=qG.mp hb;rw [Yd] at hb0;rw [hq0,hb0,mul_zero]
      . rw [y1,hx d hd,hy d hd,add_zero]
    . intro hP
      rw [P.as_sum]
      refine yU _ fun d hd=>?_
      have hge : k+1≤d.degree:=by
        by_contra! hlt
        exact ze.mp hd (hP d hlt)
      have hex : ∃ i : Fin 2,0<d i:=by
        by_contra! v0
        have : d.degree=0:=by rw [q5];have:=v0 0;have:=v0 1;omega
        omega
      obtain ⟨i,hi⟩:=hex
      have hle : z9 i 1≤d:=fun j=>by
        by_cases hj : j=i
        . subst hj;rw [ZC];omega
        . rw [ZR hj];exact Z4 _
      have v1 : z6 d (P.coeff d) =
          z6 (d - z9 i 1) (P.coeff d)*z0 i:=by
        rw [z0,zK,mul_one,tsub_add_cancel_of_le hle]
      rw [v1,pow_succ]
      refine yG ?_ (zJ (by fin_cases i <;> simp))
      rw [ih];intro e he;rw [zj]
      split_ifs with heq
      . subst heq
        have v2 : (d - z9 i 1).degree+1=d.degree:=by
          have:=congrArg Z8 (tsub_add_cancel_of_le hle)
          rw [map_add,yT] at this;exact this
        omega
      . rfl
lemma qI {R : Type*} [CommRing R] {I J M : Ideal R}
    (hI : I.FG) (hM : M≤z05 ⊥) (hle : I≤J ⊔ M*I) : I≤J :=
  Submodule.le_of_le_smul_of_le_jacobson_bot hI hM (by simpa [smul_eq_mul] using hle)
lemma qJ {K : Type} [Field K] {I : Ideal (S2 K)}
    [Module.Finite K (S2 K ⧸ I)] :
    qz K^(z8 K (S2 K ⧸ I))≤I:=by
  let μ:=z8 K (S2 K ⧸ I)
  let N : ℕ→Submodule K (S2 K ⧸ I):=fun k =>
    Submodule.map (Ideal.Quotient.mkₐ K I).toLinearMap ((qz K^k).restrictScalars K)
  have v2 : ∀ k,N (k+1)≤N k:=fun k =>
    Submodule.map_mono fun _ hx=>ya (Nat.le_succ k) hx
  have hex : ∃ k≤μ,N (k+1)=N k:=by
    by_contra! hne
    have hlt : ∀ k≤μ,z8 K (N (k+1))<z8 K (N k):=fun k hk =>
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (v2 k) (hne k hk))
    have v4 : ∀ k≤μ+1,z8 K (N k)+k≤μ:=fun k hk=>by
      induction k with
      | zero=>simp only [add_zero];exact Submodule.finrank_le (N 0)
      | succ k ih=>have:=ih (by omega);have:=hlt k (by omega);omega
    have:=v4 (μ+1) le_rfl;omega
  obtain ⟨k,v0,v6⟩:=hex
  have hle : qz K^k≤I ⊔ qz K*(qz K^k):=by
    intro x hx;have v1 : Ideal.Quotient.mk I x ∈ N (k+1):=by rw [v6];exact ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hyx⟩:=v1;have v3 : x - y ∈ I:=Ideal.Quotient.eq.mp hyx.symm;have v5 : qz K^(k+1)=qz K*qz K^k:=by rw [pow_succ']
    rw [v5] at hy;have : x=(x - y)+y:=by ring
    rw [this];exact yV v3 hy
  exact (ya v0).trans
    (qI (qE.pow) qD hle)
noncomputable def qK {K : Type} [Field K] (M : ℕ) (f : S2 K) : P2 K :=
  ∑ i ∈ range M,∑ j ∈ range (M - i),
    z6 (q0 i j) (z5 (q0 i j) f)
lemma qL {K : Type} [Field K] (M : ℕ) (f : S2 K) (d : Fin 2 →₀ ℕ) :
    z4 d (qK M f)=if d.degree<M then z5 d f else 0:=by
  rw [qK];simp only [Z0,zj]
  by_cases hd : d.degree<M
  . rw [if_pos hd]
    rw [q5] at hd;rw [zz (d 0)]
    . rw [zz (d 1)]
      . rw [if_pos (q1 d).symm,← q1 d]
      . intro j _ hjd
        rw [if_neg];intro heq;apply hjd;simpa using congrArg (fun e : Fin 2 →₀ ℕ=>e 1) heq
      . intro v0;exfalso;apply v0;rw [zV];omega
    . intro i _ hid
      refine zl fun j _=>?_
      rw [if_neg];intro heq;apply hid;simpa using congrArg (fun e : Fin 2 →₀ ℕ=>e 0) heq
    . intro v0;exfalso;apply v0;rw [zV];omega
  . rw [if_neg hd]
    rw [q5] at hd
    refine zl fun i hi=>zl fun j hj=>?_
    rw [if_neg];intro heq;have h0 : i=d 0:=by simpa using congrArg (fun e : Fin 2 →₀ ℕ=>e 0) heq
    have h1 : j=d 1:=by simpa using congrArg (fun e : Fin 2 →₀ ℕ=>e 1) heq
    rw [zV] at hi hj;omega
lemma qM {K : Type} [Field K] (M : ℕ) (f : S2 K) :
    f - (qK M f : S2 K) ∈ qz K^M:=by
  rw [qF];intro d hd;rw [map_sub,zw,qL,if_pos hd,sub_self]
noncomputable def qN (k : ℕ) : Finset (ℕ × ℕ) :=
  (range k ×ˢ range k).filter (fun p=>p.1+p.2<k)
lemma qO (k : ℕ) : (qN k).card=k*(k+1) / 2:=by
  induction k with
  | zero=>simp [qN]
  | succ k ih =>
    have v1 : qN (k+1) =
        qN k ∪ (range (k+1)).image (fun i=>(i,k - i)):=by
      ext ⟨i,j⟩
      simp only [qN,Finset.mem_union,zc,ZS,
        zV,yb,Prod.mk.injEq]
      constructor
      . rintro ⟨⟨hi,hj⟩,hij⟩
        by_cases hlt : i+j<k
        . exact Or.inl ⟨⟨by omega,by omega⟩,hlt⟩
        . exact Or.inr ⟨i,by omega,rfl,by omega⟩
      . rintro (⟨⟨hi,hj⟩,hij⟩ | ⟨a,ha,rfl,rfl⟩)
        . exact ⟨⟨by omega,by omega⟩,by omega⟩
        . exact ⟨⟨by omega,by omega⟩,by omega⟩
    have v2 : Disjoint (qN k) ((range (k+1)).image (fun i=>(i,k - i))):=by
      rw [Finset.disjoint_left];intro ⟨i,j⟩ h1 h2;simp only [qN,zc,ZS,zV] at h1;simp only [yb,zV,Prod.mk.injEq] at h2;obtain ⟨a,ha,rfl,rfl⟩:=h2;omega
    have v0 : Zj (fun i : ℕ=>(i,k - i)):=fun a b h=>(Prod.mk.inj h).1
    rw [v1,Finset.card_union_of_disjoint v2,Finset.card_image_of_injective _ v0,
      z01,ih]
    obtain ⟨m,hm⟩:=even_iff_two_dvd.mp (yH k);have h2' : (k+1)*(k+1+1)=2*(m+(k+1)):=by linarith
    rw [hm,h2'];omega
noncomputable def qP {K : Type} [Field K] (k : ℕ) :
    (P2 K ⧸ (qA K^k).restrictScalars K) ≃ₗ[K] (qN k→K):=by
  let f : P2 K →ₗ[K] (qN k→K) :=
    { toFun:=fun P p=>z4 (q0 p.1.1 p.1.2) P
      map_add':=fun P Q=>by ext p;simp
      map_smul':=fun c P=>by ext p;simp }
  have v1 : yI f=(qA K^k).restrictScalars K:=by
    ext P
    simp only [ZK,yW,qH,f]
    constructor
    . intro h d hd
      have v0 : (d 0,d 1) ∈ qN k:=by
        simp only [qN,zc,ZS,zV];rw [q5] at hd;exact ⟨⟨by omega,by omega⟩,hd⟩
      have h0:=congrFun h ⟨(d 0,d 1),v0⟩;simpa only [Ye,AddHom.coe_mk,Pi.zero_apply,← q1 d] using h0
    . intro h
      ext ⟨⟨i,j⟩,hp⟩
      simp only [Ye,AddHom.coe_mk,Pi.zero_apply];apply h;simp only [qN,zc,ZS,zV] at hp;rw [q5,mkExp_zero,mkExp_one];exact hp.2
  have v2 : yp f:=fun v=>by
    refine ⟨∑ p ∈ (qN k).attach,z6 (q0 p.1.1 p.1.2) (v p),?_⟩
    ext ⟨⟨i,j⟩,hp⟩
    simp only [f,Ye,AddHom.coe_mk,Z0,zj];rw [zz ⟨(i,j),hp⟩]
    . simp
    . intro q _ hq
      rw [if_neg];intro heq;apply hq;apply Subtype.ext;apply Zh
      . simpa using congrArg (fun e : Fin 2 →₀ ℕ=>e 0) heq
      . simpa using congrArg (fun e : Fin 2 →₀ ℕ=>e 1) heq
    . intro v3;exact (v3 (Finset.mem_attach _ _)).elim
  exact (yX _ _ v1.symm).trans (f.quotKerEquivOfSurjective v2)
lemma qQ {K : Type} [Field K] (k : ℕ) :
    z8 K (P2 K ⧸ qA K^k)=k*(k+1) / 2:=by
  have v0 : z8 K (P2 K ⧸ qA K^k) =
      z8 K (P2 K ⧸ (qA K^k).restrictScalars K):=rfl
  rw [v0,(qP (K:=K) k).finrank_eq,Module.finrank_pi,Fintype.card_coe,
    qO]
lemma qR {K : Type} [Field K] (k : ℕ) :
    Module.Finite K (P2 K ⧸ qA K^k) :=
  Module.Finite.equiv (qP (K:=K) k).symm
noncomputable def qS {K : Type} [Field K] (Q : P2 K) : ℕ :=
  ((Q : S2 K).order).toNat
lemma qT {K : Type} [Field K] {Q : P2 K} (hQ : Q≠0) :
    (qS Q : ENat)=(Q : S2 K).order:=by
  have hne : (Q : S2 K)≠0:=by
    intro h;apply hQ;ext d;simpa [zw] using congrArg (z5 d) h
  exact z07 (mt Zk.mp hne)
lemma qU {K : Type} [Field K] {Q : P2 K} (hQ : Q≠0) :
    Q ∈ qA K^qS Q:=by
  rw [qH];intro d hd
  have hlt : (d.degree : ENat)<(Q : S2 K).order:=by
    rw [← qT hQ];exact ZA.mpr hd
  simpa [zw] using qs hlt
lemma qV {K : Type} [Field K] {Q : P2 K} (hQ : Q≠0) :
    zf (qS Q) Q≠0:=by
  by_contra v0
  have hle : ((qS Q+1 : ℕ) : ENat)≤(Q : S2 K).order:=by
    apply yQ;intro d hd;have hlt : d.degree<qS Q+1:=ZA.mp hd;rw [zw]
    by_cases heq : d.degree=qS Q
    . have hc:=congrArg (z4 d) v0
      rw [zm,if_pos heq,zQ] at hc;exact hc
    . exact (qH (qS Q) Q).mp (qU hQ) d (by omega)
  rw [← qT hQ] at hle;have : qS Q+1≤qS Q:=Yf.mp hle;omega
lemma qW {K : Type} [Field K] {Q : P2 K} (hQ : Q≠0) {k : ℕ}
    (hk : qS Q≤k) (H : P2 K) :
    H*Q ∈ qA K^k ↔ H ∈ qA K^(k - qS Q):=by
  constructor
  . intro hHQ
    by_contra v0
    have hH : H≠0:=by rintro rfl;exact v0 (Yx _)
    have hb_lt : qS H<k - qS Q:=by
      by_contra! hge
      exact v0 (ya hge (qU hH))
    have v5 : zf (qS H) H *
        zf (qS Q) Q≠0 :=
      mul_ne_zero (qV hH) (qV hQ)
    have hex : ∃ d : Fin 2 →₀ ℕ,z4 d
        (zf (qS H) H *
         zf (qS Q) Q)≠0:=by
      by_contra! v2;apply v5;ext d;exact v2 d
    obtain ⟨d,hd⟩:=hex
    have v9 : (zf (qS H) H *
        zf (qS Q) Q).IsHomogeneous (qS H+qS Q) :=
      (Zu _ _).mul
        (Zu _ _)
    have v3 : d.degree=qS H+qS Q:=by
      by_contra hne;exact hd (v9.coeff_eq_zero hne)
    have v4 : z4 d (H*Q) =
        z4 d (zf (qS H) H *
          zf (qS Q) Q):=by
      rw [zG,zG]
      refine zp rfl fun pq hpq=>?_
      have v6 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq
      have hdeg : pq.1.degree+pq.2.degree=qS H+qS Q:=by
        rw [← map_add,v6,v3]
      by_cases h1 : pq.1.degree=qS H
      . have h2 : pq.2.degree=qS Q:=by omega
        rw [zm,if_pos h1,
            zm,if_pos h2]
      . by_cases v8 : pq.1.degree<qS H
        . have hz1:=(qH (qS H) H).mp (qU hH) pq.1 v8
          rw [hz1,zero_mul,zm,if_neg h1,zero_mul]
        . have v7 : pq.2.degree<qS Q:=by omega
          have hz2:=(qH (qS Q) Q).mp (qU hQ) pq.2 v7;rw [hz2,mul_zero,zm,if_neg h1,zero_mul]
    have v1:=(qH k (H*Q)).mp hHQ d (by omega)
    rw [v4] at v1;exact hd v1
  . intro hH
    have : k=(k - qS Q)+qS Q:=by omega
    rw [this,pow_add];exact yG hH (qU hQ)
lemma qX {K : Type} [Field K] {Q₁ : P2 K} (hQ₁ : Q₁≠0) {k : ℕ}
    (hk : qS Q₁≤k) :
    z8 K (P2 K ⧸ (zd {Q₁} ⊔ qA K^k)) +
      (k - qS Q₁)*(k - qS Q₁+1) / 2=k*(k+1) / 2:=by
  let I:=qA K^k;let J:=zd {Q₁} ⊔ I;have : Module.Finite K (P2 K ⧸ I):=qR k
  let v1 : (P2 K ⧸ (qA K^(k - qS Q₁)).restrictScalars K) →ₗ[K] (P2 K ⧸ I) :=
    YC ((qA K^(k - qS Q₁)).restrictScalars K)
      ((Ideal.Quotient.mkₐ K I).toLinearMap.comp (z0R K Q₁))
      (fun H hH=>by
        simp only [ZK,YD,z0S,
          yq,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
        exact (qW hQ₁ hk H).mpr hH)
  have v2 : ∀ H : P2 K,v1 (Submodule.Quotient.mk H)=Ideal.Quotient.mk I (H*Q₁) :=
    fun _=>rfl
  have v7 : Zj v1:=by
    rw [← z0T,z0U];intro x hx;obtain ⟨H,rfl⟩:=YE _ x;rw [ZK,YF,v2,Ideal.Quotient.eq_zero_iff_mem] at hx;exact (Submodule.Quotient.mk_eq_zero _).mpr ((qW hQ₁ hk H).mp hx)
  let v0 : Submodule K (P2 K ⧸ I):=z0V v1
  have v5 : v0=Submodule.map (Ideal.Quotient.mkₐ K I).toLinearMap (J.restrictScalars K):=by
    ext x
    obtain ⟨H,rfl⟩:=Ideal.Quotient.mk_surjective x
    simp only [v0,z0W,z0X,yW,
      yq,Ideal.Quotient.mkₐ_eq_mk]
    constructor
    . rintro ⟨y,hy⟩
      obtain ⟨A,rfl⟩:=YE _ y;rw [YF,v2] at hy;exact ⟨A*Q₁,z08 (yc.mpr ⟨A,by ring⟩),hy⟩
    . rintro ⟨y,hyJ,hyH⟩
      rw [z09] at hyJ;obtain ⟨a,ha,b,hb,rfl⟩:=hyJ;obtain ⟨c,rfl⟩:=yc.mp ha
      refine ⟨Submodule.Quotient.mk c,?_⟩
      rw [v2,← hyH,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero,mul_comm]
  have v4 : ((P2 K ⧸ I) ⧸ v0) ≃ₗ[K] (P2 K ⧸ J):=by
    let π : (P2 K ⧸ I) →ₗ[K] (P2 K ⧸ J) :=
      YC (I.restrictScalars K) (Ideal.Quotient.mkₐ K J).toLinearMap
        (fun x hx=>by
          simp only [ZK,yq,Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem]
          exact yY hx)
    have hπ_surj : yp π:=fun z=>by
      obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z;exact ⟨Ideal.Quotient.mk I x,rfl⟩
    have hπ_ker : yI π=v0:=by
      rw [v5]
      ext z
      obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z
      simp only [ZK,z0X,yW,
        yq,Ideal.Quotient.mkₐ_eq_mk]
      change Ideal.Quotient.mk J x=0 ↔ ∃ y ∈ J,Ideal.Quotient.mk I y=Ideal.Quotient.mk I x;rw [Ideal.Quotient.eq_zero_iff_mem]
      constructor
      . intro hx;exact ⟨x,hx,rfl⟩
      . rintro ⟨y,hyJ,hyx⟩
        have v6 : x - y ∈ I:=Ideal.Quotient.eq.mp hyx.symm;have : x=y+(x - y):=by ring
        rw [this];exact Zy _ hyJ (yY v6)
    exact (yX _ _ hπ_ker.symm).trans (π.quotKerEquivOfSurjective hπ_surj)
  have v3:=z0Y v0
  have v8 : z8 K (P2 K ⧸ (qA K^(k - qS Q₁)).restrictScalars K) =
      (k - qS Q₁)*(k - qS Q₁+1) / 2:=qQ (k - qS Q₁)
  rw [v4.finrank_eq,LinearEquiv.finrank_eq (LinearEquiv.ofInjective v1 v7).symm,
    qQ k,v8] at v3
  exact v3
lemma qY {K : Type} [Field K] (P₁ P₂ : P2 K) (k : ℕ)
    (hm : qz K^k≤zd {(P₁ : S2 K),(P₂ : S2 K)}) :
    z8 K (S2 K ⧸ zd {(P₁ : S2 K),(P₂ : S2 K)}) =
      z8 K (P2 K ⧸ (zd {P₁,P₂} ⊔ qA K^k)):=by
  let IS : Ideal (S2 K):=zd {(P₁ : S2 K),(P₂ : S2 K)};let JP : Ideal (P2 K):=zd {P₁,P₂} ⊔ qA K^k
  let φ : P2 K →ₗ[K] (S2 K ⧸ IS) :=
    (Ideal.Quotient.mkₐ K IS).toLinearMap.comp (MvPolynomial.coeToMvPowerSeries.algHom K).toLinearMap
  have v3 : yp φ:=fun z=>by
    obtain ⟨f,rfl⟩:=Ideal.Quotient.mk_surjective z
    refine ⟨qK k f,?_⟩
    change Ideal.Quotient.mk IS (qK k f : S2 K)=Ideal.Quotient.mk IS f;rw [Ideal.Quotient.eq];have v1:=qM k f;have : (qK k f : S2 K) - f=-(f - (qK k f : S2 K)):=by ring
    rw [this];exact z0a _ (hm v1)
  have v2 : yI φ=JP.restrictScalars K:=by
    ext P
    simp only [ZK,yW,φ,YD,
      yq,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
    change (P : S2 K) ∈ IS ↔ P ∈ JP
    constructor
    . intro hP
      dsimp only [IS] at hP;rw [ZT] at hP;obtain ⟨a,b,hab⟩:=hP;let a':=qK k a;let b':=qK k b
      have v4 : P - (a'*P₁+b'*P₂) ∈ qA K^k:=by
        rw [qH];intro d hd
        have h1 : (P : S2 K) - ((a'*P₁+b'*P₂ : P2 K) : S2 K) =
            (a - (a' : S2 K))*(P₁ : S2 K)+(b - (b' : S2 K))*(P₂ : S2 K):=by
          rw [← hab];push_cast;ring
        have v0 : (P : S2 K) - ((a'*P₁+b'*P₂ : P2 K) : S2 K) ∈ qz K^k:=by
          rw [h1];exact Zy _ (ZN _ _ (qM k a))
            (ZN _ _ (qM k b))
        have hz:=(qF k _).mp v0 d hd;rw [map_sub,zw,zw] at hz;simpa only [yJ] using hz
      have : P=(a'*P₁+b'*P₂)+(P - (a'*P₁+b'*P₂)):=by ring
      rw [this];exact yV (ZT.mpr ⟨a',b',rfl⟩) v4
    . intro hP
      dsimp only [JP] at hP;rw [z09] at hP;obtain ⟨u,hu,v,hv,rfl⟩:=hP;rw [z03]
      refine Zy _ ?_ ?_
      . rw [ZT] at hu
        obtain ⟨a,b,rfl⟩:=hu;rw [z03,ym,ym];exact ZT.mpr ⟨(a : S2 K),(b : S2 K),rfl⟩
      . refine hm ?_
        rw [qF];intro d hd;rw [zw];exact (qH k v).mp hv d hd
  let e : (P2 K ⧸ JP.restrictScalars K) ≃ₗ[K] (S2 K ⧸ IS) :=
    (yX _ _ v2.symm).trans (φ.quotKerEquivOfSurjective v3)
  exact e.symm.finrank_eq
lemma qZ {K : Type} [Field K] : (qA K).IsPrime:=by
  have v0 : RingHom.ker (Zi (σ:=Fin 2) (R:=K))=qA K:=by
    ext P;exact qG.symm
  rw [← v0];exact (RingHom.ker_isMaximal_of_surjective _ (fun c=>⟨z1 c,by simp⟩)).isPrime
lemma Q0 {K : Type} [Field K] {G : S2 K} (hG : G≠0) {M : ℕ}
    (ha : G.order.toNat<M) :
    let P:=qK M G
    P≠0∧qS P=G.order.toNat ∧
    zf G.order.toNat P =
      zf G.order.toNat (qK (G.order.toNat+1) G):=by
  intro P;have hnt : G.order≠⊤:=mt Zk.mp hG;have v0 : (G.order.toNat : ENat)=G.order:=z07 hnt
  have v1 : ∀ d : Fin 2 →₀ ℕ,d.degree<M→z4 d P=z5 d G :=
    fun d hd=>by rw [qL,if_pos hd]
  have v2 : (G.order.toNat : ENat)≤(P : S2 K).order:=by
    apply yQ;intro d hd;have hlt : d.degree<G.order.toNat:=ZA.mp hd;rw [zw,v1 d (by omega)]
    exact qs (by rw [← v0];exact ZA.mpr hlt)
  have v4 : ∃ d : Fin 2 →₀ ℕ,d.degree=G.order.toNat∧z5 d G≠0:=by
    by_contra! v3
    have hle : ((G.order.toNat+1 : ℕ) : ENat)≤G.order:=by
      apply yQ;intro d hd;have hlt : d.degree<G.order.toNat+1:=ZA.mp hd
      by_cases heq : d.degree=G.order.toNat
      . exact v3 d heq
      . exact qs (by rw [← v0];exact ZA.mpr (by omega))
    rw [← v0] at hle;have : G.order.toNat+1≤G.order.toNat:=Yf.mp hle;omega
  obtain ⟨d₀,hd₀_deg,hd₀_ne⟩:=v4
  have v7 : P≠0:=by
    intro hz;apply hd₀_ne
    have:=congrArg (z4 d₀) hz
    rw [v1 d₀ (by omega),zQ] at this
    exact this
  have v5 : (P : S2 K).order≤(G.order.toNat : ENat):=by
    rw [← hd₀_deg];exact z0b (by rw [zw,v1 d₀ (by omega)];exact hd₀_ne)
  have v6 : (P : S2 K).order=(G.order.toNat : ENat):=le_antisymm v5 v2
  refine ⟨v7,by rw [qS,v6];simp,?_⟩
  ext d
  rw [zm,zm]
  split_ifs with hd
  . rw [qL,if_pos (by omega),qL,if_pos (by omega)]
  . rfl
lemma Q1 {K : Type} [Field K] {h V : P2 K} {a : ℕ} (ha : 1≤a)
    (v1 : h.IsHomogeneous 1) (v3 : h≠0) (_hV_ne : V≠0)
    (v4 : (h*V).IsHomogeneous a) : V.IsHomogeneous (a - 1):=by
  intro d hd
  by_contra hne
  have hd' : d.degree≠a - 1:=by intro heq;apply hne;rw [Yy,Finsupp.sum];simpa [yy] using heq
  have v8 : zf d.degree V≠0:=fun hz=>by
    have:=congrArg (z4 d) hz
    rw [zm,if_pos rfl,zQ] at this;exact hd this
  have v9:=mul_ne_zero v3 v8
  have hex : ∃ e,z4 e (h*zf d.degree V)≠0:=by
    by_contra! v2;apply v9;ext e;exact v2 e
  obtain ⟨e,he⟩:=hex
  have v5 : (h*zf d.degree V).IsHomogeneous (1+d.degree) :=
    v1.mul (Zu d.degree V)
  have he_deg : e.degree=1+d.degree:=by
    by_contra v0;exact he (v5.coeff_eq_zero v0)
  have hce : z4 e (h*V) =
      z4 e (h*zf d.degree V):=by
    rw [zG,zG]
    refine zp rfl fun pq hpq=>?_
    have v7 : pq.1+pq.2=e:=HasAntidiagonal.mem_antidiagonal.mp hpq
    by_cases hp1 : pq.1.degree=1
    . have hp2 : pq.2.degree=d.degree:=by
        have : pq.1.degree+pq.2.degree=e.degree:=by rw [← map_add,v7]
        omega
      rw [zm,if_pos hp2]
    . rw [v1.coeff_eq_zero hp1,zero_mul,zero_mul]
  have v6 : z4 e (h*V)≠0:=hce ▸ he
  have he_a : e.degree=a:=by
    by_contra v0;exact v6 (v4.coeff_eq_zero v0)
  omega
lemma Q2 {K : Type} [Field K] {h : P2 K}
    (v3 : h.IsHomogeneous 1) (v4 : h≠0) :
    ∃ j : Fin 2,∀ r : ℕ,¬ (h ∣ z0 j^r):=by
  have v6 : h=z1 (h.coeff (q0 1 0))*z0 0 +
      z1 (h.coeff (q0 0 1))*z0 1:=by
    ext d
    rw [y1,Zl,Zl,
      yZ,yZ]
    by_cases h1 : d.degree=1
    . rw [q5] at h1
      have v5 : (d 0=1∧d 1=0)∨(d 0=0∧d 1=1):=by omega
      rcases v5 with ⟨h0,h1'⟩ | ⟨h0,h1'⟩
      . have hd0 : d=q0 1 0:=by rw [q1 d,h0,h1']
        have hs0 : z9 (0 : Fin 2) 1=d:=by rw [hd0];simp [q0]
        have hs1 : z9 (1 : Fin 2) (1 : ℕ)≠d:=by
          intro heq;have:=congrArg (fun e : Fin 2 →₀ ℕ=>e 0) heq;simp [h0] at this
        rw [if_pos hs0,if_neg hs1,hd0];ring
      . have hd1 : d=q0 0 1:=by rw [q1 d,h0,h1']
        have hs1 : z9 (1 : Fin 2) (1 : ℕ)=d:=by rw [hd1];simp [q0]
        have hs0 : z9 (0 : Fin 2) 1≠d:=by
          intro heq;have:=congrArg (fun e : Fin 2 →₀ ℕ=>e 1) heq;simp [h1'] at this
        rw [if_neg hs0,if_pos hs1,hd1];ring
    . have hs0 : z9 (0 : Fin 2) 1≠d:=by
        intro heq;apply h1;rw [← heq,yT]
      have hs1 : z9 (1 : Fin 2) (1 : ℕ)≠d:=by
        intro heq;apply h1;rw [← heq,yT]
      rw [v3.coeff_eq_zero h1,if_neg hs0,if_neg hs1];ring
  let α:=h.coeff (q0 1 0);let β:=h.coeff (q0 0 1);have v2 : h=z1 α*z0 0+z1 β*z0 1:=v6
  by_cases hα : α≠0
  . refine ⟨1,fun r ⟨q,hq⟩=>?_⟩
    have v0:=congrArg (zg ![-β,α]) hq;simp only [map_pow,Z1,zs,zn,map_mul] at v0
    have v1 : zg ![-β,α] h=0:=by
      rw [v2]
      simp only [map_add,map_mul,ZD,Z1,
        zn,zs]
      ring
    rw [v1,zero_mul] at v0;exact hα (eq_zero_of_pow_eq_zero v0)
  . push Not at hα
    have hβ : β≠0:=by
      intro hβ0;apply v4;rw [v2,hα,hβ0];simp
    refine ⟨0,fun r ⟨q,hq⟩=>?_⟩
    have v0:=congrArg (zg ![1,0]) hq;simp only [map_pow,Z1,zn,one_pow,map_mul] at v0
    have v1 : zg ![1,0] h=0:=by
      rw [v2,hα]
      simp only [map_zero,zero_mul,zero_add,map_mul,ZD,Z1,
        zs,zn,mul_zero]
    rw [v1,zero_mul] at v0;exact one_ne_zero v0
lemma Q3 {R K : Type*} [Field K] [CommRing R] [Algebra K R]
    {I J : Ideal R} (hIJ : I≤J) [Module.Finite K (R ⧸ I)] : Module.Finite K (R ⧸ J):=by
  let f : (R ⧸ I) →ₗ[K] (R ⧸ J) :=
    { toFun:=Ideal.Quotient.factor hIJ
      map_add':=fun x y=>map_add _ x y
      map_smul':=fun c x=>by
        induction x using Quotient.inductionOn' with
        | _ r =>
          change Ideal.Quotient.mk J (c • r)=c • Ideal.Quotient.mk J r
          exact map_smul (Ideal.Quotient.mkₐ K J) c r }
  exact Module.Finite.of_surjective f (Ideal.Quotient.factor_surjective hIJ)
lemma Q4 {R K : Type*} [Field K] [CommRing R] [Algebra K R]
    {I J : Ideal R} (hIJ : I≤J) [Module.Finite K (R ⧸ I)] :
    z8 K (R ⧸ J)≤z8 K (R ⧸ I):=by
  let f : (R ⧸ I) →ₗ[K] (R ⧸ J) :=
    { toFun:=Ideal.Quotient.factor hIJ
      map_add':=fun x y=>map_add _ x y
      map_smul':=fun c x=>by
        induction x using Quotient.inductionOn' with
        | _ r =>
          change Ideal.Quotient.mk J (c • r)=c • Ideal.Quotient.mk J r
          exact map_smul (Ideal.Quotient.mkₐ K J) c r }
  exact z10 (f:=f) (Ideal.Quotient.factor_surjective hIJ)
set_option maxHeartbeats 800000 in
lemma Q5 {K : Type} [Field K] {Q₁ Q₂ : P2 K}
    (hQ₁ : Q₁≠0) (hQ₂ : Q₂≠0) (hcop : IsRelPrime Q₁ Q₂)
    (ha₁ : 1≤qS Q₁) (ha₂ : 1≤qS Q₂)
    {M : ℕ} (hmQ : qz K^M≤zd {(Q₁ : S2 K),(Q₂ : S2 K)}) :
    let a₁:=qS Q₁;let a₂:=qS Q₂;let μ:=z8 K (S2 K ⧸ zd {(Q₁ : S2 K),(Q₂ : S2 K)})
    a₁*a₂≤μ ∧
      ((∃ h V₁ V₂ : P2 K,h.IsHomogeneous 1∧h≠0 ∧
        zf a₁ Q₁=h*V₁ ∧
        zf a₂ Q₂=h*V₂)→a₁*a₂+1≤μ):=by
  intro a₁ a₂ μ;have : (qA K).IsPrime:=qZ;let v1:=Localization.AtPrime (qA K);let ι : P2 K →+* v1:=algebraMap (P2 K) v1;let v0 : Ideal v1:=zR ι (qA K)
  have vw : v0≤z05 ⊥:=by
    intro x hx;rw [z0N];intro y;dsimp only [v0] at hx;rw [IsLocalization.mem_map_algebraMap_iff (qA K).primeCompl v1] at hx;obtain ⟨⟨⟨p,hp⟩,⟨s,hs⟩⟩,hxs⟩:=hx;obtain ⟨⟨q,⟨t,ht⟩⟩,hy⟩:=IsLocalization.surj (qA K).primeCompl y;have hst : s*t ∈ (qA K).primeCompl:=(qA K).primeCompl.mul_mem hs ht
    have vK : s*t+p*q ∈ (qA K).primeCompl:=by
      intro v3;have : s*t=(s*t+p*q) - p*q:=by ring
      exact hst (this ▸ Yg _ v3 (ZN q _ hp))
    have vL : x*ι s=ι p:=hxs;have hy' : y*ι t=ι q:=hy
    have heq : (x*y+1)*ι (s*t)=ι (s*t+p*q):=by
      simp only [map_add,map_mul]
      calc (x*y+1)*(ι s*ι t)=ι s*ι t+(x*ι s)*(y*ι t):=by ring
        _=ι s*ι t+ι p*ι q:=by rw [vL,hy']
    have hu1 : IsUnit (ι (s*t+p*q)):=IsLocalization.map_units v1 ⟨_,vK⟩;rw [← heq] at hu1;exact isUnit_of_mul_isUnit_left hu1
  have vb : ∀ (k : ℕ) (s : P2 K),s ∈ (qA K).primeCompl →
      ∃ t : P2 K,s*t - 1 ∈ qA K^k:=fun k s hs=>by
    have hc : Zi s≠0:=fun h0=>hs (qG.mpr h0);let u : P2 K:=1 - z1 (Zi s)⁻¹*s;have hu : u ∈ qA K:=by rw [qG];simp [u,hc]
    refine ⟨z1 (Zi s)⁻¹*∑ j ∈ range k,u^j,?_⟩
    have vs : (1 - u)*∑ j ∈ range k,u^j=1 - u^k:=by have h:=geom_sum_mul u k;linear_combination -h
    have hsu : z1 (Zi s)⁻¹*s=1 - u:=by simp [u]
    have h1 : s*(z1 (Zi s)⁻¹*∑ j ∈ range k,u^j) - 1=-(u^k):=by
      calc _=(z1 (Zi s)⁻¹*s)*(∑ j ∈ range k,u^j) - 1:=by ring
        _=(1 - u)*(∑ j ∈ range k,u^j) - 1:=by rw [hsu]
        _=(1 - u^k) - 1:=by rw [vs]
        _=-(u^k):=by ring
    rw [h1];exact z0a _ (YG hu k)
  have v6 : ∀ (J : Ideal (P2 K)) (k : ℕ),
      Nonempty ((v1 ⧸ (zR ι J ⊔ v0^k)) ≃ₗ[K] (P2 K ⧸ (J ⊔ qA K^k))):=by
    intro J k;have vi : v0^k=zR ι (qA K^k):=by dsimp only [v0];rw [yF]
    have ve : zR ι J ⊔ v0^k=zR ι (J ⊔ qA K^k):=by
      rw [vi,z0c]
    let ψ : P2 K →ₗ[K] (v1 ⧸ (zR ι J ⊔ v0^k)) :=
      (Ideal.Quotient.mkₐ K _).toLinearMap.comp (IsScalarTower.toAlgHom K (P2 K) v1).toLinearMap
    have V0 : yp ψ:=fun z=>by
      obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z;obtain ⟨⟨p,⟨s,hs⟩⟩,hx⟩:=IsLocalization.surj (qA K).primeCompl x;obtain ⟨t,ht⟩:=vb k s hs
      refine ⟨p*t,?_⟩
      change Ideal.Quotient.mk _ (ι (p*t))=Ideal.Quotient.mk _ x;rw [Ideal.Quotient.eq]
      have vd : ι (p*t) - x=x*ι (s*t - 1):=by
        calc ι (p*t) - x=ι p*ι t - x:=by rw [map_mul]
          _=(x*ι s)*ι t - x:=by rw [← hx]
          _=x*(ι s*ι t - 1):=by ring
          _=x*ι (s*t - 1):=by simp
      rw [vd,vi];exact yY (zE _ x (yD ι ht))
    have vF : yI ψ=(J ⊔ qA K^k).restrictScalars K:=by
      ext p
      simp only [ZK,yW,ψ,YD,
        yq,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
      change ι p ∈ zR ι J ⊔ v0^k ↔ p ∈ J ⊔ qA K^k;rw [ve,IsLocalization.mem_map_algebraMap_iff (qA K).primeCompl v1]
      constructor
      . rintro ⟨⟨⟨q,hq⟩,⟨s,hs⟩⟩,hsq⟩
        have vf : ι p*ι s=ι q:=hsq;have v5 : ι (s*p)=ι q:=by rw [map_mul,mul_comm,vf]
        rw [IsLocalization.eq_iff_exists (qA K).primeCompl v1] at v5;obtain ⟨⟨u,hu⟩,hup⟩:=v5;have hus : u*s ∈ (qA K).primeCompl:=(qA K).primeCompl.mul_mem hu hs;obtain ⟨t,ht⟩:=vb k (u*s) hus
        have h1 : p=t*(u*q) - p*((u*s)*t - 1):=by
          have : u*(s*p)=u*q:=hup;linear_combination t*this
        rw [h1];exact Yg _ (zE _ _ (zE _ _ hq))
          (zE _ _ (yY ht))
      . intro hp;exact ⟨⟨⟨p,hp⟩,1⟩,by simp [ι]⟩
    exact ⟨((yX _ _ vF.symm).trans (ψ.quotKerEquivOfSurjective V0)).symm⟩
  have vy : v0^M≤zd {ι Q₁,ι Q₂}:=by
    have vS : qA K^M≤zd {Q₁,Q₂} ⊔ qA K^(M+1):=by
      intro p hp
      have hpS : (p : S2 K) ∈ zd {(Q₁ : S2 K),(Q₂ : S2 K)}:=by
        refine hmQ ?_
        rw [qF];intro d hd;rw [zw];exact (qH M p).mp hp d hd
      rw [ZT] at hpS;obtain ⟨a,b,hab⟩:=hpS;let a':=qK (M+1) a;let b':=qK (M+1) b
      have vd : p - (a'*Q₁+b'*Q₂) ∈ qA K^(M+1):=by
        rw [qH];intro d hd
        have h1 : (p : S2 K) - ((a'*Q₁+b'*Q₂ : P2 K) : S2 K) =
            (a - (a' : S2 K))*(Q₁ : S2 K)+(b - (b' : S2 K))*(Q₂ : S2 K):=by
          rw [← hab];push_cast;ring
        have v3 : (p : S2 K) - ((a'*Q₁+b'*Q₂ : P2 K) : S2 K) ∈ qz K^(M+1):=by
          rw [h1];exact Zy _ (ZN _ _ (qM (M+1) a))
            (ZN _ _ (qM (M+1) b))
        have hz:=(qF (M+1) _).mp v3 d hd;rw [map_sub,zw,zw] at hz;simpa only [yJ] using hz
      have : p=(a'*Q₁+b'*Q₂)+(p - (a'*Q₁+b'*Q₂)):=by ring
      rw [this];exact yV (ZT.mpr ⟨a',b',rfl⟩) vd
    have vn:=Ideal.map_mono (f:=ι) vS;rw [yF,z0c,yd,YH,yF,pow_succ'] at vn
    have vW : v0.FG:=by
      classical
      refine ⟨{ι (z0 0),ι (z0 1)},?_⟩
      dsimp only [v0,qA];rw [yd,YH]
      simp
    exact qI vW.pow vw vn
  let k:=M+a₁+a₂+1;let J₁ : Ideal v1:=zd {ι Q₁};let J₁₂ : Ideal v1:=zd {ι Q₁,ι Q₂};have vh : v0^k≤J₁₂:=(ya (by omega : M≤k)).trans vy
  let Kk : Ideal v1:=(J₁ ⊔ v0^k).colon (zd {ι Q₂})
  have v4 : ∀ x : v1,x ∈ Kk ↔ x*ι Q₂ ∈ J₁ ⊔ v0^k:=fun x=>by
    dsimp only [Kk];rw [Submodule.mem_colon]
    constructor
    . intro h
      have h1:=h (ι Q₂) (zJ (Set.mem_singleton _));simpa [smul_eq_mul] using h1
    . intro hx p hp
      obtain ⟨r,rfl⟩:=yc.mp hp;have : x • (ι Q₂*r)=r*(x*ι Q₂):=by rw [smul_eq_mul];ring
      rw [this];exact zE _ r hx
  have vm : J₁ ⊔ v0^(k - a₂)≤Kk:=by
    refine sup_le (fun x hx=>(v4 x).mpr (z08 (ZN _ _ hx))) ?_
    intro x hx;rw [v4]
    have hQ₂_m : ι Q₂ ∈ v0^a₂:=by
      dsimp only [v0];rw [← yF];exact yD ι (qU hQ₂)
    have vH : k=(k - a₂)+a₂:=by omega
    rw [vH,pow_add];exact yY (yG hx hQ₂_m)
  have vD : z8 K (v1 ⧸ (J₁ ⊔ v0^k)) =
      k*(k+1) / 2 - (k - a₁)*(k - a₁+1) / 2:=by
    obtain ⟨e⟩:=v6 (zd {Q₁}) k;have hJ₁_map : zR ι (zd {Q₁})=J₁:=by rw [yd,Yh]
    rw [← hJ₁_map,e.finrank_eq];have vQ:=qX hQ₁ (by omega : a₁≤k)
    dsimp only [a₁] at *;omega
  have vY : z8 K (v1 ⧸ (J₁ ⊔ v0^(k - a₂))) =
      (k - a₂)*(k - a₂+1) / 2 - (k - a₂ - a₁)*(k - a₂ - a₁+1) / 2:=by
    obtain ⟨e⟩:=v6 (zd {Q₁}) (k - a₂);have hJ₁_map : zR ι (zd {Q₁})=J₁:=by rw [yd,Yh]
    rw [← hJ₁_map,e.finrank_eq];have vQ:=qX hQ₁ (by omega : a₁≤k - a₂)
    dsimp only [a₁,a₂] at *;omega
  have vN₁₂ : z8 K (v1 ⧸ J₁₂)=μ:=by
    have vE : J₁₂ ⊔ v0^k=J₁₂:=sup_eq_left.mpr vh;have hJ₁₂_map : zR ι (zd {Q₁,Q₂})=J₁₂:=by rw [yd,YH]
    obtain ⟨e⟩:=v6 (zd {Q₁,Q₂}) k;rw [hJ₁₂_map,vE] at e;rw [e.finrank_eq];exact (qY Q₁ Q₂ k ((ya (by omega : M≤k)).trans hmQ)).symm
  have : Module.Finite K (v1 ⧸ (J₁ ⊔ v0^k)):=by
    obtain ⟨e⟩:=v6 (zd {Q₁}) k;have hJ₁_map : zR ι (zd {Q₁})=J₁:=by rw [yd,Yh]
    rw [← hJ₁_map]
    have:=qR (K:=K) k
    have : Module.Finite K (P2 K ⧸ (zd {Q₁} ⊔ qA K^k)) :=
      Q3 (le_sup_right : qA K^k≤_)
    exact Module.Finite.equiv e.symm
  have : Module.Finite K (v1 ⧸ (J₁ ⊔ v0^(k - a₂))):=by
    obtain ⟨e⟩:=v6 (zd {Q₁}) (k - a₂);have hJ₁_map : zR ι (zd {Q₁})=J₁:=by rw [yd,Yh]
    rw [← hJ₁_map]
    have:=qR (K:=K) (k - a₂)
    have : Module.Finite K (P2 K ⧸ (zd {Q₁} ⊔ qA K^(k - a₂))) :=
      Q3 (le_sup_right : qA K^(k - a₂)≤_)
    exact Module.Finite.equiv e.symm
  let mulQ₂ : (v1 ⧸ Kk.restrictScalars K) →ₗ[K] (v1 ⧸ (J₁ ⊔ v0^k)) :=
    YC (Kk.restrictScalars K)
      ((Ideal.Quotient.mkₐ K (J₁ ⊔ v0^k)).toLinearMap.comp (z0R K (ι Q₂)))
      (fun x hx=>by
        simp only [ZK,YD,z0S,
          yq,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
        exact (v4 x).mp hx)
  have v7₂_apply : ∀ x : v1,mulQ₂ (Submodule.Quotient.mk x)=Ideal.Quotient.mk (J₁ ⊔ v0^k) (x*ι Q₂) :=
    fun _=>rfl
  have v7₂_inj : Zj mulQ₂:=by
    rw [← z0T,z0U];intro x hx;obtain ⟨r,rfl⟩:=YE _ x;rw [ZK,YF,v7₂_apply,Ideal.Quotient.eq_zero_iff_mem] at hx;exact (Submodule.Quotient.mk_eq_zero _).mpr ((v4 r).mpr hx)
  let R2 : Submodule K (v1 ⧸ (J₁ ⊔ v0^k)):=z0V mulQ₂
  have vX : ((v1 ⧸ (J₁ ⊔ v0^k)) ⧸ R2) ≃ₗ[K] (v1 ⧸ J₁₂):=by
    have vg : J₁ ⊔ v0^k≤J₁₂:=sup_le (Ideal.span_mono (by simp)) vh
    let π : (v1 ⧸ (J₁ ⊔ v0^k)) →ₗ[K] (v1 ⧸ J₁₂) :=
      YC ((J₁ ⊔ v0^k).restrictScalars K) (Ideal.Quotient.mkₐ K J₁₂).toLinearMap
        (fun x hx=>by
          simp only [ZK,yq,Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem]
          exact vg hx)
    have hπ_surj : yp π:=fun z=>by
      obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z;exact ⟨Ideal.Quotient.mk _ x,rfl⟩
    have hπ_ker : yI π=R2:=by
      ext z
      obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z;simp only [ZK,R2,z0W];change Ideal.Quotient.mk J₁₂ x=0 ↔ ∃ y,mulQ₂ y=Ideal.Quotient.mk (J₁ ⊔ v0^k) x;rw [Ideal.Quotient.eq_zero_iff_mem]
      constructor
      . intro hx
        dsimp only [J₁₂] at hx;rw [ZT] at hx;obtain ⟨a,b,rfl⟩:=hx
        refine ⟨Submodule.Quotient.mk b,?_⟩
        rw [v7₂_apply,Ideal.Quotient.eq];have : b*ι Q₂ - (a*ι Q₁+b*ι Q₂)=-(a*ι Q₁):=by ring
        rw [this];exact z0a _ (z08 (yc.mpr ⟨a,by ring⟩))
      . rintro ⟨y,hy⟩
        obtain ⟨r,rfl⟩:=YE _ y;rw [YF,v7₂_apply] at hy;have vV : x - r*ι Q₂ ∈ J₁ ⊔ v0^k:=Ideal.Quotient.eq.mp hy.symm;have : x=(x - r*ι Q₂)+r*ι Q₂:=by ring
        rw [this];exact Zy _ (vg vV) (zE _ r (zJ (by simp)))
    exact (yX _ _ hπ_ker.symm).trans (π.quotKerEquivOfSurjective hπ_surj)
  have vt : μ+z8 K (v1 ⧸ Kk)=z8 K (v1 ⧸ (J₁ ⊔ v0^k)):=by
    have v2:=z0Y R2;have vG : z8 K (v1 ⧸ Kk.restrictScalars K)=z8 K (v1 ⧸ Kk):=rfl
    rw [vX.finrank_eq,vN₁₂,
      LinearEquiv.finrank_eq (LinearEquiv.ofInjective mulQ₂ v7₂_inj).symm,vG] at v2
    exact v2
  have vT : z8 K (v1 ⧸ (J₁ ⊔ v0^k)) -
      z8 K (v1 ⧸ (J₁ ⊔ v0^(k - a₂)))=a₁*a₂:=by
    rw [vD,vY];obtain ⟨t1,ht1⟩:=even_iff_two_dvd.mp (yH k);obtain ⟨t2,ht2⟩:=even_iff_two_dvd.mp (yH (k - a₁));obtain ⟨t3,ht3⟩:=even_iff_two_dvd.mp (yH (k - a₂));obtain ⟨t4,ht4⟩:=even_iff_two_dvd.mp (yH (k - a₂ - a₁));have e1 : (2*t1 : ℤ)=k*(k+1):=by exact_mod_cast ht1.symm
    have e2 : (2*t2 : ℤ)=(k - a₁ : ℤ)*(k - a₁+1):=by
      have:=congrArg (YI (R:=ℤ)) ht2.symm
      push_cast [Za (by omega : a₁≤k)] at this;exact this
    have e3 : (2*t3 : ℤ)=(k - a₂ : ℤ)*(k - a₂+1):=by
      have:=congrArg (YI (R:=ℤ)) ht3.symm
      push_cast [Za (by omega : a₂≤k)] at this;exact this
    have e4 : (2*t4 : ℤ)=(k - a₂ - a₁ : ℤ)*(k - a₂ - a₁+1):=by
      have:=congrArg (YI (R:=ℤ)) ht4.symm
      push_cast [Za (by omega : a₁≤k - a₂),Za (by omega : a₂≤k)] at this
      exact this
    have hz' : 2*((t1 : ℤ) - t2 - (t3 - t4))=2*((a₁ : ℤ)*a₂):=by linarith
    have vM : t2≤t1:=by
      have : (k - a₁)*(k - a₁+1)≤k*(k+1):=Zv (by omega) (by omega);omega
    have vI : t4≤t3:=by
      have : (k - a₂ - a₁)*(k - a₂ - a₁+1)≤(k - a₂)*(k - a₂+1) :=
        Zv (by omega) (by omega);omega
    simp only [ht1,ht2,ht3,ht4,Nat.mul_div_right _ (by decide : 0<2)];clear*- hz' vM vI;omega
  let va : (v1 ⧸ (J₁ ⊔ v0^(k - a₂))) →ₗ[K] (v1 ⧸ Kk) :=
    { toFun:=Ideal.Quotient.factor vm
      map_add':=fun x y=>map_add _ x y
      map_smul':=fun c x=>by
        induction x using Quotient.inductionOn' with
        | _ r =>
          change Ideal.Quotient.mk Kk (c • r)=c • Ideal.Quotient.mk Kk r
          exact map_smul (Ideal.Quotient.mkₐ K Kk) c r }
  have vl : yp va:=Ideal.Quotient.factor_surjective vm
  have hKk_le : z8 K (v1 ⧸ Kk)≤z8 K (v1 ⧸ (J₁ ⊔ v0^(k - a₂))) :=
    z10 vl
  constructor
  . omega
  . rintro ⟨h,V₁,V₂,v9,vc,hV₁,hV₂⟩
    have hV₁_ne : V₁≠0:=fun hz=>qV hQ₁ (by rw [hV₁,hz,mul_zero])
    have hV₂_ne : V₂≠0:=fun hz=>qV hQ₂ (by rw [hV₂,hz,mul_zero])
    have hV₁_hom : V₁.IsHomogeneous (a₁ - 1) :=
      Q1 ha₁ v9 vc hV₁_ne
        (hV₁ ▸ Zu a₁ Q₁)
    have hV₂_hom : V₂.IsHomogeneous (a₂ - 1) :=
      Q1 ha₂ v9 vc hV₂_ne
        (hV₂ ▸ Zu a₂ Q₂)
    obtain ⟨j₀,hj₀⟩:=Q2 v9 vc;let r:=k - a₂ - a₁;have hr_pos : 1≤r:=by omega
    let H : P2 K:=V₁*z0 j₀^r;let E : P2 K:=V₂*z0 j₀^r
    have hXr : (z0 j₀^r : P2 K).IsHomogeneous r:=by
      simpa using (zx K j₀).pow r
    have v8 : H.IsHomogeneous (k - a₂ - 1):=by
      have : (a₁ - 1)+r=k - a₂ - 1:=by omega
      rw [← this];exact hV₁_hom.mul hXr
    have vo : E.IsHomogeneous (k - a₁ - 1):=by
      have : (a₂ - 1)+r=k - a₁ - 1:=by omega
      rw [← this];exact hV₂_hom.mul hXr
    have vB : ι H ∈ Kk:=by
      rw [v4]
      have vu : H*Q₂ - E*Q₁ ∈ qA K^k:=by
        rw [qH];intro d hd
        by_cases hdk : d.degree<k - 1
        . have h1 : H*Q₂ ∈ qA K^(k - 1):=by
            have : k - 1=(k - a₂ - 1)+a₂:=by omega
            rw [this,pow_add]
            refine yG ?_ (qU hQ₂)
            rw [qH];intro e he;exact v8.coeff_eq_zero he.ne
          have h2 : E*Q₁ ∈ qA K^(k - 1):=by
            have : k - 1=(k - a₁ - 1)+a₁:=by omega
            rw [this,pow_add]
            refine yG ?_ (qU hQ₁)
            rw [qH];intro e he;exact vo.coeff_eq_zero he.ne
          exact (qH (k - 1) _).mp (Yg _ h1 h2) d hdk
        . have vq : d.degree=k - 1:=by omega
          have hHQ₂ : z4 d (H*Q₂) =
              z4 d (H*zf a₂ Q₂):=by
            rw [zG,zG]
            refine zp rfl fun pq hpq=>?_
            have v2 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;have vk : pq.1.degree+pq.2.degree=k - 1:=by rw [← map_add,v2,vq]
            by_cases hp1 : pq.1.degree=k - a₂ - 1
            . rw [zm,if_pos (by omega)]
            . rw [v8.coeff_eq_zero hp1,zero_mul,zero_mul]
          have hEQ₁ : z4 d (E*Q₁) =
              z4 d (E*zf a₁ Q₁):=by
            rw [zG,zG]
            refine zp rfl fun pq hpq=>?_
            have v2 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;have vk : pq.1.degree+pq.2.degree=k - 1:=by rw [← map_add,v2,vq]
            by_cases hp1 : pq.1.degree=k - a₁ - 1
            . rw [zm,if_pos (by omega)]
            . rw [vo.coeff_eq_zero hp1,zero_mul,zero_mul]
          rw [yJ,hHQ₂,hEQ₁,hV₁,hV₂];have : H*(h*V₂)=E*(h*V₁):=by simp only [H,E];ring
          rw [this,sub_self]
      have vC : ι H*ι Q₂=ι E*ι Q₁+ι (H*Q₂ - E*Q₁):=by
        simp only [map_sub,map_mul];ring
      rw [vC]
      refine yV (yc.mpr ⟨ι E,by ring⟩) ?_
      dsimp only [v0];rw [← yF];exact yD ι vu
    have vR : ι H ∉ J₁ ⊔ v0^(k - a₂):=by
      intro v3
      have ve : J₁ ⊔ v0^(k - a₂)=zR ι (zd {Q₁} ⊔ qA K^(k - a₂)):=by
        dsimp only [J₁,v0];rw [z0c,yd,Yh,yF]
      rw [ve,IsLocalization.mem_map_algebraMap_iff (qA K).primeCompl v1] at v3;obtain ⟨⟨⟨q,hq⟩,⟨s,hs⟩⟩,hsq⟩:=v3;have vf : ι H*ι s=ι q:=hsq;have v5 : ι (s*H)=ι q:=by rw [map_mul,mul_comm,vf]
      rw [IsLocalization.eq_iff_exists (qA K).primeCompl v1] at v5;obtain ⟨⟨u,hu⟩,hup⟩:=v5;have hus : u*s ∈ (qA K).primeCompl:=(qA K).primeCompl.mul_mem hu hs;obtain ⟨t,ht⟩:=vb (k - a₂) (u*s) hus
      have vp : H ∈ zd {Q₁} ⊔ qA K^(k - a₂):=by
        have h1 : H=t*(u*q) - H*((u*s)*t - 1):=by
          have : u*(s*H)=u*q:=hup;linear_combination t*this
        rw [h1];exact Yg _ (zE _ _ (zE _ _ hq))
          (zE _ _ (yY ht))
      rw [z09] at vp;obtain ⟨y,hy,z,hz,hyz⟩:=vp;obtain ⟨B,rfl⟩:=yc.mp hy
      have vr : zf (k - a₂ - 1) (Q₁*B)=H:=by
        have h1:=congrArg (zf (k - a₂ - 1)) hyz;rw [map_add] at h1
        have hz0 : zf (k - a₂ - 1) z=0:=by
          ext d;rw [zm,zQ]
          split_ifs with hd
          . exact (qH (k - a₂) z).mp hz d (by omega)
          . rfl
        have hH0 : zf (k - a₂ - 1) H=H:=by
          ext d;rw [zm]
          split_ifs with hd
          . rfl
          . exact (v8.coeff_eq_zero hd).symm
        rw [hz0,add_zero,hH0] at h1;exact h1
      have vU : B*Q₁ ∈ qA K^(k - a₂ - 1):=by
        have vP : H ∈ qA K^(k - a₂ - 1):=by
          rw [qH];intro d hd;exact v8.coeff_eq_zero hd.ne
        have : B*Q₁=H - z:=by rw [← hyz];ring
        rw [this];exact Yg _ vP (ya (by omega : k - a₂ - 1≤k - a₂) hz)
      have vx : B ∈ qA K^(r - 1):=by
        have h1:=(qW hQ₁ (by omega : a₁≤k - a₂ - 1) B).mp vU
        have vO : k - a₂ - 1 - a₁=r - 1:=by omega
        rwa [vO] at h1
      have vj : zf (k - a₂ - 1) (Q₁*B) =
          zf a₁ Q₁*zf (r - 1) B:=by
        ext d
        rw [zm,zG,zG]
        split_ifs with hd
        . refine zp rfl fun pq hpq=>?_
          have v2 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;have vk : pq.1.degree+pq.2.degree=k - a₂ - 1:=by rw [← map_add,v2,hd]
          by_cases h1 : pq.1.degree=a₁
          . rw [zm,if_pos h1,
                zm,if_pos (by omega)]
          . by_cases vz : pq.1.degree<a₁
            . have hz1:=(qH a₁ Q₁).mp (qU hQ₁) pq.1 vz
              rw [hz1,zero_mul,zm,if_neg h1,zero_mul]
            . have vZ : pq.2.degree<r - 1:=by omega
              have hz2:=(qH (r - 1) B).mp vx pq.2 vZ;rw [hz2,mul_zero,zm,if_neg h1,zero_mul]
        . symm
          have V1 : (zf a₁ Q₁ *
              zf (r - 1) B).IsHomogeneous (k - a₂ - 1):=by
            have : a₁+(r - 1)=k - a₂ - 1:=by omega
            rw [← this];exact (Zu a₁ Q₁).mul
              (Zu (r - 1) B)
          rw [← zG];exact V1.coeff_eq_zero hd
      rw [vr,hV₁] at vj
      have vv : h ∣ z0 j₀^r:=by
        refine ⟨zf (r - 1) B,?_⟩
        apply mul_left_cancel₀ hV₁_ne
        calc V₁*z0 j₀^r=H:=rfl
          _=h*V₁*zf (r - 1) B:=vj
          _=V₁*(h*zf (r - 1) B):=by ring
      exact hj₀ r vv
    have vJ : 0<z8 K (yI va):=by
      rw [Module.finrank_pos_iff]
      refine ⟨⟨Ideal.Quotient.mk (J₁ ⊔ v0^(k - a₂)) (ι H),
        Ideal.Quotient.eq_zero_iff_mem.mpr vB⟩,0,?_⟩
      intro heq;have h0 : Ideal.Quotient.mk (J₁ ⊔ v0^(k - a₂)) (ι H)=0:=congrArg Subtype.val heq;exact vR (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hrn:=LinearMap.finrank_range_add_finrank_ker va;rw [LinearMap.range_eq_top.mpr vl,finrank_top] at hrn;have vA : 1≤a₁*a₂:=Z2 ha₁ ha₂
    clear*- vt vT hrn vJ vA
    omega
theorem Q6 {K : Type} [Field K]
    {G₁ G₂ : S2 K} (hG₁ : G₁≠0) (hG₂ : G₂≠0)
    (v5₁ : 1≤G₁.order.toNat) (v5₂ : 1≤G₂.order.toNat)
    [Module.Finite K (S2 K ⧸ zd {G₁,G₂})] :
    G₁.order.toNat*G₂.order.toNat≤z8 K (S2 K ⧸ zd {G₁,G₂}) ∧
      ((∃ h U₁ U₂ : P2 K,h.IsHomogeneous 1∧h≠0 ∧
        zf G₁.order.toNat (qK (G₁.order.toNat+1) G₁)=h*U₁ ∧
        zf G₂.order.toNat (qK (G₂.order.toNat+1) G₂)=h*U₂) →
        G₁.order.toNat*G₂.order.toNat+1≤z8 K (S2 K ⧸ zd {G₁,G₂})):=by
  let a₁:=G₁.order.toNat;let a₂:=G₂.order.toNat;let I : Ideal (S2 K):=zd {G₁,G₂};let μ:=z8 K (S2 K ⧸ I);have hmμ : qz K^μ≤I:=qJ;let M:=μ+a₁+a₂+2
  have hmM : qz K^M≤qz K*I:=by
    have : M=1+(M - 1):=by omega
    rw [this,pow_add,pow_one];exact Ideal.mul_mono_right ((ya (by omega : μ≤M - 1)).trans hmμ)
  let P₁ : P2 K:=qK M G₁;let P₂ : P2 K:=qK M G₂
  have v4 : I=zd {(P₁ : S2 K),(P₂ : S2 K)}:=by
    have vi : zd {(P₁ : S2 K),(P₂ : S2 K)}≤I:=by
      rw [yn];rintro x (rfl | rfl)
      . have h1:=z11 (hmM (qM M G₁))
        have : (P₁ : S2 K)=G₁ - (G₁ - (P₁ : S2 K)):=by ring
        rw [this];exact I.sub_mem (zJ (by simp)) h1
      . have h2:=z11 (hmM (qM M G₂))
        have : (P₂ : S2 K)=G₂ - (G₂ - (P₂ : S2 K)):=by ring
        rw [this];exact I.sub_mem (zJ (by simp)) h2
    refine le_antisymm ?_ vi
    refine qI ?_ qD ?_
    . classical
      exact ⟨{G₁,G₂},by simp [I]⟩
    . have vo : I=zd {G₁,G₂}:=rfl
      conv_lhs=>rw [vo]
      rw [yn];rintro x (rfl | rfl)
      . have h1 : x=(P₁ : S2 K)+(x - (P₁ : S2 K)):=by ring
        have v6 : x - (P₁ : S2 K) ∈ qz K*I:=hmM (qM M x);rw [h1];exact yV (zJ (by simp)) v6
      . have h2 : x=(P₂ : S2 K)+(x - (P₂ : S2 K)):=by ring
        have v6 : x - (P₂ : S2 K) ∈ qz K*I:=hmM (qM M x);rw [h2];exact yV (zJ (by simp)) v6
  obtain ⟨hP₁_ne,hP₁_ord,hP₁_in⟩:=Q0 hG₁ (by omega : a₁<M)
  obtain ⟨hP₂_ne,hP₂_ord,hP₂_in⟩:=Q0 hG₂ (by omega : a₂<M)
  let _ : GCDMonoid (P2 K):=UniqueFactorizationMonoid.toGCDMonoid (P2 K);let D:=gcd P₁ P₂;obtain ⟨Q₁,hQ₁_eq⟩:=gcd_dvd_left P₁ P₂;obtain ⟨Q₂,hQ₂_eq⟩:=gcd_dvd_right P₁ P₂;have v3 : D≠0:=fun hz=>hP₁_ne (show P₁=0 by rw [hQ₁_eq];change D*Q₁=0;rw [hz,zero_mul])
  have hQ₁_ne : Q₁≠0:=fun hz=>hP₁_ne (show P₁=0 by rw [hQ₁_eq,hz,mul_zero])
  have hQ₂_ne : Q₂≠0:=fun hz=>hP₂_ne (show P₂=0 by rw [hQ₂_eq,hz,mul_zero])
  have vf : IsRelPrime Q₁ Q₂:=fun r hr1 hr2=>by
    have hDr : D*r ∣ D:=dvd_gcd (hQ₁_eq ▸ mul_dvd_mul_left D hr1) (hQ₂_eq ▸ mul_dvd_mul_left D hr2);obtain ⟨u,hu⟩:=hDr;exact isUnit_iff_exists_inv.mpr ⟨u,mul_left_cancel₀ v3 (by rw [← mul_assoc,← hu,mul_one])⟩
  have v1 : Zi D≠0:=by
    intro hD0
    have hD_ord : 1≤qS D:=by
      by_contra! h0
      have h0' : qS D=0:=by omega
      have hne:=qV v3;rw [h0'] at hne;apply hne;ext d;rw [zm,zQ]
      split_ifs with hd
      . have hd0 : d=0:=by ext i;have:=q6 d i;simp;omega
        subst hd0;rw [Yd] at hD0;exact hD0
      . rfl
    let k:=μ+qS D+1
    have hfin_eq : μ=z8 K (P2 K ⧸ (zd {P₁,P₂} ⊔ qA K^k)):=by
      have vk : qz K^k≤zd {(P₁ : S2 K),(P₂ : S2 K)}:=by
        rw [← v4];exact (ya (by omega : μ≤k)).trans hmμ
      change z8 K (S2 K ⧸ I)=_;rw [v4];exact qY P₁ P₂ k vk
    have vd : zd {P₁,P₂} ⊔ qA K^k≤zd {D} ⊔ qA K^k:=by
      refine sup_le_sup_right ?_ _
      rw [yn];rintro x (rfl | rfl)
      . exact yc.mpr ⟨Q₁,hQ₁_eq⟩
      . exact yc.mpr ⟨Q₂,hQ₂_eq⟩
    have:=qR (K:=K) k
    have : Module.Finite K (P2 K ⧸ (zd {P₁,P₂} ⊔ qA K^k)) :=
      Q3 (le_sup_right : qA K^k≤_)
    have hge_D : z8 K (P2 K ⧸ (zd {D} ⊔ qA K^k)) ≤
        z8 K (P2 K ⧸ (zd {P₁,P₂} ⊔ qA K^k)) :=
      Q4 vd
    have hdimD:=qX v3 (by omega : qS D≤k)
    obtain ⟨ta,hta⟩:=even_iff_two_dvd.mp (yH k);obtain ⟨tb,htb⟩:=even_iff_two_dvd.mp (yH (k - qS D));have hkd : k - qS D=μ+1:=by omega
    have hk_ge : μ+2≤k:=by omega
    have hmul : k*(k+1) ≥ (k - qS D)*(k - qS D+1)+2*k:=by rw [hkd];nlinarith
    omega
  have v8 : IsUnit (D : S2 K):=by
    rw [z0O]
    have hc : zq (D : S2 K)=Zi D:=by
      rw [← yB,zw,Yd]
    rw [hc];exact isUnit_iff_ne_zero.mpr v1
  have v9 : I=zd {(Q₁ : S2 K),(Q₂ : S2 K)}:=by
    rw [v4];apply le_antisymm
    . rw [yn];rintro x (rfl | rfl)
      . rw [hQ₁_eq,ym];exact zE _ _ (zJ (by simp))
      . rw [hQ₂_eq,ym];exact zE _ _ (zJ (by simp))
    . rw [yn];rintro x (rfl | rfl)
      . obtain ⟨u,hu⟩:=v8
        have : (Q₁ : S2 K)=(u⁻¹ : (S2 K)ˣ)*(P₁ : S2 K):=by
          rw [hQ₁_eq,ym,← hu,← mul_assoc];simp
        rw [this];exact zE _ _ (zJ (by simp))
      . obtain ⟨u,hu⟩:=v8
        have : (Q₂ : S2 K)=(u⁻¹ : (S2 K)ˣ)*(P₂ : S2 K):=by
          rw [hQ₂_eq,ym,← hu,← mul_assoc];simp
        rw [this];exact zE _ _ (zJ (by simp))
  have vc : ∀ (P Q : P2 K) (hQ : Q≠0) (hPQ : P=D*Q),
      qS Q=qS P ∧
      zf (qS P) P =
        z1 (Zi D)*zf (qS Q) Q:=by
    intro P Q hQ hPQ
    have vm : (qS Q : ENat)≤(P : S2 K).order:=by
      apply yQ;intro d hd;rw [zw,hPQ,zG]
      refine zl fun pq hpq=>?_
      have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq
      have v2 : pq.2.degree<qS Q:=by
        have : pq.1.degree+pq.2.degree=d.degree:=by rw [← map_add,v0]
        have : d.degree<qS Q:=ZA.mp hd;omega
      rw [(qH (qS Q) Q).mp (qU hQ) pq.2 v2,mul_zero]
    have vb : zf (qS Q) P =
        z1 (Zi D)*zf (qS Q) Q:=by
      ext d
      rw [zm,Zl,zm]
      split_ifs with hd
      . rw [hPQ,zG,zz (0,d)]
        . rw [Yd]
        . intro pq hpq hne
          have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;have vr : pq.1≠0:=fun h0=>hne (Zh h0 (by simpa [h0] using v0))
          have hdeg1 : 0<pq.1.degree:=by
            by_contra! h0;apply vr;ext i;have:=q6 pq.1 i;simp;omega
          have vn : pq.2.degree<qS Q:=by
            have : pq.1.degree+pq.2.degree=d.degree:=by rw [← map_add,v0]
            omega
          rw [(qH (qS Q) Q).mp (qU hQ) pq.2 vn,mul_zero]
        . intro vp;exfalso;apply vp;rw [HasAntidiagonal.mem_antidiagonal,zero_add]
      . simp
    have vh : zf (qS Q) P≠0:=by
      rw [vb];exact mul_ne_zero (by simpa using v1) (qV hQ)
    have ve : (P : S2 K).order≤(qS Q : ENat):=by
      have hex : ∃ d,z4 d (zf (qS Q) P)≠0:=by
        by_contra! vl;apply vh;ext d;exact vl d
      obtain ⟨d,hd⟩:=hex;rw [zm] at hd
      split_ifs at hd with v2
      . rw [← v2];exact z0b (by simpa [zw] using hd)
      . exact (hd rfl).elim
    have vq : (P : S2 K).order=(qS Q : ENat):=le_antisymm ve vm;have va : qS Q=qS P:=by unfold qS;rw [vq];simp [qS]
    exact ⟨va,by rw [← va];exact vb⟩
  obtain ⟨hQ₁_ord',hQ₁_in⟩:=vc P₁ Q₁ hQ₁_ne hQ₁_eq;obtain ⟨hQ₂_ord',hQ₂_in⟩:=vc P₂ Q₂ hQ₂_ne hQ₂_eq;have hQ₁_ord : qS Q₁=a₁:=hQ₁_ord'.trans hP₁_ord;have hQ₂_ord : qS Q₂=a₂:=hQ₂_ord'.trans hP₂_ord
  have hmQ : qz K^M≤zd {(Q₁ : S2 K),(Q₂ : S2 K)}:=by
    rw [← v9];exact (ya (by omega : μ≤M)).trans hmμ
  have v7:=Q5 hQ₁_ne hQ₂_ne vf (hQ₁_ord ▸ v5₁) (hQ₂_ord ▸ v5₂) hmQ;rw [hQ₁_ord,hQ₂_ord,← v9] at v7
  refine ⟨v7.1,?_⟩
  rintro ⟨h,U₁,U₂,vj,vg,hU₁,hU₂⟩;apply v7.2;let c₀:=(Zi D)⁻¹
  refine ⟨h,z1 c₀*U₁,z1 c₀*U₂,vj,vg,?_,?_⟩
  . have h1 : z1 (Zi D)*zf a₁ Q₁=h*U₁:=by
      rw [← hQ₁_ord,← hQ₁_in,hP₁_ord,hP₁_in];exact hU₁
    have h2:=congrArg (z1 c₀*·) h1;simp only [← mul_assoc,← map_mul,c₀,inv_mul_cancel₀ v1,map_one,one_mul] at h2;rw [h2];ring
  . have h1 : z1 (Zi D)*zf a₂ Q₂=h*U₂:=by
      rw [← hQ₂_ord,← hQ₂_in,hP₂_ord,hP₂_in];exact hU₂
    have h2:=congrArg (z1 c₀*·) h1;simp only [← mul_assoc,← map_mul,c₀,inv_mul_cancel₀ v1,map_one,one_mul] at h2;rw [h2];ring
noncomputable def Q7 {K : Type} [Field K] (a c : ℕ) (ha : 0<a) (hc : 0<c) :
    S2 K →ₐ[K] S2 K :=
  ZP (R:=K) (zt
    (a:=![z2 (0 : Fin 2)^a,z2 (1 : Fin 2)^c])
    (fun i=>by fin_cases i <;> simp [zero_pow ha.ne',zero_pow hc.ne']))
lemma Q8 {K : Type} [Field K] (a c : ℕ) (ha : 0<a) (hc : 0<c)
    (g : S2 K) (e : Fin 2 →₀ ℕ) :
    z5 e (Q7 a c ha hc g) =
      if a ∣ e 0∧c ∣ e 1 then z5 (q0 (e 0 / a) (e 1 / c)) g else 0:=by
  let sub : Fin 2→S2 K:=![z2 0^a,z2 1^c]
  have v1 : ∀ i,zq (sub i)=0:=fun i=>by
    fin_cases i <;> simp [sub,zero_pow ha.ne',zero_pow hc.ne']
  have v3 : yl sub:=zt v1;rw [Q7,zr];rw [z02 v3]
  have v2 : ∀ d : Fin 2 →₀ ℕ,
      (d.prod fun s k=>sub s^k)=ZE (q0 (a*d 0) (c*d 1)) (1 : K):=fun d=>by
    rw [Zw _ _ (fun _=>pow_zero _),zL];simp only [sub,zn,zs,← pow_mul]
    have hX0 : (z2 (0 : Fin 2) : S2 K)^(a*d 0) =
        ZE (z9 0 (a*d 0)) 1:=by
      rw [z2,zM,one_pow,z12,smul_eq_mul,mul_one]
    have hX1 : (z2 (1 : Fin 2) : S2 K)^(c*d 1) =
        ZE (z9 1 (c*d 1)) 1:=by
      rw [z2,zM,one_pow,z12,smul_eq_mul,mul_one]
    rw [hX0,hX1,z13,mul_one];rfl
  simp only [v2,zu,smul_eq_mul,mul_ite,mul_one,mul_zero]
  by_cases v0 : a ∣ e 0∧c ∣ e 1
  . rw [if_pos v0]
    rw [finsum_eq_single _ (q0 (e 0 / a) (e 1 / c))]
    . rw [if_pos]
      ext k;fin_cases k
      . simp [ZF v0.1]
      . simp [ZF v0.2]
    . intro d hd
      rw [if_neg];intro heq;apply hd;have h0 : a*d 0=e 0:=by simpa using (congrArg (fun f : Fin 2 →₀ ℕ=>f 0) heq).symm
      have h1 : c*d 1=e 1:=by simpa using (congrArg (fun f : Fin 2 →₀ ℕ=>f 1) heq).symm
      ext k;fin_cases k
      . simp [← h0,zN _ ha]
      . simp [← h1,zN _ hc]
  . rw [if_neg v0]
    refine finsum_eq_zero_of_forall_eq_zero fun d=>?_
    rw [if_neg];intro heq;apply v0;have h0 : a*d 0=e 0:=by simpa using (congrArg (fun f : Fin 2 →₀ ℕ=>f 0) heq).symm
    have h1 : c*d 1=e 1:=by simpa using (congrArg (fun f : Fin 2 →₀ ℕ=>f 1) heq).symm
    exact ⟨⟨d 0,h0.symm⟩,⟨d 1,h1.symm⟩⟩
lemma Q9 {K : Type} [Field K] (a c : ℕ) (ha : 0<a) (hc : 0<c) (g : S2 K) :
    (Q7 a c ha hc g).order=zb (wVec a c) g:=by
  apply le_antisymm
  . by_cases hg : g=0
    . subst hg;simp
    . have hnt : zb (wVec a c) g≠⊤ :=
        mt (yK (wVec a c)).mp hg
      let D:=(zb (wVec a c) g).toNat;have hD : (D : ENat)=zb (wVec a c) g:=z07 hnt;rw [← hD]
      have hex : ∃ d : Fin 2 →₀ ℕ,zP (wVec a c) d=D∧z5 d g≠0:=by
        by_contra! v1
        have hle : ((D+1 : ℕ) : ENat)≤zb (wVec a c) g:=by
          apply MvPowerSeries.le_weightedOrder;intro d hd;have hlt : zP (wVec a c) d<D+1:=ZA.mp hd
          by_cases heq : zP (wVec a c) d=D
          . exact v1 d heq
          . exact Yb _ (by rw [← hD];exact ZA.mpr (by omega))
        rw [← hD] at hle;have : D+1≤D:=Yf.mp hle;omega
      obtain ⟨d,v3,v4⟩:=hex
      have v2 : (q0 (a*d 0) (c*d 1)).degree=D:=by
        rw [q5,mkExp_zero,mkExp_one,← weight_wVec a c d,v3]
      rw [← v2];apply z0b;rw [Q8,if_pos ⟨⟨d 0,by simp⟩,⟨d 1,by simp⟩⟩]
      simpa [zN _ ha,zN _ hc,← q1 d] using v4
  . apply yQ
    intro e he;rw [Q8]
    split_ifs with v0
    . apply Yb (wVec a c)
      have hwt : zP (wVec a c) (q0 (e 0 / a) (e 1 / c))=e.degree:=by
        rw [weight_wVec,mkExp_zero,mkExp_one,ZF v0.1,
          ZF v0.2,q5]
      rwa [hwt]
    . rfl
lemma Qa {K : Type} [CommSemiring K] (g : S2 K) (r s : ℕ) (e : Fin 2 →₀ ℕ) :
    z5 e (g*(z2 0^r*z2 1^s)) =
      if r≤e 0∧s≤e 1 then z5 (q0 (e 0 - r) (e 1 - s)) g else 0:=by
  have hm : (z2 (0 : Fin 2) : S2 K)^r*z2 1^s =
      ZE (q0 r s) 1:=by
    have h0 : (z2 (0 : Fin 2) : S2 K)^r=ZE (z9 0 r) 1:=by
      rw [z2,zM,one_pow];simp
    have h1 : (z2 (1 : Fin 2) : S2 K)^s=ZE (z9 1 s) 1:=by
      rw [z2,zM,one_pow];simp
    rw [h0,h1,z13,mul_one];rfl
  rw [hm,ZJ]
  by_cases hle : r≤e 0∧s≤e 1
  . rw [if_pos hle]
    rw [zz (q0 (e 0 - r) (e 1 - s),q0 r s)]
    . rw [zu,if_pos rfl,mul_one]
    . intro pq hpq hne
      rw [zu]
      split_ifs with hq
      . exfalso;apply hne
        have v0 : pq.1+pq.2=e:=HasAntidiagonal.mem_antidiagonal.mp hpq
        have h1 : pq.1=q0 (e 0 - r) (e 1 - s):=by
          ext k;fin_cases k
          . have:=congrArg (fun f : Fin 2 →₀ ℕ=>f 0) v0
            simp [hq] at this;simp;omega
          . have:=congrArg (fun f : Fin 2 →₀ ℕ=>f 1) v0
            simp [hq] at this;simp;omega
        exact Zh h1 hq
      . rw [mul_zero]
    . intro v1;exfalso;apply v1
      rw [HasAntidiagonal.mem_antidiagonal]
      ext k;fin_cases k <;> simp <;> omega
  . rw [if_neg hle]
    refine zl fun pq hpq=>?_
    rw [zu]
    split_ifs with hq
    . exfalso;apply hle
      have v0 : pq.1+pq.2=e:=HasAntidiagonal.mem_antidiagonal.mp hpq;have h0:=congrArg (fun f : Fin 2 →₀ ℕ=>f 0) v0;have h1:=congrArg (fun f : Fin 2 →₀ ℕ=>f 1) v0;rw [hq] at h0 h1;simp only [Zs,mkExp_zero,mkExp_one] at h0 h1;exact ⟨by omega,by omega⟩
    . rw [mul_zero]
lemma Qb {K : Type} [Field K] (a c : ℕ) (ha : 0<a) (hc : 0<c)
    (I : Ideal (S2 K)) :
    Nonempty ((S2 K ⧸ zR (Q7 (K:=K) a c ha hc).toRingHom I) ≃ₗ[K]
      (Fin a × Fin c→(S2 K ⧸ I))):=by
  let ψ:=Q7 (K:=K) a c ha hc
  let v0 : Fin a × Fin c→(S2 K →ₗ[K] S2 K):=fun rs =>
    { toFun:=fun h d=>z5 (q0 (a*d 0+rs.1.val) (c*d 1+rs.2.val)) h
      map_add':=fun h₁ h₂=>by ext d;exact map_add (z5 (q0 (a*d 0+rs.1.val) (c*d 1+rs.2.val))) h₁ h₂
      map_smul':=fun k h=>by ext d;exact map_smul (z5 (q0 (a*d 0+rs.1.val) (c*d 1+rs.2.val))) k h }
  have vb : ∀ rs (h : S2 K) (d : Fin 2 →₀ ℕ),
      z5 d (v0 rs h)=z5 (q0 (a*d 0+rs.1.val) (c*d 1+rs.2.val)) h :=
    fun _ _ _=>rfl
  have vg : ∀ rs (g h : S2 K),v0 rs (ψ g*h)=g*v0 rs h:=fun rs g h=>by
    ext d
    change z5 (q0 (a*d 0+rs.1.val) (c*d 1+rs.2.val)) (ψ g*h) =
      z5 d (g*v0 rs h)
    rw [ZJ,ZJ];let e:=q0 (a*d 0+rs.1.val) (c*d 1+rs.2.val);let v2:=(HasAntidiagonal.antidiagonal e).filter (fun pq=>a ∣ pq.1 0∧c ∣ pq.1 1)
    have vj : ∑ pq ∈ HasAntidiagonal.antidiagonal e,z5 pq.1 (ψ g)*z5 pq.2 h =
        ∑ pq ∈ v2,z5 pq.1 (ψ g)*z5 pq.2 h:=by
      symm
      refine z0B (Finset.filter_subset _ _) fun pq hpq v6=>?_
      simp only [v2,zc] at v6;have hnd : ¬ (a ∣ pq.1 0∧c ∣ pq.1 1):=fun h'=>v6 ⟨hpq,h'⟩;rw [Q8,if_neg hnd,zero_mul]
    rw [vj]
    refine Finset.sum_nbij'
      (fun pq=>(q0 (pq.1 0 / a) (pq.1 1 / c),q0 (pq.2 0 / a) (pq.2 1 / c)))
      (fun pq=>(q0 (a*pq.1 0) (c*pq.1 1),q0 (a*pq.2 0+rs.1.val) (c*pq.2 1+rs.2.val)))
      ?_ ?_ ?_ ?_ ?_
    . intro pq hpq
      simp only [v2,zc,HasAntidiagonal.mem_antidiagonal] at hpq;obtain ⟨v1,hda,hdc⟩:=hpq;rw [HasAntidiagonal.mem_antidiagonal]
      have h0 : pq.1 0+pq.2 0=a*d 0+rs.1.val:=by
        simpa [e] using congrArg (fun f : Fin 2 →₀ ℕ=>f 0) v1
      have h1 : pq.1 1+pq.2 1=c*d 1+rs.2.val:=by
        simpa [e] using congrArg (fun f : Fin 2 →₀ ℕ=>f 1) v1
      obtain ⟨u,hu⟩:=hda;obtain ⟨v,hv⟩:=hdc;rw [hu] at h0;rw [hv] at h1
      have ve : pq.2 0 / a=d 0 - u:=by
        have : pq.2 0=a*(d 0 - u)+rs.1.val:=by
          have hu' : u≤d 0:=by nlinarith [rs.1.isLt]
          have : a*u≤a*d 0:=zF a hu';rw [Z6];omega
        rw [this,zA ha,zB rs.1.isLt,add_zero]
      have vd : pq.2 1 / c=d 1 - v:=by
        have : pq.2 1=c*(d 1 - v)+rs.2.val:=by
          have hv' : v≤d 1:=by nlinarith [rs.2.isLt]
          have : c*v≤c*d 1:=zF c hv';rw [Z6];omega
        rw [this,zA hc,zB rs.2.isLt,add_zero]
      have v4 : u≤d 0:=by nlinarith [rs.1.isLt]
      have v5 : v≤d 1:=by nlinarith [rs.2.isLt]
      ext k;fin_cases k
      . simp [hu,zN _ ha,ve];omega
      . simp [hv,zN _ hc,vd];omega
    . intro pq hpq
      rw [HasAntidiagonal.mem_antidiagonal] at hpq;simp only [v2,zc,HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_,⟨pq.1 0,by simp⟩,⟨pq.1 1,by simp⟩⟩
      ext k;fin_cases k
      . have:=congrArg (fun f : Fin 2 →₀ ℕ=>f 0) hpq;simp [e,← this];ring
      . have:=congrArg (fun f : Fin 2 →₀ ℕ=>f 1) hpq;simp [e,← this];ring
    . intro pq hpq
      simp only [v2,zc,HasAntidiagonal.mem_antidiagonal] at hpq;obtain ⟨v1,hda,hdc⟩:=hpq
      have h0 : pq.1 0+pq.2 0=a*d 0+rs.1.val:=by
        simpa [e] using congrArg (fun f : Fin 2 →₀ ℕ=>f 0) v1
      have h1 : pq.1 1+pq.2 1=c*d 1+rs.2.val:=by
        simpa [e] using congrArg (fun f : Fin 2 →₀ ℕ=>f 1) v1
      obtain ⟨u,hu⟩:=hda;obtain ⟨v,hv⟩:=hdc;rw [hu] at h0;rw [hv] at h1;have v4 : u≤d 0:=by nlinarith [rs.1.isLt]
      have v5 : v≤d 1:=by nlinarith [rs.2.isLt]
      have hau : a*u≤a*d 0:=zF a v4;have v8 : pq.2 0=a*(d 0 - u)+rs.1.val:=by rw [Z6];omega
      have hcv : c*v≤c*d 1:=zF c v5;have v9 : pq.2 1=c*(d 1 - v)+rs.2.val:=by rw [Z6];omega
      apply Zh
      . ext k;fin_cases k
        . simp [hu,zN _ ha]
        . simp [hv,zN _ hc]
      . ext k;fin_cases k
        . simp [v8,zA ha,zB rs.1.isLt]
        . simp [v9,zA hc,zB rs.2.isLt]
    . intro pq _
      apply Zh
      . ext k;fin_cases k
        . simp [zN _ ha]
        . simp [zN _ hc]
      . ext k;fin_cases k
        . simp [zA ha,zB rs.1.isLt]
        . simp [zA hc,zB rs.2.isLt]
    . intro pq hpq
      simp only [v2,zc,HasAntidiagonal.mem_antidiagonal] at hpq;obtain ⟨v1,hda,hdc⟩:=hpq;rw [Q8,if_pos ⟨hda,hdc⟩]
      congr 1
      have h0 : pq.1 0+pq.2 0=a*d 0+rs.1.val:=by
        simpa [e] using congrArg (fun f : Fin 2 →₀ ℕ=>f 0) v1
      have h1 : pq.1 1+pq.2 1=c*d 1+rs.2.val:=by
        simpa [e] using congrArg (fun f : Fin 2 →₀ ℕ=>f 1) v1
      obtain ⟨u,hu⟩:=hda;obtain ⟨v,hv⟩:=hdc;rw [hu] at h0;rw [hv] at h1;have v4 : u≤d 0:=by nlinarith [rs.1.isLt]
      have v5 : v≤d 1:=by nlinarith [rs.2.isLt]
      have hau : a*u≤a*d 0:=zF a v4;have v8 : pq.2 0=a*(d 0 - u)+rs.1.val:=by rw [Z6];omega
      have hcv : c*v≤c*d 1:=zF c v5;have v9 : pq.2 1=c*(d 1 - v)+rs.2.val:=by rw [Z6];omega
      rw [vb];simp only [mkExp_zero,mkExp_one];apply congrArg (fun x=>z5 x h)
      ext k;fin_cases k
      . simp [v8,zA ha,zB rs.1.isLt]
      . simp [v9,zA hc,zB rs.2.isLt]
  let Φ : S2 K →ₗ[K] (Fin a × Fin c→(S2 K ⧸ I)) :=
    { toFun:=fun h rs=>Ideal.Quotient.mk I (v0 rs h)
      map_add':=fun h₁ h₂=>by ext rs;simp [map_add]
      map_smul':=fun k h=>by ext rs;simp only [Pi.smul_apply,map_smul];exact map_smul (Ideal.Quotient.mkₐ K I) k (v0 rs h) }
  have vk : yp Φ:=fun v=>by
    choose rep vh using fun rs=>Ideal.Quotient.mk_surjective (v rs)
    let h : S2 K:=fun e=>z5 (q0 (e 0 / a) (e 1 / c))
      (rep (⟨e 0 % a,zW _ ha⟩,⟨e 1 % c,zW _ hc⟩))
    refine ⟨h,?_⟩
    ext rs
    rw [← vh rs];apply congrArg (Ideal.Quotient.mk I);ext d;dsimp only [v0,Ye,AddHom.coe_mk,h]
    change z5 (q0 ((q0 (a*d 0+rs.1.val) (c*d 1+rs.2.val) 0) / a)
      ((q0 (a*d 0+rs.1.val) (c*d 1+rs.2.val) 1) / c))
      (rep (⟨(q0 (a*d 0+rs.1.val) (c*d 1+rs.2.val) 0) % a,_⟩,
            ⟨(q0 (a*d 0+rs.1.val) (c*d 1+rs.2.val) 1) % c,_⟩)) =
      z5 d (rep rs)
    simp only [mkExp_zero,mkExp_one]
    have h0d : (a*d 0+rs.1.val) / a=d 0:=by
      rw [zA ha,zB rs.1.isLt,add_zero]
    have h1d : (c*d 1+rs.2.val) / c=d 1:=by
      rw [zA hc,zB rs.2.isLt,add_zero]
    have h0m : (a*d 0+rs.1.val) % a=rs.1.val:=by
      rw [ZL,y2 rs.1.isLt]
    have h1m : (c*d 1+rs.2.val) % c=rs.2.val:=by
      rw [ZL,y2 rs.2.isLt]
    have hrs : (⟨(a*d 0+rs.1.val) % a,zW _ ha⟩,
        ⟨(c*d 1+rs.2.val) % c,zW _ hc⟩)=rs :=
      Zh (Z3 h0m) (Z3 h1m)
    rw [h0d,h1d,hrs,← q1 d]
  have vi : yI Φ=(zR ψ.toRingHom I).restrictScalars K:=by
    ext h
    simp only [ZK,yW,funext_iff,Pi.zero_apply,Φ,
      Ye,AddHom.coe_mk,Ideal.Quotient.eq_zero_iff_mem]
    constructor
    . intro vc
      have vf : h=∑ rs : Fin a × Fin c,
          ψ (v0 rs h)*(z2 0^rs.1.val*z2 1^rs.2.val):=by
        ext e
        rw [map_sum]
        have vl : ∀ rs : Fin a × Fin c,
            z5 e (ψ (v0 rs h)*(z2 0^rs.1.val*z2 1^rs.2.val)) =
            if rs.1.val=e 0 % a∧rs.2.val=e 1 % c then z5 e h else 0:=fun rs=>by
          rw [Qa]
          by_cases v3 : rs.1.val=e 0 % a∧rs.2.val=e 1 % c
          . rw [if_pos v3]
            have hle : rs.1.val≤e 0∧rs.2.val≤e 1 :=
              ⟨v3.1 ▸ Nat.mod_le _ _,v3.2 ▸ Nat.mod_le _ _⟩
            rw [if_pos hle,Q8]
            have hda : a ∣ e 0 - rs.1.val:=by
              refine ⟨e 0 / a,?_⟩
              have:=Zq (e 0) a;omega
            have hdc : c ∣ e 1 - rs.2.val:=by
              refine ⟨e 1 / c,?_⟩
              have:=Zq (e 1) c;omega
            rw [if_pos ⟨by simpa using hda,by simpa using hdc⟩]
            rw [vb];simp only [mkExp_zero,mkExp_one];apply congrArg (fun x=>z5 x h)
            rw [ZF hda,ZF hdc,
              zi hle.1,zi hle.2,← q1 e]
          . rw [if_neg v3]
            split_ifs with hle
            . rw [Q8]
              split_ifs with v7
              . exfalso;apply v3
                simp only [mkExp_zero,mkExp_one] at v7;obtain ⟨u,hu⟩:=v7.1;obtain ⟨v,hv⟩:=v7.2;have h0 : e 0=a*u+rs.1.val:=by omega
                have h1 : e 1=c*v+rs.2.val:=by omega
                exact ⟨by rw [h0,ZL,y2 rs.1.isLt],
                       by rw [h1,ZL,y2 rs.2.isLt]⟩
              . rfl
            . rfl
        simp only [vl];rw [zz (⟨e 0 % a,zW _ ha⟩,⟨e 1 % c,zW _ hc⟩)]
        . simp
        . intro rs _ hne;rw [if_neg];rintro ⟨h1,h2⟩
          exact hne (Zh (Z3 h1) (Z3 h2))
        . intro v6;exact (v6 (zo _)).elim
      rw [vf];exact yU _ fun rs _=>ZN _ _ (yD _ (vc rs))
    . intro va rs
      have vm : zR ψ.toRingHom I=Submodule.span (S2 K) (ψ '' (I : Set (S2 K))):=rfl;rw [vm] at va
      suffices h : ∀ r : S2 K,∀ rs' : Fin a × Fin c,v0 rs' (r*h) ∈ I by
        simpa using h 1 rs
      refine Y8 (p:=fun x _=>∀ r : S2 K,∀ rs' : Fin a × Fin c,v0 rs' (r*x) ∈ I) ?_ ?_ ?_ ?_ va
      . rintro _ ⟨g,hg,rfl⟩ r rs'
        rw [mul_comm r (ψ g),vg rs' g r];exact ZN _ _ hg
      . intro r rs';simp [mul_zero,map_zero]
      . intro x y _ _ hx hy r rs';rw [mul_add,map_add];exact Zy _ (hx r rs') (hy r rs')
      . intro s x _ hx r rs'
        rw [smul_eq_mul,← mul_assoc];exact hx (r*s) rs'
  exact ⟨(yX _ _ vi.symm).trans (Φ.quotKerEquivOfSurjective vk)⟩
theorem Qc {K : Type} [Field K]
    (a c : ℕ) (ha : 0<a) (hc : 0<c) {f : S2 K}
    (_hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)]
    (hdx : za K (0 : Fin 2) f≠0)
    (hdy : za K (1 : Fin 2) f≠0)
    (v5 : 1≤(zb (wVec a c) (za K (0 : Fin 2) f)).toNat)
    (v6 : 1≤(zb (wVec a c) (za K (1 : Fin 2) f)).toNat) :
    (zb (wVec a c) (za K (0 : Fin 2) f)).toNat *
      (zb (wVec a c) (za K (1 : Fin 2) f)).toNat ≤
      a*c*z8 K (U2 f):=by
  let ψ:=Q7 (K:=K) a c ha hc;let G₁:=ψ (za K (0 : Fin 2) f);let G₂:=ψ (za K (1 : Fin 2) f)
  have v4 : U3 f=zd {za K (0 : Fin 2) f,za K (1 : Fin 2) f}:=by
    rw [U3];congr 1;ext x;simp only [YB,Yz,YA]
    constructor
    . rintro ⟨i,rfl⟩;fin_cases i <;> simp
    . rintro (rfl | rfl);exact ⟨0,rfl⟩;exact ⟨1,rfl⟩
  have v3 : zR ψ.toRingHom (U3 f)=zd {G₁,G₂}:=by
    rw [v4,yd,YH];rfl
  obtain ⟨e⟩:=Qb a c ha hc (U3 f);rw [v3] at e;have : Module.Finite K (S2 K ⧸ zd {G₁,G₂}):=Module.Finite.equiv e.symm
  have v2 : z8 K (S2 K ⧸ zd {G₁,G₂})=a*c*z8 K (U2 f):=by
    rw [e.finrank_eq,Module.finrank_pi_fintype];simp [yk,Fintype.card_prod,Fintype.card_fin]
  have hG₁_ord : G₁.order=zb (wVec a c) (za K 0 f) :=
    Q9 a c ha hc _
  have hG₂_ord : G₂.order=zb (wVec a c) (za K 1 f) :=
    Q9 a c ha hc _
  have hG₁_ne : G₁≠0:=by
    intro hz
    have v0 : zb (wVec a c) (za K 0 f)=⊤:=by
      rw [← hG₁_ord,hz,z16]
    exact hdx ((yK _).mp v0)
  have hG₂_ne : G₂≠0:=by
    intro hz
    have v0 : zb (wVec a c) (za K 1 f)=⊤:=by
      rw [← hG₂_ord,hz,z16]
    exact hdy ((yK _).mp v0)
  have v1:=(Q6 hG₁_ne hG₂_ne (hG₁_ord ▸ v5) (hG₂_ord ▸ v6)).1;rw [hG₁_ord,hG₂_ord,v2] at v1;exact v1
lemma Qd (d : Fin 2 →₀ ℕ) : zP 1 d=d.degree:=by
  simp [Yy,yy,Finsupp.sum]
lemma Qe (d : Fin 2 →₀ ℕ) : zP 1 d=d 0+d 1:=by
  rw [Qd,q5]
lemma Qf {K : Type} [CommSemiring K] {P : P2 K} {e : Fin 2 →₀ ℕ}
    (he : e ∈ P.support) : e.degree≤P.totalDegree:=by
  rw [yy];exact MvPolynomial.le_totalDegree he
lemma Qg (K : Type) [Field K] (d : ℕ) :
    z8 K (Yi (Fin 2) K d)=d+1:=by
  let e : (Fin (d+1)→K) ≃ₗ[K] Yi (Fin 2) K d :=
    { toFun:=fun v =>
        ⟨∑ i : Fin (d+1),z6 (q0 i.val (d - i.val)) (v i),by
          rw [z17]
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _=>?_
          intro e he;rw [zj] at he
          split_ifs at he with h
          . rw [← h,Qe,mkExp_zero,mkExp_one];omega
          . exact absurd rfl he⟩
      map_add':=fun v w=>by
        apply Subtype.ext;simp only [z18,Pi.add_apply,map_add,yS]
      map_smul':=fun c v=>by
        apply Subtype.ext
        simp only [z19,z1a,Finset.smul_sum,
          MvPolynomial.smul_monomial,smul_eq_mul,Pi.smul_apply]
      invFun:=fun p i=>z4 (q0 i.val (d - i.val)) p.val
      left_inv:=fun v=>by
        ext i
        simp only [Z0,zj];rw [zz i]
        . simp
        . intro j _ hji
          rw [if_neg];intro h;apply hji;exact Z3 (by have:=congrArg (fun f=>f 0) h;simp at this;exact this)
        . intro hi;exact absurd (zo i) hi
      right_inv:=fun p=>by
        apply Subtype.ext
        ext e
        simp only [Z0,zj]
        by_cases he : e.degree=d
        . have he0 : e 0<d+1:=by rw [q5] at he;omega
          have he1 : e 1=d - e 0:=by rw [q5] at he;omega
          rw [zz ⟨e 0,he0⟩]
          . have hmk : q0 (↑(⟨e 0,he0⟩ : Fin (d+1))) (d - ↑(⟨e 0,he0⟩ : Fin (d+1)))=e:=by
              simp only;rw [← he1,← q1]
            rw [if_pos hmk,hmk]
          . intro j _ hj
            rw [if_neg];intro h;apply hj;exact Z3 (by have:=congrArg (fun f=>f 0) h;simp at this;exact this)
          . intro hi;exact absurd (zo _) hi
        . rw [zl]
          . exact (p.prop.coeff_eq_zero he).symm
          . intro j _
            rw [if_neg];intro h
            apply he;rw [← h,q5,mkExp_zero,mkExp_one];omega }
  rw [← e.finrank_eq,Module.finrank_fin_fun]
lemma Qh {K : Type} [Field K] {a b c : P2 K}
    (h : IsRelPrime a b) (v0 : a ∣ c*b) : a ∣ c:=by
  let _:=UniqueFactorizationMonoid.toGCDMonoid (P2 K);have hu : IsUnit (gcd a b):=h (gcd_dvd_left a b) (gcd_dvd_right a b);have hd1 : a ∣ c*a:=dvd_mul_left a c;have hd2 : a ∣ gcd (c*a) (c*b):=dvd_gcd hd1 v0;have v1 : Associated (gcd (c*a) (c*b)) (c*gcd a b):=gcd_mul_left' c a b;have hd3 : a ∣ c*gcd a b:=hd2.trans v1.dvd;exact (hu.dvd_mul_right.mp hd3)
lemma Qi {K : Type} [Field K] {P : P2 K} {d : ℕ}
    (hP : P≠0) (v0 : P.IsHomogeneous d) : P.totalDegree=d:=by
  apply le_antisymm
  . exact v0.totalDegree_le
  . obtain ⟨e,he⟩:=Zm.mpr hP
    have v1 : e.degree=d:=by rw [← Qd];exact v0 (ze.mp he)
    rw [← v1];exact Qf he
lemma Qj {K : Type} [Field K] {P : P2 K} (hP : P≠0) :
    zf P.totalDegree P≠0:=by
  obtain ⟨e,he,v0⟩:=Finset.exists_max_image P.support Z8 (Zm.mpr hP)
  have htd : P.totalDegree=e.degree:=by
    apply le_antisymm
    . rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun d hd=>by
        have hle:=v0 d hd;rwa [yy,yy] at hle
    . exact Qf he
  intro h0;have hc:=congrArg (z4 e) h0;rw [zm,zQ,if_pos htd.symm] at hc;exact ze.mp he hc
lemma Qk {K : Type} [Field K] (P Q : P2 K) :
    zf (P.totalDegree+Q.totalDegree) (P*Q) =
      zf P.totalDegree P *
        zf Q.totalDegree Q:=by
  ext d
  rw [zm,zG,zG]
  split_ifs with hd
  . refine zp rfl fun pq hpq=>?_
    have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq
    have hdeg : pq.1.degree+pq.2.degree=P.totalDegree+Q.totalDegree:=by
      rw [← map_add,v0,hd]
    by_cases h1 : pq.1.degree=P.totalDegree
    . rw [zm,if_pos h1,
          zm,if_pos (by omega)]
    . by_cases h1gt : P.totalDegree<pq.1.degree
      . have hz1 : z4 pq.1 P=0:=by
          by_contra hc
          have hle:=Qf (ze.mpr hc);omega
        rw [hz1,zero_mul,zm,if_neg h1,zero_mul]
      . have h2gt : Q.totalDegree<pq.2.degree:=by omega
        have hz2 : z4 pq.2 Q=0:=by
          by_contra hc
          have hle:=Qf (ze.mpr hc);omega
        rw [hz2,mul_zero,zm,if_neg h1,zero_mul]
  . symm
    rw [← zG]
    exact ((Zu P.totalDegree P).mul
      (Zu Q.totalDegree Q)).coeff_eq_zero hd
lemma Ql {K : Type} [Field K] {P Q : P2 K}
    (hP : P≠0) (hQ : Q≠0) :
    zf (P.support.inf' (Zm.mpr hP) Z8 +
        Q.support.inf' (Zm.mpr hQ) Z8) (P*Q) =
      zf (P.support.inf' (Zm.mpr hP) Z8) P *
        zf (Q.support.inf' (Zm.mpr hQ) Z8) Q:=by
  let a:=P.support.inf' (Zm.mpr hP) Z8;let b:=Q.support.inf' (Zm.mpr hQ) Z8
  ext d
  rw [zm,zG,zG]
  split_ifs with hd
  . refine zp rfl fun pq hpq=>?_
    have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;have hdeg : pq.1.degree+pq.2.degree=a+b:=by rw [← map_add,v0,hd]
    by_cases h1 : pq.1.degree=a
    . rw [zm,if_pos h1,
          zm,if_pos (by omega)]
    . by_cases h1lt : pq.1.degree<a
      . have hz1 : z4 pq.1 P=0:=by
          by_contra hc
          have hge : a≤pq.1.degree:=yr Z8 (ze.mpr hc);omega
        rw [hz1,zero_mul,zm,if_neg h1,zero_mul]
      . have h2lt : pq.2.degree<b:=by omega
        have hz2 : z4 pq.2 Q=0:=by
          by_contra hc
          have hge : b≤pq.2.degree:=yr Z8 (ze.mpr hc);omega
        rw [hz2,mul_zero,zm,if_neg h1,zero_mul]
  . symm
    rw [← zG]
    exact ((Zu a P).mul
      (Zu b Q)).coeff_eq_zero hd
lemma Qm {K : Type} [Field K] {P Q : P2 K} {d : ℕ}
    (hP : P≠0) (hQ : Q≠0) (hPQ : (P*Q).IsHomogeneous d) :
    P.IsHomogeneous P.totalDegree∧Q.IsHomogeneous Q.totalDegree ∧
      P.totalDegree+Q.totalDegree=d:=by
  let a:=P.support.inf' (Zm.mpr hP) Z8;let b:=Q.support.inf' (Zm.mpr hQ) Z8
  have ha_le : a≤P.totalDegree:=by
    obtain ⟨e,he⟩:=Zm.mpr hP;exact (yr Z8 he).trans (Qf he)
  have hb_le : b≤Q.totalDegree:=by
    obtain ⟨e,he⟩:=Zm.mpr hQ;exact (yr Z8 he).trans (Qf he)
  have v5 : zf (P.totalDegree+Q.totalDegree) (P*Q)≠0:=by
    rw [Qk];exact mul_ne_zero (Qj hP)
      (Qj hQ)
  have v2 : zf a P≠0:=by
    obtain ⟨e,he,v0⟩:=z1b P.support Z8 (Zm.mpr hP);have hea : e.degree=a:=le_antisymm
      (Finset.le_inf' _ _ fun x hx=>v0 x hx) (yr _ he)
    intro h0;have hc:=congrArg (z4 e) h0;rw [zm,zQ,if_pos hea] at hc;exact ze.mp he hc
  have v4 : zf b Q≠0:=by
    obtain ⟨e,he,v0⟩:=z1b Q.support Z8 (Zm.mpr hQ);have heb : e.degree=b:=le_antisymm
      (Finset.le_inf' _ _ fun x hx=>v0 x hx) (yr _ he)
    intro h0;have hc:=congrArg (z4 e) h0;rw [zm,zQ,if_pos heb] at hc;exact ze.mp he hc
  have v1 : zf (a+b) (P*Q)≠0:=by
    rw [Ql hP hQ];exact mul_ne_zero v2 v4
  have v3 : P.totalDegree+Q.totalDegree=d:=by
    by_contra hne
    apply v5;ext e;rw [zm,zQ]
    split_ifs with he
    . exact hPQ.coeff_eq_zero (by omega)
    . rfl
  have hbot_eq : a+b=d:=by
    by_contra hne
    apply v1;ext e;rw [zm,zQ]
    split_ifs with he
    . exact hPQ.coeff_eq_zero (by omega)
    . rfl
  have ha_eq : a=P.totalDegree:=by omega
  have hb_eq : b=Q.totalDegree:=by omega
  refine ⟨?_,?_,v3⟩
  . intro e he
    rw [Qd];have h1 : a≤e.degree:=yr Z8 (ze.mpr he);have h2 : e.degree≤P.totalDegree:=Qf (ze.mpr he);omega
  . intro e he
    rw [Qd];have h1 : b≤e.degree:=yr Z8 (ze.mpr he);have h2 : e.degree≤Q.totalDegree:=Qf (ze.mpr he);omega
lemma Qn {K : Type} [Field K] {P Q : P2 K} {a b : ℕ}
    (hQ : Q≠0) (v2 : P.IsHomogeneous a) (v3 : Q.IsHomogeneous b) (v4 : P ∣ Q) :
    a≤b∧∃ R : P2 K,Q=P*R∧R.IsHomogeneous (b - a):=by
  obtain ⟨R,hR⟩:=v4;have v0 : P≠0:=fun h0=>by rw [h0,zero_mul] at hR;exact hQ hR
  have v1 : R≠0:=fun h0=>by rw [h0,mul_zero] at hR;exact hQ hR
  have ⟨_,v5,hsum⟩:=Qm v0 v1 (hR ▸ v3);have hPa : P.totalDegree=a:=Qi v0 v2;have hRb : R.totalDegree=b - a:=by omega
  exact ⟨by omega,R,hR,hRb ▸ v5⟩
lemma Qo {K : Type} [Field K] {U V P Q : P2 K} {A B dP : ℕ}
    (v1 : IsRelPrime U V) (hU : U.IsHomogeneous A) (hV : V.IsHomogeneous B)
    (hU_ne : U≠0) (v3 : V≠0)
    (hP : P.IsHomogeneous dP) (hdP : dP<B) (heq : P*U=Q*V) :
    P=0∧Q=0:=by
  have v0 : V ∣ P:=Qh v1.symm ⟨Q,by rw [heq,mul_comm]⟩
  have hP0 : P=0:=by
    by_contra v2
    have ⟨hle,_⟩:=Qn v2 hV hP v0;omega
  refine ⟨hP0,?_⟩
  rw [hP0,zero_mul] at heq;exact (mul_eq_zero.mp heq.symm).resolve_right v3
lemma Qp {K : Type} [Field K] {U V : P2 K} {A B : ℕ}
    (hA : 1≤A) (hB : 1≤B) (v3 : IsRelPrime U V)
    (hU : U.IsHomogeneous A) (hV : V.IsHomogeneous B) (v0 : U≠0) (v8 : V≠0)
    (H : P2 K) (hH : H.IsHomogeneous (A+B - 1)) :
    ∃ P Q : P2 K,P.IsHomogeneous (B - 1)∧Q.IsHomogeneous (A - 1)∧H=P*U+Q*V:=by
  let S₁:=Yi (Fin 2) K (B - 1);let S₂:=Yi (Fin 2) K (A - 1);let T:=Yi (Fin 2) K (A+B - 1);have v7 : B - 1+A=A+B - 1:=by omega
  have v6 : A - 1+B=A+B - 1:=by omega
  let Φ : (S₁ × S₂) →ₗ[K] T :=
    { toFun:=fun pq =>
        ⟨pq.1.val*U+pq.2.val*V,by
          rw [z17]
          exact (v7 ▸ (pq.1.prop.mul hU)).add (v6 ▸ (pq.2.prop.mul hV))⟩
      map_add':=fun x y=>by apply Subtype.ext;simp only [Prod.fst_add,Prod.snd_add,z18];ring
      map_smul':=fun c x=>by
        apply Subtype.ext
        simp only [Prod.smul_fst,Prod.smul_snd,z19,z1a,
          smul_add,smul_mul_assoc] }
  have v4 : Zj Φ:=by
    rw [injective_iff_map_eq_zero];intro ⟨⟨P,hP⟩,⟨Q,hQ⟩⟩ h0;have h0' : P*U+Q*V=0:=congrArg Subtype.val h0;have heq : P*U=(-Q)*V:=by linear_combination h0'
    have ⟨hP0,hQ0⟩:=Qo v3 hU hV v0 v8 hP (by omega) heq
    have v5 : Q=0:=by linear_combination -hQ0
    exact Zh (Subtype.ext hP0) (Subtype.ext v5)
  have : Module.Finite K S₁:=z0d (by rw [Qg];omega)
  have : Module.Finite K S₂:=z0d (by rw [Qg];omega)
  have : Module.Finite K T:=z0d (by rw [Qg];omega)
  have v1 : z8 K (S₁ × S₂)=z8 K T:=by
    rw [Module.finrank_prod,Qg,Qg,
      Qg]
    omega
  have v2 : yp Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank v1).mp v4
  obtain ⟨⟨⟨P,hP⟩,⟨Q,hQ⟩⟩,hPQ⟩:=v2 ⟨H,hH⟩;exact ⟨P,Q,hP,hQ,(congrArg Subtype.val hPQ).symm⟩
lemma Qq {K : Type} [Field K] {U V : P2 K} {A B : ℕ}
    (hA : 1≤A) (hB : 1≤B) (v2 : IsRelPrime U V)
    (hU : U.IsHomogeneous A) (hV : V.IsHomogeneous B) (v0 : U≠0) (v5 : V≠0)
    {h : ℕ} (hh : A+B - 1≤h) {H : P2 K} (hH : H.IsHomogeneous h) :
    H ∈ zd ({U,V} : Set (P2 K)):=by
  have v3 : H=∑ d ∈ H.support,z6 d (z4 d H):=by
    ext e;simp
  rw [v3]
  refine yU _ fun d hd=>?_
  have hdeg : d 0+d 1=h:=by
    rw [← Qe];exact hH (ze.mp hd)
  let E:=A+B - 1;let i₁:=min (d 0) E;let j₁:=E - i₁;have hi₁ : i₁≤d 0:=min_le_left _ _;have hi₁E : i₁≤E:=min_le_right _ _;have hj₁ : j₁≤d 1:=by omega
  have v1 : (z6 (q0 i₁ j₁) (1 : K) : P2 K).IsHomogeneous E:=by
    intro e he;rw [zj] at he
    split_ifs at he with h'
    . rw [← h',Qe,mkExp_zero,mkExp_one];omega
    . exact absurd rfl he
  obtain ⟨P,Q,_,_,hPQ⟩:=Qp hA hB v2 hU hV v0 v5 _ v1
  have v6 : z6 (q0 i₁ j₁) (1 : K) ∈ zd ({U,V} : Set (P2 K)):=by
    rw [hPQ];exact Zy _ (zE _ P (zJ (by simp)))
      (zE _ Q (zJ (by simp)))
  have v4 : z6 d (z4 d H) =
      z6 (q0 (d 0 - i₁) (d 1 - j₁)) (z4 d H) *
        z6 (q0 i₁ j₁) 1:=by
    rw [zK,mul_one,q2,zi hi₁,
        zi hj₁,← q1 d]
  rw [v4];exact zE _ _ v6
lemma Qr {K : Type} [Field K] {U : P2 K} {A : ℕ}
    (hU : U.IsHomogeneous A) (P : P2 K) (h : ℕ) :
    zf h (P*U) =
      if h<A then 0 else zf (h - A) P*U:=by
  by_cases hlt : h<A
  . rw [if_pos hlt]
    ext d
    rw [zm,zQ]
    split_ifs with hd
    . rw [zG]
      refine zl fun pq hpq=>?_
      have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;have v1 : pq.1.degree+pq.2.degree=h:=by rw [← map_add,v0,hd]
      rw [hU.coeff_eq_zero (by omega),mul_zero]
    . rfl
  . rw [if_neg hlt]
    ext d
    rw [zm]
    split_ifs with hd
    . rw [zG,zG]
      refine zp rfl fun pq hpq=>?_
      have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;have v1 : pq.1.degree+pq.2.degree=h:=by rw [← map_add,v0,hd]
      by_cases h2 : pq.2.degree=A
      . rw [zm,if_pos (by omega)]
      . rw [hU.coeff_eq_zero h2,mul_zero,mul_zero]
    . symm
      rw [zG]
      refine zl fun pq hpq=>?_
      have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq
      by_cases h2 : pq.2.degree=A
      . rw [zm,if_neg (by
          have v1 : pq.1.degree+pq.2.degree=d.degree:=by rw [← map_add,v0]
          omega),zero_mul]
      . rw [hU.coeff_eq_zero h2,mul_zero]
lemma Qs {K : Type} [Field K] {U V : P2 K} {A B : ℕ}
    (v7 : IsRelPrime U V)
    (hU : U.IsHomogeneous A) (hV : V.IsHomogeneous B) (v3 : U≠0) (v1 : V≠0)
    {h : ℕ} (hh : h<A+B) {H : P2 K} (hH : H.IsHomogeneous h)
    (v2 : H ∈ zd ({U,V} : Set (P2 K))) :
    ∃! pq : P2 K × P2 K,
      H=pq.1*U+pq.2*V ∧
      (h<A→pq.1=0)∧(A≤h→pq.1.IsHomogeneous (h - A)) ∧
      (h<B→pq.2=0)∧(B≤h→pq.2.IsHomogeneous (h - B)):=by
  rw [ZT] at v2;obtain ⟨P₀,Q₀,hPQ₀⟩:=v2;let P:=if h<A then 0 else zf (h - A) P₀;let Q:=if h<B then 0 else zf (h - B) Q₀
  have v0 : H=P*U+Q*V:=by
    have h1:=congrArg (zf h) hPQ₀.symm
    have va : zf h H=H:=by
      ext d;rw [zm]
      split_ifs with hd;· rfl
      . exact (hH.coeff_eq_zero hd).symm
    rw [va,map_add,Qr hU,Qr hV] at h1;rw [h1];simp only [P,Q]
    split_ifs <;> simp
  refine ⟨(P,Q),⟨v0,fun hlt=>if_pos hlt,fun hge=>by
      simp only [P,if_neg (not_lt.mpr hge)]
      exact Zu (h - A) P₀,
    fun hlt=>if_pos hlt,fun hge=>by
      simp only [Q,if_neg (not_lt.mpr hge)]
      exact Zu (h - B) Q₀⟩,?_⟩
  rintro ⟨P',Q'⟩ ⟨v9,v8,vb,hQ'0,hQ'h⟩;have heq : (P' - P)*U=(Q - Q')*V:=by linear_combination v0 - v9
  by_cases hlt : h<A
  . have hP1 : P=0:=if_pos hlt
    have hP2 : P'=0:=v8 hlt;rw [hP1,hP2,sub_self,zero_mul] at heq;have v4 : Q - Q'=0:=(mul_eq_zero.mp heq.symm).resolve_right v1;exact Zh (by rw [hP1,hP2]) (by linear_combination -v4)
  . have hge : A≤h:=not_lt.mp hlt
    have v6 : P.IsHomogeneous (h - A):=by
      simp only [P,if_neg hlt];exact Zu (h - A) P₀
    have v5 : (P' - P).IsHomogeneous (h - A):=(vb hge).sub v6;have ⟨hd1,hd2⟩:=Qo v7 hU hV v3 v1 v5 (by omega) heq
    exact Zh (by linear_combination hd1) (by linear_combination -hd2)
lemma Qt {K : Type} [Field K] {W : P2 K} {d : ℕ} (hW : W.IsHomogeneous d) (y : K) :
    zg ![0,y] W=z4 (q0 0 d) W*y^d:=by
  rw [YJ]
  by_cases v0 : q0 0 d ∈ W.support
  . rw [zz (q0 0 d)]
    . simp [zL,mkExp_zero,mkExp_one]
    . intro e he hne
      have v1 : e 0+e 1=d:=by rw [← Qe];exact hW (ze.mp he)
      have he0 : e 0≠0:=by
        intro h0;apply hne;rw [q1 e,h0];congr 1;omega
      simp [zL,zero_pow he0]
    . intro h;exact absurd v0 h
  . rw [Zp.mp v0,zero_mul]
    refine zl fun e he=>?_
    have v1 : e 0+e 1=d:=by rw [← Qe];exact hW (ze.mp he)
    have he0 : e 0≠0:=by
      intro h0;apply v0;have : e=q0 0 d:=by rw [q1 e,h0];congr 1;omega
      rwa [← this]
    simp [zL,zero_pow he0]
lemma Qu {K : Type} [Field K] {W : P2 K} {d : ℕ} (hW : W.IsHomogeneous d) (x : K) :
    zg ![x,0] W=z4 (q0 d 0) W*x^d:=by
  rw [YJ]
  by_cases v0 : q0 d 0 ∈ W.support
  . rw [zz (q0 d 0)]
    . simp [zL,mkExp_zero,mkExp_one]
    . intro e he hne
      have v1 : e 0+e 1=d:=by rw [← Qe];exact hW (ze.mp he)
      have he1 : e 1≠0:=by
        intro h0;apply hne;rw [q1 e,h0];congr 1;omega
      simp [zL,zero_pow he1]
    . intro h;exact absurd v0 h
  . rw [Zp.mp v0,zero_mul]
    refine zl fun e he=>?_
    have v1 : e 0+e 1=d:=by rw [← Qe];exact hW (ze.mp he)
    have he1 : e 1≠0:=by
      intro h0;apply v0;have : e=q0 d 0:=by rw [q1 e,h0];congr 1;omega
      rwa [← this]
    simp [zL,zero_pow he1]
lemma Qv {K : Type} [Field K] [IsAlgClosed K]
    {W : P2 K} {d : ℕ} (hd : 1≤d) (hW : W.IsHomogeneous d) :
    ∃ x₀ y₀ : K,(x₀≠0∨y₀≠0)∧zg ![x₀,y₀] W=0:=by
  by_cases hc : z4 (q0 0 d) W=0
  . refine ⟨0,1,Or.inr one_ne_zero,?_⟩
    rw [Qt hW,hc,zero_mul]
  . let q : Polynomial K:=zC ![1,zv] W
    have v1 : q.coeff d=z4 (q0 0 d) W:=by
      have v2 : W=∑ e ∈ W.support,z6 e (z4 e W):=by
        ext e;simp
      have v5 : q=∑ e ∈ W.support,Zb (z4 e W)*zv^(e 1):=by
        conv_lhs=>rw [show q=zC ![1,zv] W from rfl,v2]
        rw [map_sum]
        refine zp rfl fun e _=>?_
        rw [Zr,Zw _ _ (fun _=>pow_zero _),
          zL]
        simp [Polynomial.algebraMap_eq]
      rw [v5,z1d];rw [zz (q0 0 d)]
      . rw [mkExp_one,z0e,Polynomial.coeff_X_pow_self,mul_one]
      . intro e he hne
        have hdeg : e 0+e 1=d:=by rw [← Qe];exact hW (ze.mp he)
        have he1 : e 1≠d:=by
          intro h1;apply hne;rw [q1 e,h1];congr 1;omega
        rw [z0e,z1e,if_neg he1.symm,mul_zero]
      . intro v4;exact absurd (ze.mpr hc) v4
    have v0 : (d : WithBot ℕ)≤q.degree:=Polynomial.le_degree_of_ne_zero (v1.symm ▸ hc)
    have v7 : q.degree≠0:=by
      intro h0;rw [h0] at v0;have hle0 : d≤0:=WithBot.coe_le_coe.mp v0;omega
    obtain ⟨y₀,hy₀⟩:=IsAlgClosed.exists_root q v7
    refine ⟨1,y₀,Or.inl one_ne_zero,?_⟩
    have v6 : Polynomial.eval y₀ q=zg ![1,y₀] W:=by
      change (z1f y₀) (zC ![1,zv] W)=_
      have v3 : (z1f y₀).comp (zC ![1,zv]).toRingHom =
          (zg ![1,y₀] : P2 K →+* K):=by
        apply z0f
        . intro a;simp
        . intro i;fin_cases i <;> simp
      exact z0g v3 W
    rw [← v6];exact hy₀
lemma Qw {K : Type} [Field K] {W : P2 K} {d : ℕ}
    (hW : W.IsHomogeneous d) {x₀ y₀ : K} (hne : x₀≠0∨y₀≠0)
    (v5 : zg ![x₀,y₀] W=0) :
    (z1 y₀*z0 0 - z1 x₀*z0 1) ∣ W:=by
  by_cases hx : x₀=0
  . subst hx
    have hy : y₀≠0:=hne.resolve_left (not_not.mpr rfl);rw [Qt hW] at v5
    have hc0 : z4 (q0 0 d) W=0 :=
      (mul_eq_zero.mp v5).resolve_right (pow_ne_zero d hy)
    have hX0 : z0 (0 : Fin 2) ∣ W:=by
      refine ⟨∑ e ∈ W.support,z6 (q0 (e 0 - 1) (e 1)) (z4 e W),?_⟩
      ext e
      rw [ZI,Z0]
      by_cases he : e ∈ W.support
      . have v4 : e 0+e 1=d:=by rw [← Qe];exact hW (ze.mp he)
        have he0 : 1≤e 0:=by
          by_contra h0;push Not at h0
          have v6 : e=q0 0 d:=by rw [q1 e];congr 1 <;> omega
          exact ze.mp he (v6 ▸ hc0)
        rw [zz e]
        . rw [z0,zK,one_mul,zj,if_pos]
          rw [q1 e];ext k;fin_cases k <;> simp [q0] <;> omega
        . intro f hf hfe
          rw [z0,zK,one_mul,zj,if_neg];intro v1;have v7 : f 0+f 1=d:=by rw [← Qe];exact hW (ze.mp hf)
          have hf0 : 1≤f 0:=by
            by_contra h0;push Not at h0
            have v0 : f=q0 0 d:=by rw [q1 f];congr 1 <;> omega
            exact ze.mp hf (v0 ▸ hc0)
          apply hfe;ext k;have hk:=congrArg (fun g=>g k) v1
          fin_cases k <;> simp [q0] at hk ⊢ <;> omega
        . intro h;exact absurd he h
      . rw [Zp.mp he]
        symm
        refine zl fun f hf=>?_
        rw [z0,zK,one_mul,zj,if_neg];intro v1;have v7 : f 0+f 1=d:=by rw [← Qe];exact hW (ze.mp hf)
        have hf0 : 1≤f 0:=by
          by_contra h0;push Not at h0
          have v0 : f=q0 0 d:=by rw [q1 f];congr 1 <;> omega
          exact ze.mp hf (v0 ▸ hc0)
        have hfe : f=e:=by
          ext k;have hk:=congrArg (fun g=>g k) v1
          fin_cases k <;> simp [q0] at hk ⊢ <;> omega
        exact he (hfe ▸ hf)
    obtain ⟨Q,hQ⟩:=hX0
    refine ⟨z1 y₀⁻¹*Q,?_⟩
    rw [map_zero,zero_mul,sub_zero,hQ]
    calc z0 0*Q=(z1 y₀*z1 y₀⁻¹)*(z0 0*Q):=by
          rw [← map_mul,mul_inv_cancel₀ hy,map_one,one_mul]
      _=z1 y₀*z0 0*(z1 y₀⁻¹*Q):=by ring
  . let t:=y₀ / x₀
    let σ : P2 K →ₐ[K] P2 K:=zC ![z0 0,z0 1+z1 t*z0 0];let τ : P2 K →ₐ[K] P2 K:=zC ![z0 0,z0 1 - z1 t*z0 0]
    have hτσ : ∀ P : P2 K,τ (σ P)=P:=fun P=>by
      have v3 : τ.comp σ=AlgHom.id K (P2 K):=by
        apply YK;intro i;fin_cases i <;> simp [σ,τ]
      exact AlgHom.congr_fun v3 P
    have hσ_hom : (σ W).IsHomogeneous d:=by
      have v2 : W=∑ e ∈ W.support,z6 e (z4 e W):=by
        ext e;simp
      rw [v2,map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he=>?_
      have v4 : e 0+e 1=d:=by rw [← Qe];exact hW (ze.mp he)
      rw [Zr,Zw _ _ (fun _=>pow_zero _),zL];have h1 : (z0 (0 : Fin 2) : P2 K).IsHomogeneous 1:=zx K 0
      have h2 : (z0 (1 : Fin 2)+z1 t*z0 0 : P2 K).IsHomogeneous 1 :=
        (zx K 1).add (by simpa using (ye (Fin 2) t).mul h1)
      have h3 : (z0 (0 : Fin 2)^e 0 : P2 K).IsHomogeneous (e 0):=by simpa using h1.pow (e 0)
      have h4 : ((z0 1+z1 t*z0 0)^e 1 : P2 K).IsHomogeneous (e 1):=by
        simpa using h2.pow (e 1)
      have h5 : (z1 (z4 e W) *
          (z0 0^e 0*(z0 1+z1 t*z0 0)^e 1) : P2 K).IsHomogeneous d:=by
        rw [← v4];simpa using (ye (Fin 2) (z4 e W)).mul (h3.mul h4)
      simpa [Zc] using h5
    have v8σ : zg ![x₀,0] (σ W)=0:=by
      have v3 : (zg ![x₀,0]).comp σ.toRingHom=zg ![x₀,y₀]:=by
        apply z0f
        . intro a;simp
        . intro i;fin_cases i
          . simp [σ]
          . simp [σ,t,div_mul_cancel₀ _ hx]
      have h1:=z0g v3 W;simpa [Yj] using h1.trans v5
    rw [Qu hσ_hom] at v8σ
    have hc0 : z4 (q0 d 0) (σ W)=0 :=
      (mul_eq_zero.mp v8σ).resolve_right (pow_ne_zero d hx)
    have hX1 : z0 (1 : Fin 2) ∣ σ W:=by
      refine ⟨∑ e ∈ (σ W).support,z6 (q0 (e 0) (e 1 - 1)) (z4 e (σ W)),?_⟩
      ext e
      rw [ZI,Z0]
      by_cases he : e ∈ (σ W).support
      . have v4 : e 0+e 1=d:=by rw [← Qe];exact hσ_hom (ze.mp he)
        have he1 : 1≤e 1:=by
          by_contra h0;push Not at h0
          have v6 : e=q0 d 0:=by rw [q1 e];congr 1 <;> omega
          exact ze.mp he (v6 ▸ hc0)
        rw [zz e]
        . rw [z0,zK,one_mul,zj,if_pos]
          rw [q1 e];ext k;fin_cases k <;> simp [q0] <;> omega
        . intro f hf hfe
          rw [z0,zK,one_mul,zj,if_neg];intro v1;have v7 : f 0+f 1=d:=by rw [← Qe];exact hσ_hom (ze.mp hf)
          have hf1 : 1≤f 1:=by
            by_contra h0;push Not at h0
            have v0 : f=q0 d 0:=by rw [q1 f];congr 1 <;> omega
            exact ze.mp hf (v0 ▸ hc0)
          apply hfe;ext k;have hk:=congrArg (fun g=>g k) v1
          fin_cases k <;> simp [q0] at hk ⊢ <;> omega
        . intro h;exact absurd he h
      . rw [Zp.mp he]
        symm
        refine zl fun f hf=>?_
        rw [z0,zK,one_mul,zj,if_neg];intro v1;have v7 : f 0+f 1=d:=by rw [← Qe];exact hσ_hom (ze.mp hf)
        have hf1 : 1≤f 1:=by
          by_contra h0;push Not at h0
          have v0 : f=q0 d 0:=by rw [q1 f];congr 1 <;> omega
          exact ze.mp hf (v0 ▸ hc0)
        have hfe : f=e:=by
          ext k;have hk:=congrArg (fun g=>g k) v1
          fin_cases k <;> simp [q0] at hk ⊢ <;> omega
        exact he (hfe ▸ hf)
    obtain ⟨Q,hQ⟩:=hX1
    have v2 : W=(z0 1 - z1 t*z0 0)*τ Q:=by
      have h1:=congrArg τ hQ;rw [hτσ,map_mul] at h1;simpa [τ] using h1
    refine ⟨-z1 x₀⁻¹*τ Q,?_⟩
    rw [v2]
    have v9 : (z1 y₀*(z0 (0 : Fin 2) : P2 K) -
          z1 x₀*(z0 (1 : Fin 2) : P2 K))*(-z1 x₀⁻¹) =
        (z0 (1 : Fin 2) : P2 K) - z1 t*(z0 (0 : Fin 2) : P2 K):=by
      calc (z1 y₀*(z0 (0 : Fin 2) : P2 K) -
            z1 x₀*(z0 (1 : Fin 2) : P2 K))*(-z1 x₀⁻¹)
          = (z1 x₀*z1 x₀⁻¹)*(z0 (1 : Fin 2) : P2 K) -
            (z1 y₀*z1 x₀⁻¹)*(z0 (0 : Fin 2) : P2 K):=by ring
        _=z1 (x₀*x₀⁻¹)*(z0 (1 : Fin 2) : P2 K) -
            z1 (y₀*x₀⁻¹)*(z0 (0 : Fin 2) : P2 K):=by rw [← map_mul,← map_mul]
        _=(z0 (1 : Fin 2) : P2 K) - z1 t*(z0 (0 : Fin 2) : P2 K):=by
            rw [mul_inv_cancel₀ hx,map_one,one_mul];simp [t,div_eq_mul_inv]
    calc (z0 1 - z1 t*z0 0)*τ Q
        = ((z1 y₀*z0 0 - z1 x₀*z0 1)*(-z1 x₀⁻¹))*τ Q :=
          congrArg (·*τ Q) v9.symm
      _=(z1 y₀*z0 0 - z1 x₀*z0 1)*(-z1 x₀⁻¹*τ Q):=by
          ring
lemma Qx {K : Type} [Field K] [IsAlgClosed K]
    {U V : P2 K} {A B : ℕ} (hU : U.IsHomogeneous A) (hV : V.IsHomogeneous B)
    (v1 : U≠0) (hV_ne : V≠0)
    (hno : ∀ x₀ y₀ : K,(x₀≠0∨y₀≠0)→zg ![x₀,y₀] U=0 →
      zg ![x₀,y₀] V≠0) :
    IsRelPrime U V:=by
  intro W hWU hWV;have v3 : W≠0:=fun h0=>v1 (zero_dvd_iff.mp (h0 ▸ hWU));obtain ⟨Q₁,hQ₁⟩:=hWU;have hQ₁_ne : Q₁≠0:=fun h0=>v1 (by rw [hQ₁,h0,mul_zero])
  have ⟨v0,_,_⟩:=Qm v3 hQ₁_ne (hQ₁ ▸ hU)
  by_cases hd : W.totalDegree=0
  . rw [hd] at v0
    have v2 : W=z1 (z4 0 W):=by
      ext e
      rw [Zn]
      split_ifs with he
      . rw [he]
      . exact v0.coeff_eq_zero (by
          intro h0;apply he;ext k;have:=q6 e k;simp;omega)
    have v4 : z4 0 W≠0:=fun h0=>v3 (by rw [v2,h0,map_zero])
    rw [v2];exact (IsUnit.mk0 _ v4).map z1
  . obtain ⟨x₀,y₀,hne,hW0⟩:=Qv (by omega) v0
    have hU0 : zg ![x₀,y₀] U=0:=by rw [hQ₁,map_mul,hW0,zero_mul]
    obtain ⟨Q₂,hQ₂⟩:=hWV;have hV0 : zg ![x₀,y₀] V=0:=by rw [hQ₂,map_mul,hW0,zero_mul]
    exact absurd hV0 (hno x₀ y₀ hne hU0)
def Qy {K : Type} [CommSemiring K] (a c D : ℕ) (P : P2 K) : Prop :=
  ∀ d : Fin 2 →₀ ℕ,z4 d P≠0→a*d 0+c*d 1=D
lemma Qz {K : Type} [CommSemiring K] (a c D : ℕ) :
    Qy a c D (0 : P2 K):=fun _ h=>absurd (zQ _) h
lemma QA {K : Type} [CommSemiring K] {a c D : ℕ} {P Q : P2 K}
    (hP : Qy a c D P) (hQ : Qy a c D Q) :
    Qy a c D (P+Q):=by
  intro d hd;rw [y1] at hd
  by_cases h1 : z4 d P=0
  . rw [h1,zero_add] at hd;exact hQ d hd
  . exact hP d h1
lemma QB {K : Type} [CommRing K] {a c D : ℕ} {P Q : P2 K}
    (hP : Qy a c D P) (hQ : Qy a c D Q) :
    Qy a c D (P - Q):=by
  intro d hd;rw [yJ] at hd
  by_cases h1 : z4 d P=0
  . rw [h1,zero_sub,neg_ne_zero] at hd;exact hQ d hd
  . exact hP d h1
lemma QC {K : Type} [CommSemiring K] {a c D₁ D₂ : ℕ} {P Q : P2 K}
    (hP : Qy a c D₁ P) (hQ : Qy a c D₂ Q) :
    Qy a c (D₁+D₂) (P*Q):=by
  intro d hd;rw [zG] at hd;obtain ⟨pq,hpq,hne⟩:=z1h hd;have h1:=hP pq.1 (left_ne_zero_of_mul hne);have h2:=hQ pq.2 (right_ne_zero_of_mul hne);have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;have h0 : d 0=pq.1 0+pq.2 0:=by rw [← v0];rfl
  have h1' : d 1=pq.1 1+pq.2 1:=by rw [← v0];rfl
  rw [h0,h1'];linarith
lemma QD {K : Type} [CommSemiring K] (a c : ℕ) (k : K) :
    Qy a c 0 (z1 k : P2 K):=by
  intro d hd;rw [Zn] at hd
  split_ifs at hd with h
  . rw [← h];simp
  . exact absurd rfl hd
lemma QE {K : Type} [CommSemiring K] (a c : ℕ) :
    Qy a c a (z0 0 : P2 K):=by
  intro d hd;rw [yZ] at hd
  split_ifs at hd with h
  . rw [← h];simp
  . exact absurd rfl hd
lemma QF {K : Type} [CommSemiring K] (a c : ℕ) :
    Qy a c c (z0 1 : P2 K):=by
  intro d hd;rw [yZ] at hd
  split_ifs at hd with h
  . rw [← h];simp
  . exact absurd rfl hd
lemma QG {K : Type} [CommSemiring K] {a c D : ℕ} {P : P2 K}
    (hP : Qy a c D P) (N : ℕ) :
    Qy a c (N*D) (P^N):=by
  induction N with
  | zero=>simpa using QD a c (1 : K)
  | succ N ih =>
    rw [pow_succ,yL];exact QC ih hP
lemma QH {K : Type} [CommRing K] {a c D : ℕ} {P : P2 K}
    (hP : Qy a c D P) (ha : a≤D) :
    Qy a c (D - a) (z7 0 P):=by
  intro d hd;rw [ZG] at hd;have hne : z4 (d+z9 0 1) P≠0:=left_ne_zero_of_mul hd;have hwt:=hP _ hne
  simp only [Zs,ZC,
    ZR (by decide : (1 : Fin 2)≠0),add_zero] at hwt
  have hmul : a*(d 0+1)=a*d 0+a:=by ring
  omega
lemma QI {K : Type} [CommRing K] {a c D : ℕ} {P : P2 K}
    (hP : Qy a c D P) (hc : c≤D) :
    Qy a c (D - c) (z7 1 P):=by
  intro d hd;rw [ZG] at hd;have hne : z4 (d+z9 1 1) P≠0:=left_ne_zero_of_mul hd;have hwt:=hP _ hne
  simp only [Zs,ZC,
    ZR (by decide : (0 : Fin 2)≠1),add_zero] at hwt
  have hmul : c*(d 1+1)=c*d 1+c:=by ring
  omega
lemma QJ {K : Type} [CommRing K] {a c D : ℕ} {P : P2 K}
    (hP : Qy a c D P) :
    z1 (a : K)*z0 0*z7 0 P +
      z1 (c : K)*z0 1*z7 1 P =
      z1 (D : K)*P:=by
  ext d
  rw [y1,Zl]
  have h0 : z4 d (z1 (a : K)*z0 0*z7 0 P) =
      (a*d 0 : K)*z4 d P:=by
    rw [mul_assoc,Zl];rw [z0,zZ]
    by_cases hle : z9 (0 : Fin 2) 1≤d
    . rw [if_pos hle,one_mul,ZG]
      let d' : Fin 2 →₀ ℕ:=d - z9 (0 : Fin 2) 1;have v1 : d'+z9 (0 : Fin 2) 1=d:=tsub_add_cancel_of_le hle
      have v2 : d' 0+1=d 0:=by
        have h1 : 1≤d 0:=by simpa using hle 0
        have h2 : d' 0=d 0 - 1:=by simp [d']
        omega
      change (a : K)*(z4 (d'+z9 0 1) P*((d' 0 : K)+1))=_;rw [v1];have v0 : (d' 0 : K)+1=(d 0 : K):=by rw [← v2];push_cast;rfl
      rw [v0];ring
    . rw [if_neg hle,mul_zero]
      have hd0 : d 0=0:=by
        by_contra hne
        apply hle;intro k;fin_cases k <;> simp <;> omega
      rw [hd0];simp
  have h1 : z4 d (z1 (c : K)*z0 1*z7 1 P) =
      (c*d 1 : K)*z4 d P:=by
    rw [mul_assoc,Zl];rw [z0,zZ]
    by_cases hle : z9 (1 : Fin 2) 1≤d
    . rw [if_pos hle,one_mul,ZG]
      let d' : Fin 2 →₀ ℕ:=d - z9 (1 : Fin 2) 1;have v1 : d'+z9 (1 : Fin 2) 1=d:=tsub_add_cancel_of_le hle
      have v2 : d' 1+1=d 1:=by
        have h1 : 1≤d 1:=by simpa using hle 1
        have h2 : d' 1=d 1 - 1:=by simp [d']
        omega
      change (c : K)*(z4 (d'+z9 1 1) P*((d' 1 : K)+1))=_;rw [v1];have v0 : (d' 1 : K)+1=(d 1 : K):=by rw [← v2];push_cast;rfl
      rw [v0];ring
    . rw [if_neg hle,mul_zero]
      have hd1 : d 1=0:=by
        by_contra hne
        apply hle;intro k;fin_cases k <;> simp <;> omega
      rw [hd1];simp
  rw [h0,h1]
  by_cases hc : z4 d P=0
  . rw [hc];ring
  . have hwt:=hP d hc
    have v0 : ((a*d 0+c*d 1 : ℕ) : K)=(D : K):=congrArg YI hwt;push_cast at v0;rw [← add_mul,v0]
noncomputable def QK {K : Type} [CommSemiring K] (a c : ℕ) : P2 K →ₐ[K] P2 K :=
  zC ![z0 0^a,z0 1^c]
lemma QL {K : Type} [Field K] {a c : ℕ} (ha : 0<a) (hc : 0<c)
    (P : P2 K) (e : Fin 2 →₀ ℕ) :
    z4 e (QK a c P) =
      if a ∣ e 0∧c ∣ e 1 then z4 (q0 (e 0 / a) (e 1 / c)) P else 0:=by
  have v3 : P=∑ d ∈ P.support,z6 d (z4 d P):=by
    ext d;simp
  conv_lhs=>rw [v3,map_sum]
  rw [Z0]
  have v4 : ∀ d : Fin 2 →₀ ℕ,
      QK a c (z6 d (z4 d P)) =
        z6 (q0 (a*d 0) (c*d 1)) (z4 d P):=fun d=>by
    simp only [QK,Zr,
      Zw _ _ (fun _=>pow_zero _),zL,zn,
      zs,Zc,← pow_mul]
    rw [z0,z0,zk,zk,
      zK,Zd,one_pow,one_pow,mul_one,mul_one]
    apply congrArg (fun x=>z6 x (z4 d P))
    ext k;fin_cases k <;> simp [q0,mul_comm]
  simp_rw [v4,zj]
  split_ifs with v1
  . obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩:=v1
    have hr' : e 0 / a=r:=by rw [hr,zN r ha]
    have hs' : e 1 / c=s:=by rw [hs,zN s hc]
    rw [hr',hs']
    by_cases v0 : q0 r s ∈ P.support
    . rw [zz (q0 r s)]
      . rw [if_pos (by simp only [mkExp_zero,mkExp_one];rw [← hr,← hs,← q1 e])]
      . intro d _ hne
        rw [if_neg];intro h;apply hne;rw [q1 d];have h0:=congrArg (fun f=>f 0) h;have h1:=congrArg (fun f=>f 1) h;simp only [mkExp_zero,mkExp_one,hr,hs] at h0 h1;rw [mul_left_cancel₀ ha.ne' h0,mul_left_cancel₀ hc.ne' h1]
      . intro h;exact absurd v0 h
    . rw [Zp.mp v0]
      refine zl fun d _=>?_
      rw [if_neg];intro h;apply v0;have h0:=congrArg (fun f=>f 0) h;have h1:=congrArg (fun f=>f 1) h;simp only [mkExp_zero,mkExp_one,hr,hs] at h0 h1
      have v2 : d=q0 r s:=by
        rw [q1 d,mul_left_cancel₀ ha.ne' h0,mul_left_cancel₀ hc.ne' h1]
      rwa [← v2]
  . refine zl fun d _=>?_
    rw [if_neg];intro h;apply v1;have h0:=congrArg (fun f=>f 0) h;have h1:=congrArg (fun f=>f 1) h;simp only [mkExp_zero,mkExp_one] at h0 h1;exact ⟨⟨d 0,h0.symm⟩,⟨d 1,h1.symm⟩⟩
lemma QM {K : Type} [Field K] {a c D : ℕ}
    (ha : 0<a) (hc : 0<c) {P : P2 K} (hP : Qy a c D P) :
    (QK a c P).IsHomogeneous D:=by
  intro e he;rw [QL ha hc] at he
  split_ifs at he with v0
  . have hwt:=hP _ he
    simp only [mkExp_zero,mkExp_one] at hwt;rw [Qe,← ZF v0.1,← ZF v0.2];exact hwt
  . exact absurd rfl he
lemma QN {K : Type} [Field K] (a c : ℕ) (P : P2 K) (x₀ y₀ : K) :
    zg ![x₀,y₀] (QK a c P) =
      zg ![x₀^a,y₀^c] P:=by
  have v0 : (zg ![x₀,y₀]).comp (QK a c).toRingHom =
      zg ![x₀^a,y₀^c]:=by
    apply z0f
    . intro k;simp
    . intro i;fin_cases i <;> simp [QK]
  exact z0g v0 P
lemma QO {a x d r : ℕ} (ha : 1≤a) (h : x+a*r=a*d+(a - 1)) :
    r≤d∧x=a*(d - r)+(a - 1)∧x / a=d - r:=by
  have hr : r≤d:=by
    by_contra hlt;push Not at hlt
    have h1 : a*(d+1)≤a*r:=zF a hlt;have h2 : a*(d+1)=a*d+a:=by ring
    omega
  have hx : x=a*(d - r)+(a - 1):=by
    have h1 : a*(d - r)+a*r=a*d:=by rw [← mul_add,zi hr]
    omega
  have v0 : x / a=d - r:=by
    rw [hx,zA (by omega : 0<a),zB (by omega : a - 1<a),add_zero]
  exact ⟨hr,hx,v0⟩
theorem QP {K : Type} [Field K] {a c d₁ d₂ : ℕ}
    (ha : 1≤a) (hc : 1≤c) (hd₁ : 1≤d₁) (hd₂ : 1≤d₂)
    {P₁ P₂ : P2 K} (hP₁ : Qy a c d₁ P₁) (hP₂ : Qy a c d₂ P₂)
    (hP₁_ne : P₁≠0) (hP₂_ne : P₂≠0)
    (vb : IsRelPrime (QK a c P₁) (QK a c P₂))
    {i j : ℕ} (hwt : d₁+d₂<a*(i+1)+c*(j+1)) :
    z6 (q0 i j) (1 : K) ∈ zd ({P₁,P₂} : Set (P2 K)):=by
  let U:=QK a c P₁;let V:=QK a c P₂;have ha0 : 0<a:=by omega
  have hc0 : 0<c:=by omega
  have hU : U.IsHomogeneous d₁:=QM ha0 hc0 hP₁;have hV : V.IsHomogeneous d₂:=QM ha0 hc0 hP₂
  have v9 : U≠0:=by
    intro h0;apply hP₁_ne;ext d
    have:=congrArg (z4 (q0 (a*d 0) (c*d 1))) h0
    rw [QL ha0 hc0,zQ,
      if_pos (by simp [dvd_mul_right])] at this
    simp only [mkExp_zero,mkExp_one,zN _ ha0,
      zN _ hc0,← q1] at this
    exact this
  have vg : V≠0:=by
    intro h0;apply hP₂_ne;ext d
    have:=congrArg (z4 (q0 (a*d 0) (c*d 1))) h0
    rw [QL ha0 hc0,zQ,
      if_pos (by simp [dvd_mul_right])] at this
    simp only [mkExp_zero,mkExp_one,zN _ ha0,
      zN _ hc0,← q1] at this
    exact this
  let H : P2 K:=z6 (q0 (a*i+(a - 1)) (c*j+(c - 1))) 1
  have vj : d₁+d₂ - 1≤a*i+(a - 1)+(c*j+(c - 1)):=by
    have h1 : a*(i+1)=a*i+a:=by ring
    have h2 : c*(j+1)=c*j+c:=by ring
    omega
  have ve : H.IsHomogeneous (a*i+(a - 1)+(c*j+(c - 1))):=by
    intro e he;rw [zj] at he
    split_ifs at he with h'
    . rw [← h',Qe,mkExp_zero,mkExp_one]
    . exact absurd rfl he
  have v6:=Qq hd₁ hd₂ vb hU hV v9 vg vj ve;rw [ZT] at v6;obtain ⟨A,B,hAB⟩:=v6
  let v1 : P2 K→P2 K:=fun F =>
    ∑ e ∈ F.support.filter (fun e=>e 0 % a=a - 1∧e 1 % c=c - 1),
      z6 (q0 (e 0 / a) (e 1 / c)) (z4 e F)
  have v4 : ∀ (F : P2 K) (r s : ℕ),
      z4 (q0 r s) (v1 F) =
        z4 (q0 (a*r+(a - 1)) (c*s+(c - 1))) F:=fun F r s=>by
    simp only [v1,Z0,zj];let e₀:=q0 (a*r+(a - 1)) (c*s+(c - 1))
    have va : e₀ 0 % a=a - 1:=by
      simp only [e₀,mkExp_zero,ZL];exact y2 (by omega)
    have vf : e₀ 1 % c=c - 1:=by
      simp only [e₀,mkExp_one,ZL];exact y2 (by omega)
    have v3 : e₀ 0 / a=r:=by
      simp only [e₀,mkExp_zero,zA ha0,zB (by omega : a - 1<a),add_zero]
    have v2 : e₀ 1 / c=s:=by
      simp only [e₀,mkExp_one,zA hc0,zB (by omega : c - 1<c),add_zero]
    by_cases v5 : e₀ ∈ F.support
    . rw [zz e₀]
      . rw [if_pos];rw [v3,v2]
      . intro e he hne
        rw [zc] at he;rw [if_neg];intro h;apply hne;have h0:=congrArg (fun f=>f 0) h;have h1:=congrArg (fun f=>f 1) h;simp only [mkExp_zero,mkExp_one] at h0 h1;rw [q1 e];dsimp only [e₀];congr 1
        . have:=Zq (e 0) a;rw [h0,he.2.1] at this;exact this.symm
        . have:=Zq (e 1) c;rw [h1,he.2.2] at this;exact this.symm
      . intro vk
        exact absurd (zc.mpr ⟨v5,va,vf⟩) vk
    . rw [Zp.mp v5]
      refine zl fun e he=>?_
      rw [zc] at he;rw [if_neg];intro h;apply v5;have h0:=congrArg (fun f=>f 0) h;have h1:=congrArg (fun f=>f 1) h;simp only [mkExp_zero,mkExp_one] at h0 h1
      have heq : e=e₀:=by
        rw [q1 e];dsimp only [e₀];congr 1
        . have:=Zq (e 0) a;rw [h0,he.2.1] at this;exact this.symm
        . have:=Zq (e 1) c;rw [h1,he.2.2] at this;exact this.symm
      exact heq ▸ he.1
  have vi : ∀ (F G : P2 K),v1 (F+G)=v1 F+v1 G:=fun F G=>by
    ext d;rw [q1 d,y1,v4,v4,v4,y1]
  have v7 : ∀ (F P : P2 K),v1 (F*QK a c P)=v1 F*P:=fun F P=>by
    ext d
    rw [q1 d,v4,zG,zG];let v8:=HasAntidiagonal.antidiagonal (q0 (a*d 0+(a - 1)) (c*d 1+(c - 1)));let vh:=v8.filter (fun pq=>a ∣ pq.2 0∧c ∣ pq.2 1)
    have vd : ∑ pq ∈ v8,z4 pq.1 F*z4 pq.2 (QK a c P) =
        ∑ pq ∈ vh,z4 pq.1 F*z4 pq.2 (QK a c P):=by
      rw [Finset.sum_filter]
      refine zp rfl fun pq _=>?_
      rw [QL ha0 hc0]
      split_ifs <;> simp
    rw [vd]
    refine Finset.sum_nbij'
      (fun pq=>(q0 (pq.1 0 / a) (pq.1 1 / c),q0 (pq.2 0 / a) (pq.2 1 / c)))
      (fun xy=>(q0 (a*xy.1 0+(a - 1)) (c*xy.1 1+(c - 1)),q0 (a*xy.2 0) (c*xy.2 1)))
      ?_ ?_ ?_ ?_ ?_
    . intro pq hpq
      rw [zc] at hpq;have v0:=HasAntidiagonal.mem_antidiagonal.mp hpq.1
      have h0 : pq.1 0+pq.2 0=a*d 0+(a - 1):=by
        have:=congrArg (fun f=>f 0) v0;simpa using this
      have h1 : pq.1 1+pq.2 1=c*d 1+(c - 1):=by
        have:=congrArg (fun f=>f 1) v0;simpa using this
      obtain ⟨r₂,hr₂⟩:=hpq.2.1;obtain ⟨s₂,hs₂⟩:=hpq.2.2;have ⟨hr,_,v3⟩:=QO ha (hr₂ ▸ h0);have ⟨hs,_,v2⟩:=QO hc (hs₂ ▸ h1);have vc : pq.2 0 / a=r₂:=by rw [hr₂,zN _ ha0]
      have vm : pq.2 1 / c=s₂:=by rw [hs₂,zN _ hc0]
      rw [HasAntidiagonal.mem_antidiagonal,q2,v3,v2,vc,vm,
          zi hr,zi hs]
    . intro xy hxy
      have v0:=HasAntidiagonal.mem_antidiagonal.mp hxy;have h0 : xy.1 0+xy.2 0=d 0:=by have:=congrArg (fun f=>f 0) v0;simpa using this
      have h1 : xy.1 1+xy.2 1=d 1:=by have:=congrArg (fun f=>f 1) v0;simpa using this
      rw [zc,HasAntidiagonal.mem_antidiagonal,q2]
      refine ⟨?_,by simp [dvd_mul_right]⟩
      congr 1
      . calc a*xy.1 0+(a - 1)+a*xy.2 0=a*(xy.1 0+xy.2 0)+(a - 1):=by ring
          _=a*d 0+(a - 1):=by rw [h0]
      . calc c*xy.1 1+(c - 1)+c*xy.2 1=c*(xy.1 1+xy.2 1)+(c - 1):=by ring
          _=c*d 1+(c - 1):=by rw [h1]
    . intro pq hpq
      rw [zc] at hpq;have v0:=HasAntidiagonal.mem_antidiagonal.mp hpq.1
      have h0 : pq.1 0+pq.2 0=a*d 0+(a - 1):=by
        have:=congrArg (fun f=>f 0) v0;simpa using this
      have h1 : pq.1 1+pq.2 1=c*d 1+(c - 1):=by
        have:=congrArg (fun f=>f 1) v0;simpa using this
      obtain ⟨r₂,hr₂⟩:=hpq.2.1;obtain ⟨s₂,hs₂⟩:=hpq.2.2;have ⟨_,hx0,v3⟩:=QO ha (hr₂ ▸ h0);have ⟨_,hx1,v2⟩:=QO hc (hs₂ ▸ h1);apply Zh
      . rw [q1 pq.1];simp only [mkExp_zero,mkExp_one,v3,v2,← hx0,← hx1]
      . rw [q1 pq.2];simp only [mkExp_zero,mkExp_one,hr₂,hs₂,
          zN _ ha0,zN _ hc0]
    . intro xy _
      apply Zh
      . rw [q1 xy.1];simp only [mkExp_zero,mkExp_one,
          zA ha0,zB (by omega : a - 1<a),add_zero,
          zA hc0,zB (by omega : c - 1<c),add_zero]
      . rw [q1 xy.2];simp only [mkExp_zero,mkExp_one,
          zN _ ha0,zN _ hc0]
    . intro pq hpq
      rw [zc] at hpq;have v0:=HasAntidiagonal.mem_antidiagonal.mp hpq.1
      have h0 : pq.1 0+pq.2 0=a*d 0+(a - 1):=by
        have:=congrArg (fun f=>f 0) v0;simpa using this
      have h1 : pq.1 1+pq.2 1=c*d 1+(c - 1):=by
        have:=congrArg (fun f=>f 1) v0;simpa using this
      obtain ⟨r₂,hr₂⟩:=hpq.2.1;obtain ⟨s₂,hs₂⟩:=hpq.2.2;have ⟨_,hx0,v3⟩:=QO ha (hr₂ ▸ h0);have ⟨_,hx1,v2⟩:=QO hc (hs₂ ▸ h1);rw [QL ha0 hc0,if_pos hpq.2,v4]
      congr 1
      apply congrArg (fun x=>z4 x F);rw [v3,v2,← hx0,← hx1,← q1 pq.1]
  have vl : v1 H=z6 (q0 i j) (1 : K):=by
    ext d
    rw [q1 d,v4,zj,zj]
    by_cases h : q0 i j=q0 (d 0) (d 1)
    . have hi : i=d 0:=by have:=congrArg (fun f=>f 0) h;simpa using this
      have hj : j=d 1:=by have:=congrArg (fun f=>f 1) h;simpa using this
      rw [if_pos (by rw [hi,hj]),if_pos h]
    . rw [if_neg,if_neg h]
      intro h';apply h;have h0:=congrArg (fun f=>f 0) h';have h1:=congrArg (fun f=>f 1) h';simp only [mkExp_zero,mkExp_one] at h0 h1;have hi : i=d 0:=mul_left_cancel₀ ha0.ne' (by omega)
      have hj : j=d 1:=mul_left_cancel₀ hc0.ne' (by omega)
      rw [hi,hj]
  have hEq:=congrArg v1 hAB;rw [vi,v7,v7,vl] at hEq;rw [← hEq];exact Zy _ (zE _ (v1 A) (zJ (by simp)))
    (zE _ (v1 B) (zJ (by simp)))
def QQ {K : Type} [CommSemiring K] (k l : ℕ) (F : P2 K) : Prop :=
  ∀ d : Fin 2 →₀ ℕ,d 0<k→d 1<l→z4 d F=0
lemma QR {K : Type} [Field K] (q : ℕ) (F : P2 K) :
    QQ q q F ↔ (F : S2 K) ∈ U0 q:=by
  rw [mem_variablePowerIdeal_iff]
  constructor
  . intro h d hd
    rw [zw];exact h d (hd 0) (hd 1)
  . intro h d h0 h1
    have:=h d (fun i=>by fin_cases i <;> assumption)
    rwa [zw] at this
lemma QS {K : Type} [CommSemiring K] {k l : ℕ} {F G : P2 K}
    (hF : QQ k l F) (hG : QQ k l G) : QQ k l (F+G):=fun d h0 h1=>by
  rw [y1,hF d h0 h1,hG d h0 h1,add_zero]
lemma QT {K : Type} [CommSemiring K] {k l : ℕ} (H : P2 K) {F : P2 K}
    (hF : QQ k l F) : QQ k l (H*F):=fun d h0 h1=>by
  rw [zG]
  refine zl fun pq hpq=>?_
  have v0:=HasAntidiagonal.mem_antidiagonal.mp hpq;have hp0 : pq.2 0<k:=by have:=congrArg (fun f=>f 0) v0;simp at this;omega
  have hp1 : pq.2 1<l:=by have:=congrArg (fun f=>f 1) v0;simp at this;omega
  rw [hF pq.2 hp0 hp1,mul_zero]
lemma QU {K : Type} [CommSemiring K] {k l : ℕ} {F : P2 K}
    (hF : QQ k l F) (H : P2 K) : QQ k l (F*H):=by
  rw [mul_comm];exact QT H hF
lemma QV {K : Type} [Field K] {k l : ℕ} {G₁ G₂ H : P2 K}
    (h₁ : QQ k l (H*G₁)) (h₂ : QQ k l (H*G₂))
    {Q : P2 K} (hQ : Q ∈ zd ({G₁,G₂} : Set (P2 K))) :
    QQ k l (H*Q):=by
  rw [ZT] at hQ;obtain ⟨A,B,rfl⟩:=hQ;have : H*(A*G₁+B*G₂)=A*(H*G₁)+B*(H*G₂):=by ring
  rw [this];exact QS (QT A h₁) (QT B h₂)
lemma QW {K : Type} [Field K] {p k l : ℕ} [CharP K p]
    (hpk : p ∣ k) {F : P2 K} (hF : QQ k l F) :
    QQ k l (z7 0 F):=by
  intro d h0 h1;rw [ZG]
  by_cases hlt : d 0+1<k
  . have hz:=hF (d+z9 0 1) (by simpa using hlt) (by simpa using h1)
    rw [hz,zero_mul]
  . have heq : d 0+1=k:=by omega
    have v0 : (d 0 : K)+1=(k : K):=by rw [← heq];push_cast;rfl
    rw [v0,(zO K p k).mpr hpk,mul_zero]
lemma QX {K : Type} [Field K] {p k l : ℕ} [CharP K p]
    (hpl : p ∣ l) {F : P2 K} (hF : QQ k l F) :
    QQ k l (z7 1 F):=by
  intro d h0 h1;rw [ZG]
  by_cases hlt : d 1+1<l
  . have hz:=hF (d+z9 1 1) (by simpa using h0) (by simpa using hlt)
    rw [hz,zero_mul]
  . have heq : d 1+1=l:=by omega
    have v0 : (d 1 : K)+1=(l : K):=by rw [← heq];push_cast;rfl
    rw [v0,(zO K p l).mpr hpl,mul_zero]
lemma QY {K : Type} [CommRing K] {k l : ℕ} {F : P2 K}
    (hF : QQ k l F) :
    QQ k l (z0 0*z7 0 F):=by
  intro d h0 h1;rw [z0,zZ]
  split_ifs with hle
  . rw [one_mul,ZG,tsub_add_cancel_of_le hle,hF d h0 h1,zero_mul]
  . rfl
lemma QZ {K : Type} [CommRing K] {k l : ℕ} {F : P2 K}
    (hF : QQ k l F) :
    QQ k l (z0 1*z7 1 F):=by
  intro d h0 h1;rw [z0,zZ]
  split_ifs with hle
  . rw [one_mul,ZG,tsub_add_cancel_of_le hle,hF d h0 h1,zero_mul]
  . rfl
lemma x0 {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    (t : ℕ) (F : P2 K) :
    F^p^t=∑ e ∈ F.support,z6 (p^t • e) ((z4 e F)^p^t):=by
  haveI : CharP (P2 K) p:=charP_of_injective_ringHom (yf (Fin 2) K) p
  have v0 : F=∑ e ∈ F.support,z6 e (z4 e F):=by
    ext e;simp
  conv_lhs=>rw [v0]
  induction t with
  | zero=>simp
  | succ t ih =>
    rw [pow_succ,pow_mul,ih,qa hp]
    refine zp rfl fun e _=>?_
    rw [zk,smul_smul,← pow_mul,mul_comm p (p^t),← pow_succ]
lemma x1 {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    (t : ℕ) (F : P2 K) (e : Fin 2 →₀ ℕ) :
    z4 (p^t • e) (F^p^t)=(z4 e F)^p^t:=by
  have hpt : p^t≠0:=(pow_pos hp.pos t).ne';rw [x0 hp t F,Z0]
  by_cases v0 : e ∈ F.support
  . rw [zz e]
    . simp
    . intro d _ hne
      rw [zj,if_neg];intro h;apply hne
      ext k;have:=congrArg (fun f=>f k) h;simp only [yz,smul_eq_mul] at this
      exact mul_left_cancel₀ hpt this
    . intro h;exact absurd v0 h
  . rw [Zp.mp v0,zero_pow hpt]
    refine zl fun d hd=>?_
    rw [zj,if_neg];intro h;apply v0
    have hde : d=e:=by
      ext k;have:=congrArg (fun f=>f k) h;simp only [yz,smul_eq_mul] at this
      exact mul_left_cancel₀ hpt this
    rwa [← hde]
lemma x2 {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    (t k l : ℕ) (F : P2 K) :
    QQ k l (F^p^t) ↔
      QQ ((k+p^t - 1) / p^t) ((l+p^t - 1) / p^t) F:=by
  have hpt : 0<p^t:=pow_pos hp.pos t
  have v0 : ∀ m x : ℕ,p^t*x< m ↔ x<(m+p^t - 1) / p^t:=fun m x=>by
    have hmul : p^t*(x+1)=p^t*x+p^t:=by ring
    constructor
    . intro h
      have h1 : p^t*(x+1)≤ m+p^t - 1:=by omega
      have h2:=z0i (c:=p^t) h1;rw [zN (x+1) hpt] at h2;omega
    . intro h
      have h1 : x+1≤(m+p^t - 1) / p^t:=h
      have h2 : p^t*(x+1)≤ m+p^t - 1 :=
        (zF (p^t) h1).trans (Nat.mul_div_le _ _)
      omega
  have v2 : ∀ (d : Fin 2 →₀ ℕ),(¬ p^t ∣ d 0∨¬ p^t ∣ d 1) →
      z4 d (F^p^t)=0:=fun d hnd=>by
    rw [x0 hp t F,Z0]
    refine zl fun e _=>?_
    rw [zj,if_neg];intro h
    rcases hnd with h0 | h1
    . exact h0 ⟨e 0,by have:=congrArg (fun f=>f 0) h;simpa using this.symm⟩
    . exact h1 ⟨e 1,by have:=congrArg (fun f=>f 1) h;simpa using this.symm⟩
  constructor
  . intro h e h0 h1
    have hz:=h (p^t • e) (by simpa using (v0 k (e 0)).mpr h0) (by simpa using (v0 l (e 1)).mpr h1)
    rw [x1 hp t F e] at hz;exact eq_zero_of_pow_eq_zero hz
  . intro h d h0 h1
    by_cases v1 : p^t ∣ d 0∧p^t ∣ d 1
    . obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩:=v1
      have v3 : d=p^t • q0 r s:=by
        rw [q1 d,hr,hs,q3]
      rw [v3,x1 hp t F (q0 r s),h (q0 r s)
        (by simpa using (v0 k r).mp (hr ▸ h0))
        (by simpa using (v0 l s).mp (hs ▸ h1)),zero_pow hpt.ne']
    . rw [not_and_or] at v1
      exact v2 d v1
lemma x3 {K : Type} [Field K] {q a b : ℕ}
    (ha : a<q) (hb : b<q) (F : P2 K) :
    QQ q q (z0 0^a*z0 1^b*F) ↔
      QQ (q - a) (q - b) F:=by
  have v0 : z0 (0 : Fin 2)^a*z0 1^b =
      z6 (q0 a b) (1 : K):=by
    rw [z0,z0,zk,zk,
      zK,one_pow,one_pow,one_mul]
    apply congrArg (fun x=>z6 x (1 : K))
    ext k;fin_cases k <;> simp [q0]
  rw [v0]
  constructor
  . intro h d h0 h1
    have hz:=h (q0 a b+d) (by simp;omega) (by simp;omega)
    rw [zZ,if_pos le_self_add,add_tsub_cancel_left,one_mul] at hz;exact hz
  . intro h d h0 h1
    rw [zZ]
    split_ifs with hle
    . rw [one_mul]
      have ha' : a≤d 0:=by simpa using hle 0
      have hb' : b≤d 1:=by simpa using hle 1
      exact h (d - q0 a b) (by simp [yo];omega) (by simp [yo];omega)
    . rfl
lemma x4 {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1≤N) :
    ∃ t N' : ℕ,N=p^t*N'∧¬ p ∣ N'∧1≤N':=by
  induction N using z1j with
  | h N ih =>
    by_cases v0 : p ∣ N
    . obtain ⟨M,rfl⟩:=v0
      have hM : 1≤M:=by
        by_contra h0;push Not at h0
        have : M=0:=by omega
        subst this;simp at hN
      have hlt : M<p*M:=by nlinarith [hp.two_le]
      obtain ⟨t,N',v1,hnd,hN'⟩:=ih M hlt hM
      refine ⟨t+1,N',?_,hnd,hN'⟩
      rw [pow_succ',mul_assoc,← v1]
    . exact ⟨0,N,by simp,v0,hN⟩
lemma x5 {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    (g : S2 K) (k t : ℕ) :
    p^t*nu p g k≤nu p g (k+t):=by
  induction t with
  | zero=>simp
  | succ t ih =>
    rw [pow_succ',← Nat.add_assoc,mul_assoc];exact (zF p ih).trans (qh hp g (k+t))
lemma x6 {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {g : S2 K} (hg : g ∈ U0 1) (k t : ℕ) :
    nu p g (k+t)+1≤p^t*(nu p g k+1):=by
  induction t with
  | zero=>simp
  | succ t ih =>
    rw [pow_succ',← Nat.add_assoc,mul_assoc];exact (qi hp hg (k+t)).trans (zF p ih)
lemma x7 {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {g : S2 K} (hg : g ∈ U0 1) {e t N' : ℕ} (ht : t≤e)
    (heq : nu p g e+1=p^t*N') :
    nu p g (e - t)+1=N':=by
  have h1 : p^t*nu p g (e - t)≤nu p g e:=by
    have:=x5 hp g (e - t) t
    rwa [zi ht] at this
  have h2 : nu p g e+1≤p^t*(nu p g (e - t)+1):=by
    have:=x6 hp hg (e - t) t
    rwa [zi ht] at this
  have hpt : 0<p^t:=pow_pos hp.pos t;have v0 : p^t*nu p g (e - t)<p^t*N':=by omega
  have hlt2 : nu p g (e - t)<N':=lt_of_mul_lt_mul_left v0 (Z4 _)
  have hle2 : N'≤nu p g (e - t)+1 :=
    le_of_mul_le_mul_left (by omega : p^t*N'≤p^t*(nu p g (e - t)+1)) hpt
  omega
lemma x8 {K : Type} [Field K] {a c D : ℕ}
    (hD : 1≤D) {g : P2 K} (hg : Qy a c D g) :
    (g : S2 K) ∈ U0 1:=by
  rw [← QR];intro d h0 h1;have hd0 : d 0=0:=by omega
  have hd1 : d 1=0:=by omega
  by_contra hc
  have hwt:=hg d hc;rw [hd0,hd1] at hwt;omega
theorem x9 {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {a c D : ℕ} (ha : 1≤a) (hc : 1≤c) (hDa : a<D) (hDc : c<D)
    {g : P2 K} (hg : Qy a c D g)
    (vz : z7 0 g≠0) (vh : z7 1 g≠0)
    (vx : IsRelPrime (QK a c (z7 0 g))
      (QK a c (z7 1 g))) :
    min (1 : ℝ) (((a+c : ℝ) / D) - max 0 ((D - a - c : ℝ)) / (p*D)) ≤
      U1 p (g : S2 K):=by
  have v7 : (g : S2 K) ∈ U0 1 :=
    x8 (by omega) hg
  apply qm hp;intro e he;let N:=nu p (g : S2 K) e+1;have vm : 1≤N:=Nat.succ_pos _;have v2 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
  have vl : (0 : ℝ)<(p : ℝ)^e:=pow_pos v2 e
  by_cases vd : p^e≤N
  . calc min (1 : ℝ) (((a+c : ℝ) / D) - max 0 ((D - a - c : ℝ)) / (p*D))
        ≤ 1:=min_le_left _ _
      _≤((nu p (g : S2 K) e : ℝ)+1) / (p : ℝ)^e:=by
          rw [le_div_iff₀ vl,one_mul];have : (p^e : ℝ)≤(N : ℝ):=by exact_mod_cast vd
          dsimp only [N] at this;push_cast at this;exact this
  . push Not at vd
    obtain ⟨t,N',v8,vk,vq⟩:=x4 hp vm
    have v6 : t<e:=by
      by_contra hge;push Not at hge
      have : p^e≤p^t:=Y0 hp.pos hge;have : p^t≤p^t*N':=ZM _ vq;omega
    have vC : nu p (g : S2 K) (e - t)+1=N':=x7 hp v7 v6.le v8;let q:=p^(e - t)
    have vv : p≤q:=by
      have : 1≤e - t:=by omega
      calc p=p^1:=(pow_one p).symm
        _≤p^(e - t):=Y0 hp.pos this
    have va : p ∣ q:=dvd_pow_self p (by omega : e - t≠0)
    have vb : QQ q q (g^N'):=by
      rw [QR,yh,← vC];exact qg hp v7 (e - t)
    have v4 : ¬ QQ q q (g^(N' - 1)):=by
      rw [QR,yh];have : N' - 1=nu p (g : S2 K) (e - t):=by omega
      rw [this];exact pow_nu_not_mem (p:=p) hp.one_lt.le (g : S2 K) (e - t)
    have ve : (N' : K)≠0:=by
      intro h0;exact vk ((zO K p N').mp h0)
    have vE : QQ q q (g^(N' - 1)*z7 0 g):=by
      have h1:=QW va vb
      have v3 : z7 0 (g^N')=z1 (N' : K)*(g^(N' - 1)*z7 0 g):=by
        rw [Ze,smul_eq_mul,nsmul_eq_mul,map_natCast]
      rw [v3] at h1;intro d h0 h1';have hz:=h1 d h0 h1';rw [Zl] at hz;exact (mul_eq_zero.mp hz).resolve_left ve
    have vp : QQ q q (g^(N' - 1)*z7 1 g):=by
      have h1:=QX va vb
      have v3 : z7 1 (g^N')=z1 (N' : K)*(g^(N' - 1)*z7 1 g):=by
        rw [Ze,smul_eq_mul,nsmul_eq_mul,map_natCast]
      rw [v3] at h1;intro d h0 h1';have hz:=h1 d h0 h1';rw [Zl] at hz;exact (mul_eq_zero.mp hz).resolve_left ve
    unfold QQ at v4
    push Not at v4
    obtain ⟨d₀,vB,vg,v9⟩:=v4;have hwt_d0 : a*d₀ 0+c*d₀ 1=(N' - 1)*D:=QG hg (N' - 1) d₀ v9;let b₀:=q - 1 - d₀ 0;let b₁:=q - 1 - d₀ 1;have vf : z6 (q0 b₀ b₁) (1 : K) ∉
        zd ({z7 0 g,z7 1 g} : Set (P2 K)):=by
      intro vD;have vi:=QV vE vp vD;have hz:=vi (q0 (q - 1) (q - 1)) (by simp;omega) (by simp;omega)
      rw [mul_comm,zZ,if_pos] at hz
      . rw [one_mul] at hz
        have v5 : q0 (q - 1) (q - 1) - q0 b₀ b₁=d₀:=by
          rw [q1 d₀];ext k;fin_cases k <;> simp [b₀,b₁,yo] <;> omega
        rw [v5] at hz;exact v9 hz
      . intro k;fin_cases k <;> simp [b₀,b₁] <;> omega
    have vo : a*(b₀+1)+c*(b₁+1)≤(D - a)+(D - c):=by
      by_contra hgt;push Not at hgt
      exact vf (QP ha hc (by omega) (by omega)
        (QH hg hDa.le) (QI hg hDc.le)
        vz vh vx hgt)
    have vr : (a+c)*q≤N'*D+(D - a - c):=by
      have vw : b₀+1=q - d₀ 0:=by omega
      have vt : b₁+1=q - d₀ 1:=by omega
      rw [vw,vt] at vo
      have hmul0 : a*(q - d₀ 0)+a*d₀ 0=a*q:=by
        rw [← mul_add,zi vB.le]
      have hmul1 : c*(q - d₀ 1)+c*d₀ 1=c*q:=by
        rw [← mul_add,zi vg.le]
      have hN'D : (N' - 1)*D+D=N'*D:=by
        cases N' with
        | zero=>omega
        | succ m=>simp [yL]
      have hacq : (a+c)*q=a*q+c*q:=by ring
      omega
    have vA : ((a+c : ℝ) / D) - max 0 ((D - a - c : ℝ)) / (p*D)≤(N' : ℝ) / (q : ℝ):=by
      have v1 : (0 : ℝ)<(D : ℝ):=by exact_mod_cast (by omega : 0<D)
      have vc : (0 : ℝ)<(q : ℝ):=by exact_mod_cast (by omega : 0<q)
      have h1 : ((a : ℝ)+(c : ℝ))*(q : ℝ)≤(N' : ℝ)*(D : ℝ)+max 0 ((D : ℝ) - (a : ℝ) - (c : ℝ)):=by
        have v0 : ((a+c)*q : ℝ)≤(N'*D : ℝ)+((D - a - c : ℕ) : ℝ):=by exact_mod_cast vr
        by_cases hDac : a+c≤D
        . have v5 : ((D - a - c : ℕ) : ℝ)=(D : ℝ) - (a : ℝ) - (c : ℝ):=by
            have : D - a - c+(a+c)=D:=by omega
            have hc : ((D - a - c : ℕ) : ℝ)+((a+c : ℕ) : ℝ)=(D : ℝ):=by exact_mod_cast this
            push_cast at hc;linarith
          rw [v5] at v0;have vj : (D : ℝ) - (a : ℝ) - (c : ℝ)≤ max 0 ((D : ℝ) - (a : ℝ) - (c : ℝ)):=le_max_right _ _;push_cast at v0;linarith
        . have vu : (D - a - c : ℕ)=0:=by omega
          rw [vu,Nat.cast_zero,add_zero] at v0;have vj : (0 : ℝ)≤ max 0 ((D : ℝ) - (a : ℝ) - (c : ℝ)):=le_max_left _ _;push_cast at v0;linarith
      have h2 : ((a+c : ℝ) / D) - max 0 ((D - a - c : ℝ)) / (q*D)≤(N' : ℝ) / (q : ℝ):=by
        have vy : ((a+c : ℝ) / D) - max 0 ((D - a - c : ℝ)) / (q*D) =
            (((a : ℝ)+(c : ℝ))*(q : ℝ) - max 0 ((D : ℝ) - (a : ℝ) - (c : ℝ))) / ((q : ℝ)*(D : ℝ)):=by
          field_simp
        rw [vy,div_le_div_iff₀ (mul_pos vc v1) vc];nlinarith
      have h3 : max 0 ((D - a - c : ℝ)) / (q*D)≤ max 0 ((D - a - c : ℝ)) / (p*D):=by
        apply div_le_div_of_nonneg_left (le_max_left _ _) (mul_pos v2 v1);exact mul_le_mul_of_nonneg_right (by exact_mod_cast vv) v1.le
      linarith
    have vs : (N' : ℝ) / (q : ℝ)=((nu p (g : S2 K) e : ℝ)+1) / (p : ℝ)^e:=by
      have hpe : (p : ℝ)^e=(p : ℝ)^t*(q : ℝ):=by
        have : p^e=p^t*q:=by dsimp only [q];rw [← pow_add,Ya v6.le]
        exact_mod_cast this
      have vn : ((nu p (g : S2 K) e : ℝ)+1)=(p : ℝ)^t*(N' : ℝ):=by
        have : N=p^t*N':=v8;have hc : (N : ℝ)=((p^t*N' : ℕ) : ℝ):=by exact_mod_cast this
        dsimp only [N] at hc;push_cast at hc;exact hc
      rw [hpe,vn];have hpt_ne : (p : ℝ)^t≠0:=(pow_pos v2 t).ne';have hq_ne : (q : ℝ)≠0:=by exact_mod_cast (by omega : q≠0)
      field_simp
    calc min (1 : ℝ) (((a+c : ℝ) / D) - max 0 ((D - a - c : ℝ)) / (p*D))
        ≤ ((a+c : ℝ) / D) - max 0 ((D - a - c : ℝ)) / (p*D):=min_le_right _ _
      _≤(N' : ℝ) / (q : ℝ):=vA
      _=((nu p (g : S2 K) e : ℝ)+1) / (p : ℝ)^e:=vs
theorem xa {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {a c D : ℕ} (ha : 1≤a) (hc : 1≤c) (hDa : a<D) (hDc : c<D)
    {f : S2 K} {g : P2 K}
    (v3 : (D : ENat)≤zb (wVec a c) f)
    (hin : (g : S2 K)=ZO (wVec a c) D f)
    (hg : Qy a c D g)
    (v0 : z7 0 g≠0) (v1 : z7 1 g≠0)
    (v2 : IsRelPrime (QK a c (z7 0 g))
      (QK a c (z7 1 g))) :
    min (1 : ℝ) (((a+c : ℝ) / D) - max 0 ((D - a - c : ℝ)) / (p*D)) ≤
      U1 p f:=by
  calc min (1 : ℝ) (((a+c : ℝ) / D) - max 0 ((D - a - c : ℝ)) / (p*D))
      ≤ U1 p (g : S2 K):=x9 hp ha hc hDa hDc hg v0 v1 v2
    _=U1 p (ZO (wVec a c) D f):=by rw [hin]
    _≤U1 p f:=qq hp.two_le (wVec a c) v3
set_option maxHeartbeats 800000 in
theorem xb {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {a c r α β : ℕ} (ha : 1≤a) (hac : a≤c) (hr : 1≤r) (har : 2≤a*r)
    (η : Fin r→K) (hη_ne : ∀ i,η i≠0) (hη_inj : Zj η)
    (v1 : ¬ p ∣ a*c*r)
    (hS1 : ((a+c : ℝ) / (a*α+c*β+a*c*r : ℕ))≤1)
    (hSα : ((a+c : ℝ) / (a*α+c*β+a*c*r : ℕ))*α≤1)
    (hSβ : ((a+c : ℝ) / (a*α+c*β+a*c*r : ℕ))*β≤1) :
    let G₁ : P2 K:=∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c);let g : P2 K:=z0 0^α*z0 1^β*G₁;let D : ℕ:=a*α+c*β+a*c*r;let S : ℝ:=(a+c : ℝ) / D
    S - (1 - S) / (p : ℝ)≤U1 p (g : S2 K):=by
  intro G₁ g D S;have hc : 1≤c:=le_trans ha hac;have hD₁_pos : 1≤a*c*r:=by nlinarith
  have vk : ¬ p ∣ a:=fun h=>v1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h c) r);have vz : ¬ p ∣ c:=fun h=>v1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) r);have vs : ¬ p ∣ r:=fun h=>v1 (dvd_mul_of_dvd_right h (a*c));let D₁:=a*c*r
  have hG₁_hom : Qy a c D₁ G₁:=by
    have v5 : ∀ s : Finset (Fin r),
        Qy a c (s.card*(a*c))
          (∏ i ∈ s,(z0 1^a - z1 (η i)*z0 0^c)):=by
      intro s
      induction s using ZZ with
      | empty=>simpa using QD a c (1 : K)
      | insert i s hi ih =>
        rw [y0 hi,Finset.card_insert_of_notMem hi,yL,add_comm]
        refine QC ?_ ih
        refine QB ?_ ?_
        . exact QG (QF (K:=K) a c) a
        . have h2:=QC (QD a c (η i)) (QG (QE (K:=K) a c) c)
          simpa [mul_comm] using h2
    have vn:=v5 Finset.univ;simp only [ys,Fintype.card_fin] at vn;have : r*(a*c)=D₁:=by dsimp only [D₁];ring
    rwa [this] at vn
  have vK : Qy a c D g:=by
    dsimp only [g,D];have h1:=QG (QE (K:=K) a c) α;have h2:=QG (QF (K:=K) a c) β;rw [mul_comm α a] at h1;rw [mul_comm β c] at h2;exact QC (QC h1 h2) hG₁_hom
  have vW : (g : S2 K) ∈ U0 1 :=
    x8 (by dsimp only [D];omega) vK
  let θ₁ : P2 K→P2 K:=fun F=>if α=0 then z7 0 F else z0 0*z7 0 F;let θ₂ : P2 K→P2 K:=fun F=>if β=0 then z7 1 F else z0 1*z7 1 F;let d₁:=if α=0 then D₁ - a else D₁;let d₂:=if β=0 then D₁ - c else D₁
  have hd₁_pos : 1≤d₁:=by
    dsimp only [d₁,D₁]
    split_ifs
    . have : a*c*r=c*(a*r):=by ring
      have : 2*c≤a*c*r:=by nlinarith
      omega
    . nlinarith
  have hd₂_pos : 1≤d₂:=by
    dsimp only [d₂,D₁]
    split_ifs
    . have : a*c*r=c*(a*r):=by ring
      have : 2*c≤a*c*r:=by nlinarith
      omega
    . nlinarith
  have hθ₁_hom : Qy a c d₁ (θ₁ G₁):=by
    dsimp only [θ₁,d₁]
    split_ifs
    . exact QH hG₁_hom (by dsimp only [D₁];nlinarith)
    . have h1:=QC (QE (K:=K) a c)
        (QH hG₁_hom (by dsimp only [D₁];nlinarith))
      rwa [YL (by dsimp only [D₁];nlinarith)] at h1
  have hθ₂_hom : Qy a c d₂ (θ₂ G₁):=by
    dsimp only [θ₂,d₂]
    split_ifs
    . exact QI hG₁_hom (by dsimp only [D₁];nlinarith)
    . have h1:=QC (QF (K:=K) a c)
        (QI hG₁_hom (by dsimp only [D₁];nlinarith))
      rwa [YL (by dsimp only [D₁];nlinarith)] at h1
  have vr : ∀ (k : Fin 2) (s : Finset (Fin r)) (f : Fin r→P2 K),
      z7 k (∏ i ∈ s,f i) =
        ∑ i ∈ s,(∏ j ∈ s.erase i,f j)*z7 k (f i):=by
    intro k s f
    induction s using ZZ with
    | empty=>simp
    | insert i s hi ih =>
      rw [y0 hi,ZB,ih,y9 hi,
          z1l hi,smul_eq_mul,smul_eq_mul,ZI,add_comm]
      congr 1
      refine zp rfl fun j hj=>?_
      have hji : j≠i:=fun h=>hi (h ▸ hj);rw [z1m hji.symm,y0 (by simp [hi])]
      ring
  have vA₁ : z7 0 G₁ =
      ∑ i : Fin r,(∏ j ∈ Finset.univ.erase i,(z0 1^a - z1 (η j)*z0 0^c)) *
        (-z1 (η i*(c : K))*z0 0^(c - 1)):=by
    dsimp only [G₁];rw [vr]
    refine zp rfl fun i _=>?_
    congr 1
    simp only [map_sub,Ze,yt (by decide : (1 : Fin 2)≠0),
      ZB,Z7,yu,
      smul_eq_mul,nsmul_eq_mul,map_mul,map_natCast,mul_zero,zero_mul,mul_one,add_zero,zero_sub]
    ring
  have vh₁ : z7 1 G₁ =
      ∑ i : Fin r,(∏ j ∈ Finset.univ.erase i,(z0 1^a - z1 (η j)*z0 0^c)) *
        (z1 (a : K)*z0 1^(a - 1)):=by
    dsimp only [G₁];rw [vr]
    refine zp rfl fun i _=>?_
    congr 1
    simp only [map_sub,Ze,yu,
      ZB,Z7,yt (by decide : (0 : Fin 2)≠1),
      smul_eq_mul,nsmul_eq_mul,map_natCast,mul_zero,mul_one,add_zero,sub_zero]
  have hθ₁_eval_x0 : ∀ x' : K,x'≠0→zg ![x',0] (θ₁ G₁)≠0:=by
    intro x' hx'
    have V6 : zg ![x',0] (z7 0 G₁) =
        (r : K)*(c : K)*(∏ i : Fin r,(-η i))*x'^(c*r - 1):=by
      rw [vA₁,map_sum];have vc : ∀ i : Fin r,zg ![x',0]
          ((∏ j ∈ Finset.univ.erase i,(z0 1^a - z1 (η j)*z0 0^c)) *
            (-z1 (η i*(c : K))*z0 0^(c - 1))) =
          (c : K)*(∏ j : Fin r,(-η j))*x'^(c*r - 1):=by
        intro i;rw [map_mul,map_prod]
        have vb : ∀ j ∈ Finset.univ.erase i,
            zg ![x',0] (z0 1^a - z1 (η j)*z0 0^c) =
              (-η j)*x'^c:=fun j _=>by
          simp [zero_pow (by omega : a≠0)]
        rw [zX rfl vb,Yk,z1n,
            z1o (zo i),ys,Fintype.card_fin]
        simp only [map_mul,map_neg,ZD,map_pow,Z1,
          zn]
        have vJ : (∏ j ∈ Finset.univ.erase i,(-η j))*(-η i)=∏ j : Fin r,(-η j):=by
          rw [mul_comm];exact ZU Finset.univ (fun j : Fin r=>-η j) (zo i)
        have va : (x'^c)^(r - 1)*x'^(c - 1)=x'^(c*r - 1):=by
          rw [← pow_mul,← pow_add]
          congr 1;cases r with | zero=>omega | succ m=>simp [Nat.mul_succ];omega
        calc (∏ j ∈ Finset.univ.erase i,(-η j))*(x'^c)^(r - 1)*(-(η i*(c : K))*x'^(c - 1))
            = (c : K)*((∏ j ∈ Finset.univ.erase i,(-η j))*(-η i))*((x'^c)^(r - 1)*x'^(c - 1)):=by ring
          _=(c : K)*(∏ j : Fin r,(-η j))*x'^(c*r - 1):=by rw [vJ,va]
      rw [zp rfl (fun i _=>vc i),yk,ys,
          Fintype.card_fin,nsmul_eq_mul]
      ring
    have v7 : (r : K)≠0:=fun h0=>vs ((zO K p r).mp h0);have vT : (c : K)≠0:=fun h0=>vz ((zO K p c).mp h0)
    have v4 : (∏ i : Fin r,(-η i))≠0 :=
      Y1.mpr fun i _=>neg_ne_zero.mpr (hη_ne i)
    have vg : zg ![x',0] (z7 0 G₁)≠0:=by
      rw [V6];exact mul_ne_zero (mul_ne_zero (mul_ne_zero v7 vT) v4) (pow_ne_zero _ hx')
    dsimp only [θ₁]
    split_ifs
    . exact vg
    . rw [map_mul,Z1,zn]
      exact mul_ne_zero hx' vg
  have hθ₂_eval_0y : ∀ y' : K,y'≠0→zg ![0,y'] (θ₂ G₁)≠0:=by
    intro y' hy'
    have V2 : zg ![0,y'] (z7 1 G₁) =
        (r : K)*(a : K)*y'^(a*r - 1):=by
      rw [vh₁,map_sum];have vc : ∀ i : Fin r,zg ![0,y']
          ((∏ j ∈ Finset.univ.erase i,(z0 1^a - z1 (η j)*z0 0^c)) *
            (z1 (a : K)*z0 1^(a - 1))) =
          (a : K)*y'^(a*r - 1):=by
        intro i;rw [map_mul,map_prod]
        have vb : ∀ j ∈ Finset.univ.erase i,
            zg ![0,y'] (z0 1^a - z1 (η j)*z0 0^c) =
              y'^a:=fun j _=>by
          simp [zero_pow (by omega : c≠0)]
        rw [zX rfl vb,z1n,
            z1o (zo i),ys,Fintype.card_fin]
        simp only [map_mul,ZD,map_pow,Z1,zs,
          Yl]
        have va : (y'^a)^(r - 1)*y'^(a - 1)=y'^(a*r - 1):=by
          rw [← pow_mul,← pow_add]
          congr 1;cases r with | zero=>omega | succ m=>simp [Nat.mul_succ];omega
        calc (y'^a)^(r - 1)*((a : K)*y'^(a - 1))
            = (a : K)*((y'^a)^(r - 1)*y'^(a - 1)):=by ring
          _=(a : K)*y'^(a*r - 1):=by rw [va]
      rw [zp rfl (fun i _=>vc i),yk,ys,
          Fintype.card_fin,nsmul_eq_mul]
      ring
    have v7 : (r : K)≠0:=fun h0=>vs ((zO K p r).mp h0);have v6 : (a : K)≠0:=fun h0=>vk ((zO K p a).mp h0)
    have vm : zg ![0,y'] (z7 1 G₁)≠0:=by
      rw [V2];exact mul_ne_zero (mul_ne_zero v7 v6) (pow_ne_zero _ hy')
    dsimp only [θ₂]
    split_ifs
    . exact vm
    . rw [map_mul,Z1]
      exact mul_ne_zero hy' vm
  have hθ₁_ne : θ₁ G₁≠0:=fun h0=>hθ₁_eval_x0 1 one_ne_zero (by rw [h0,map_zero])
  have hθ₂_ne : θ₂ G₁≠0:=fun h0=>hθ₂_eval_0y 1 one_ne_zero (by rw [h0,map_zero])
  have vM : IsRelPrime (QK a c (θ₁ G₁)) (QK a c (θ₂ G₁)):=by
    have vw : QK a c (θ₁ G₁)≠0:=fun h0=>by
      have:=congrArg (zg ![1,0]) h0
      rw [QN,one_pow,zero_pow (by omega : c≠0),map_zero] at this
      exact hθ₁_eval_x0 1 one_ne_zero this
    have vU : QK a c (θ₂ G₁)≠0:=fun h0=>by
      have:=congrArg (zg ![0,1]) h0
      rw [QN,zero_pow (by omega : a≠0),one_pow,map_zero] at this
      exact hθ₂_eval_0y 1 one_ne_zero this
    refine Qx
      (QM (by omega) (by omega) hθ₁_hom)
      (QM (by omega) (by omega) hθ₂_hom) vw vU ?_
    intro x₀ y₀ hne hU0 hV0;rw [QN] at hU0 hV0;let x':=x₀^a;let y':=y₀^c
    by_cases hx' : x'=0
    . have hx0 : x₀=0:=eq_zero_of_pow_eq_zero hx'
      have hy0 : y₀≠0:=hne.resolve_left (not_not.mpr hx0);have hy' : y'≠0:=pow_ne_zero c hy0;change zg ![x',y'] (θ₂ G₁)=0 at hV0;rw [hx'] at hV0;exact hθ₂_eval_0y y' hy' hV0
    . by_cases hy' : y'=0
      . change zg ![x',y'] (θ₁ G₁)=0 at hU0
        rw [hy'] at hU0;exact hθ₁_eval_x0 x' hx' hU0
      . have V7 : zg ![x',y'] (z7 0 G₁)=0:=by
          change zg ![x',y'] (θ₁ G₁)=0 at hU0;dsimp only [θ₁] at hU0
          split_ifs at hU0
          . exact hU0
          . rw [map_mul,Z1,zn] at hU0
            exact (mul_eq_zero.mp hU0).resolve_left hx'
        have vt : zg ![x',y'] (z7 1 G₁)=0:=by
          change zg ![x',y'] (θ₂ G₁)=0 at hV0;dsimp only [θ₂] at hV0
          split_ifs at hV0
          . exact hV0
          . rw [map_mul,Z1] at hV0
            exact (mul_eq_zero.mp hV0).resolve_left hy'
        have hG₁_0 : zg ![x',y'] G₁=0:=by
          have vv:=congrArg (zg ![x',y']) (QJ hG₁_hom);simp only [map_add,map_mul,ZD,V7,vt,mul_zero,add_zero] at vv;have hD₁_ne : (D₁ : K)≠0:=fun h0=>v1 ((zO K p D₁).mp h0);exact (mul_eq_zero.mp vv.symm).resolve_left hD₁_ne
        dsimp only [G₁] at hG₁_0;rw [map_prod,Finset.prod_eq_zero_iff] at hG₁_0;obtain ⟨i₀,_,hi₀⟩:=hG₁_0
        simp only [map_sub,map_pow,map_mul,ZD,Z1,
          zn,zs,Yl] at hi₀
        have hi₀_eq : y'^a=η i₀*x'^c:=sub_eq_zero.mp hi₀;have ve:=congrArg (zg ![x',y']) vh₁;rw [vt,map_sum,zz i₀] at ve
        . rw [map_mul,map_prod] at ve
          have v4 : (∏ j ∈ Finset.univ.erase i₀,
              zg ![x',y'] (z0 1^a - z1 (η j)*z0 0^c))≠0:=by
            rw [Y1];intro j hj;have hji : j≠i₀:=(y3.mp hj).1
            simp only [map_sub,map_pow,map_mul,ZD,Z1,
              zn,zs,Yl,hi₀_eq]
            have : η i₀*x'^c - η j*x'^c=(η i₀ - η j)*x'^c:=by ring
            rw [this];exact mul_ne_zero (sub_ne_zero.mpr (fun h=>hji (hη_inj h.symm))) (pow_ne_zero c hx')
          have v6 : (a : K)≠0:=fun h0=>vk ((zO K p a).mp h0)
          have vQ : zg ![x',y'] (z1 (a : K)*z0 1^(a - 1))≠0:=by
            simp only [map_mul,ZD,map_pow,Z1,
              zs,Yl]
            exact mul_ne_zero v6 (pow_ne_zero _ hy')
          exact mul_ne_zero v4 vQ ve.symm
        . intro j _ hji
          rw [map_mul,map_prod];have hi₀_mem : i₀ ∈ Finset.univ.erase j:=y3.mpr ⟨hji.symm,zo i₀⟩
          have hz : zg ![x',y'] (z0 1^a - z1 (η i₀)*z0 0^c)=0:=by
            simp only [map_sub,map_pow,map_mul,ZD,Z1,
              zn,zs,Yl,hi₀_eq,sub_self]
          rw [yA hi₀_mem hz,zero_mul]
        . intro h;exact absurd (zo i₀) h
  apply qm hp;intro e he;let q:=p^e;let N:=nu p (g : S2 K) e+1;have v0 : (0 : ℝ)<(D : ℝ):=by exact_mod_cast (by dsimp only [D];omega : 0<D)
  have vq : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
  have v3 : (0 : ℝ)<(q : ℝ):=by exact_mod_cast (pow_pos hp.pos e)
  have vN : ((nu p (g : S2 K) e : ℝ)+1) / (p : ℝ)^e=(N : ℝ) / (q : ℝ):=by
    dsimp only [N,q];push_cast;rfl
  rw [vN]
  have hS_le_div : S - (1 - S) / (p : ℝ)≤S:=by
    have : 0≤(1 - S) / (p : ℝ):=div_nonneg (by linarith) vq.le
    linarith
  by_cases v9 : q≤N∨q≤α*N∨q≤β*N
  . rcases v9 with h1 | h2 | h3
    . have h1' : (1 : ℝ)≤(N : ℝ) / (q : ℝ):=by
        rw [le_div_iff₀ v3,one_mul];exact_mod_cast h1
      linarith
    . have h2' : S≤(N : ℝ) / (q : ℝ):=by
        have V9 : (q : ℝ)≤(α : ℝ)*(N : ℝ):=by exact_mod_cast h2
        rw [le_div_iff₀ v3];have vy : 0≤S:=div_nonneg (by positivity) v0.le
        nlinarith
      linarith
    . have h3' : S≤(N : ℝ) / (q : ℝ):=by
        have V9 : (q : ℝ)≤(β : ℝ)*(N : ℝ):=by exact_mod_cast h3
        rw [le_div_iff₀ v3];have vy : 0≤S:=div_nonneg (by positivity) v0.le
        nlinarith
      linarith
  . push Not at v9
    obtain ⟨hNq,hαNq,hβNq⟩:=v9;let k:=q - α*N;let l:=q - β*N;have hk_pos : 1≤k:=by omega
    have hl_pos : 1≤l:=by omega
    have vi : QQ q q (g^N):=by
      rw [QR,yh];exact qg hp vW e
    have hG₁N_mem : QQ k l (G₁^N):=by
      have vV : g^N=z0 0^(α*N)*z0 1^(β*N)*G₁^N:=by
        dsimp only [g];rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
      rw [vV,x3 hαNq hβNq] at vi;exact vi
    let vS : ℕ→Prop:=fun m=>QQ k l (G₁^m);have v2 : ∃ m,vS m:=⟨N,hG₁N_mem⟩
    classical
    let N₁:=yM v2;have hN₁_mem : QQ k l (G₁^N₁):=yv v2;have hN₁_le : N₁≤N:=Ym v2 hG₁N_mem
    have hN₁_pos : 1≤N₁:=by
      by_contra h0;push Not at h0
      have hN₁0 : N₁=0:=by omega
      rw [hN₁0,pow_zero] at hN₁_mem;have hz:=hN₁_mem 0 (by simp;omega) (by simp;omega)
      simp at hz
    obtain ⟨t,N₀,hN₁_eq,V4₀,hN₀_pos⟩:=x4 hp hN₁_pos
    have hpt_lt_q : p^t<q:=by
      have : p^t≤p^t*N₀:=ZM _ hN₀_pos;omega
    have vu : t<e:=by
      by_contra hge;push Not at hge
      have : q≤p^t:=Y0 hp.pos hge;omega
    have vE : p^t*p≤q:=by
      dsimp only [q];rw [← pow_succ];exact Y0 hp.pos (by omega : t+1≤e)
    let k':=(k+p^t - 1) / p^t;let l':=(l+p^t - 1) / p^t
    have hk'_pos : 1≤k':=by
      dsimp only [k'];have hpt : 0<p^t:=pow_pos hp.pos t;have : p^t≤k+p^t - 1:=by omega
      have h2:=z0i (c:=p^t) this;rwa [Nat.div_self hpt] at h2
    have hl'_pos : 1≤l':=by
      dsimp only [l'];have hpt : 0<p^t:=pow_pos hp.pos t;have : p^t≤l+p^t - 1:=by omega
      have h2:=z0i (c:=p^t) this;rwa [Nat.div_self hpt] at h2
    have hG₁_N₀_mem : QQ k' l' (G₁^N₀):=by
      rw [← x2 hp t k l,← pow_mul,mul_comm,← hN₁_eq];exact hN₁_mem
    have hG₁_N₀_not : ¬ QQ k' l' (G₁^(N₀ - 1)):=by
      intro v8
      have vH : QQ k l (G₁^((N₀ - 1)*p^t)):=by
        rw [pow_mul];exact (x2 hp t k l _).mpr v8
      have hlt : (N₀ - 1)*p^t<N₁:=by
        rw [hN₁_eq,mul_comm];exact yi (by omega : N₀ - 1<N₀) (pow_pos hp.pos t)
      exact z0j v2 hlt vH
    have hN₀_ne_K : (N₀ : K)≠0:=fun h0=>V4₀ ((zO K p N₀).mp h0)
    have hθ₁_mem : QQ k' l' (G₁^(N₀ - 1)*θ₁ G₁):=by
      have hθ₁_pow : QQ k' l' (θ₁ (G₁^N₀)):=by
        dsimp only [θ₁]
        split_ifs with hα0
        . have V3 : k'=p^(e - t):=by
            have vX : k=q:=by dsimp only [k];rw [hα0,zero_mul,Yc]
            dsimp only [k'];rw [vX];dsimp only [q]
            have hpe : p^e=p^t*p^(e - t):=by
              rw [← pow_add,Ya vu.le]
            rw [hpe,yw (pow_pos hp.pos t),zA (pow_pos hp.pos t),
                zB (by have:=pow_pos hp.pos t;omega : p^t - 1<p^t),add_zero]
          have V1 : p ∣ k':=by rw [V3];exact dvd_pow_self p (by omega : e - t≠0)
          exact QW V1 hG₁_N₀_mem
        . exact QY hG₁_N₀_mem
      have vd : θ₁ (G₁^N₀)=z1 (N₀ : K)*(G₁^(N₀ - 1)*θ₁ G₁):=by
        dsimp only [θ₁]
        split_ifs
        . rw [Ze,smul_eq_mul,nsmul_eq_mul,map_natCast]
        . rw [Ze,smul_eq_mul,nsmul_eq_mul,map_natCast];ring
      rw [vd] at hθ₁_pow;intro d h0 h1;have hz:=hθ₁_pow d h0 h1;rw [Zl] at hz;exact (mul_eq_zero.mp hz).resolve_left hN₀_ne_K
    have hθ₂_mem : QQ k' l' (G₁^(N₀ - 1)*θ₂ G₁):=by
      have hθ₂_pow : QQ k' l' (θ₂ (G₁^N₀)):=by
        dsimp only [θ₂]
        split_ifs with hβ0
        . have vO : l'=p^(e - t):=by
            have vL : l=q:=by dsimp only [l];rw [hβ0,zero_mul,Yc]
            dsimp only [l'];rw [vL];dsimp only [q]
            have hpe : p^e=p^t*p^(e - t):=by
              rw [← pow_add,Ya vu.le]
            rw [hpe,yw (pow_pos hp.pos t),zA (pow_pos hp.pos t),
                zB (by have:=pow_pos hp.pos t;omega : p^t - 1<p^t),add_zero]
          have V8 : p ∣ l':=by rw [vO];exact dvd_pow_self p (by omega : e - t≠0)
          exact QX V8 hG₁_N₀_mem
        . exact QZ hG₁_N₀_mem
      have vd : θ₂ (G₁^N₀)=z1 (N₀ : K)*(G₁^(N₀ - 1)*θ₂ G₁):=by
        dsimp only [θ₂]
        split_ifs
        . rw [Ze,smul_eq_mul,nsmul_eq_mul,map_natCast]
        . rw [Ze,smul_eq_mul,nsmul_eq_mul,map_natCast];ring
      rw [vd] at hθ₂_pow;intro d h0 h1;have hz:=hθ₂_pow d h0 h1;rw [Zl] at hz;exact (mul_eq_zero.mp hz).resolve_left hN₀_ne_K
    unfold QQ at hG₁_N₀_not
    push Not at hG₁_N₀_not
    obtain ⟨d₀,vl,vo,vj⟩:=hG₁_N₀_not;have vP : a*d₀ 0+c*d₀ 1=(N₀ - 1)*D₁:=QG hG₁_hom (N₀ - 1) d₀ vj;let b₀:=k' - 1 - d₀ 0;let b₁:=l' - 1 - d₀ 1;have vR : z6 (q0 b₀ b₁) (1 : K) ∉
        zd ({θ₁ G₁,θ₂ G₁} : Set (P2 K)):=by
      intro v8;have v5:=QV hθ₁_mem hθ₂_mem v8;have hz:=v5 (q0 (k' - 1) (l' - 1)) (by simp;omega) (by simp;omega)
      rw [mul_comm,zZ,if_pos] at hz
      . rw [one_mul] at hz
        have vf : q0 (k' - 1) (l' - 1) - q0 b₀ b₁=d₀:=by
          rw [q1 d₀];ext s;fin_cases s <;> simp [b₀,b₁,yo] <;> omega
        rw [vf] at hz;exact vj hz
      . intro s;fin_cases s <;> simp [b₀,b₁] <;> omega
    have vp : a*(b₀+1)+c*(b₁+1)≤d₁+d₂:=by
      by_contra hgt;push Not at hgt
      exact vR (QP ha hc hd₁_pos hd₂_pos hθ₁_hom hθ₂_hom hθ₁_ne hθ₂_ne vM hgt)
    let L:=d₁+d₂ - D₁
    have hD₁_le_d12 : D₁≤d₁+d₂:=by
      dsimp only [d₁,d₂,D₁];have h1 : a*c*r=c*(a*r):=by ring
      have h2 : 2*c≤a*c*r:=by nlinarith
      split_ifs <;> omega
    have vD : L≤D - a - c:=by
      dsimp only [L,d₁,d₂,D,D₁];have h1 : a*c*r=c*(a*r):=by ring
      have h2 : 2*c≤a*c*r:=by nlinarith
      by_cases hα : α=0 <;> by_cases hβ : β=0
      . simp only [if_pos hα,if_pos hβ];clear*- ha hac h2;omega
      . simp only [if_pos hα,if_neg hβ]
        have hβc : c≤c*β:=ZM c (Zf hβ)
        clear*- ha hac h2 hβc;omega
      . simp only [if_neg hα,if_pos hβ]
        have hαa : a≤a*α:=ZM a (Zf hα)
        clear*- ha hac h2 hαa;omega
      . simp only [if_neg hα,if_neg hβ]
        have hαa : a≤a*α:=ZM a (Zf hα);have hβc : c≤c*β:=ZM c (Zf hβ)
        clear*- ha hac h2 hαa hβc;omega
    have hN₀_ineq : a*k'+c*l'≤N₀*D₁+L:=by
      have V5 : b₀+1=k' - d₀ 0:=by clear*- vl;omega
      have vG : b₁+1=l' - d₀ 1:=by clear*- vo;omega
      rw [V5,vG] at vp
      have vF : a*(k' - d₀ 0)+a*d₀ 0=a*k':=by
        rw [← mul_add,zi vl.le]
      have vY : c*(l' - d₀ 1)+c*d₀ 1=c*l':=by
        rw [← mul_add,zi vo.le]
      have hN₀D₁ : (N₀ - 1)*D₁+D₁=N₀*D₁:=by
        cases N₀ with | zero=>omega | succ m=>simp [yL]
      clear*- vp vP vF vY hN₀D₁ hD₁_le_d12
      dsimp only [L];omega
    have vx : k≤p^t*k':=by
      dsimp only [k'];have hpt : 0<p^t:=pow_pos hp.pos t;have vB:=Zq (k+p^t - 1) (p^t);have vC:=zW (k+p^t - 1) hpt;omega
    have vZ : l≤p^t*l':=by
      dsimp only [l'];have hpt : 0<p^t:=pow_pos hp.pos t;have vB:=Zq (l+p^t - 1) (p^t);have vC:=zW (l+p^t - 1) hpt;omega
    have hmul_pt : a*k+c*l≤N*D₁+p^t*L:=by
      have h1 : a*k+c*l≤p^t*(a*k'+c*l'):=by
        calc a*k+c*l≤a*(p^t*k')+c*(p^t*l') :=
              Nat.add_le_add (zF a vx) (zF c vZ)
          _=p^t*(a*k'+c*l'):=by ring
      have h2 : p^t*(a*k'+c*l')≤p^t*(N₀*D₁+L):=zF _ hN₀_ineq;have h3 : p^t*(N₀*D₁+L)=N₁*D₁+p^t*L:=by rw [hN₁_eq];ring
      have h4 : N₁*D₁≤N*D₁:=zD D₁ hN₁_le;omega
    have vI : p*((a+c)*q)≤p*(N*D)+q*(D - a - c):=by
      have hN_D : a*k+c*l+(a*(α*N)+c*(β*N))=(a+c)*q:=by
        have ha' : a*k+a*(α*N)=a*q:=by
          dsimp only [k];rw [← mul_add,zi hαNq.le]
        have hc' : c*l+c*(β*N)=c*q:=by
          dsimp only [l];rw [← mul_add,zi hβNq.le]
        linarith
      have hND_eq : N*D₁+(a*(α*N)+c*(β*N))=N*D:=by dsimp only [D,D₁];ring
      have h1 : (a+c)*q≤N*D+p^t*L:=by omega
      have h2 : p*((a+c)*q)≤p*(N*D)+(p^t*p)*L:=by
        calc p*((a+c)*q)≤p*(N*D+p^t*L):=zF p h1
          _=p*(N*D)+(p^t*p)*L:=by ring
      have h3 : (p^t*p)*L≤q*(D - a - c):=Zv vE vD;omega
    have hcast : (p : ℝ)*(((a : ℝ)+(c : ℝ))*(q : ℝ)) ≤
        (p : ℝ)*((N : ℝ)*(D : ℝ))+(q : ℝ)*((D : ℝ) - (a : ℝ) - (c : ℝ)):=by
      have hDac : a+c≤D:=by
        have h1 : (a+c : ℝ)≤(D : ℝ):=by rwa [div_le_one v0] at hS1
        exact_mod_cast h1
      have vf : ((D - a - c : ℕ) : ℝ)=(D : ℝ) - (a : ℝ) - (c : ℝ):=by
        have : D - a - c+(a+c)=D:=by omega
        have hc : ((D - a - c : ℕ) : ℝ)+((a+c : ℕ) : ℝ)=(D : ℝ):=by exact_mod_cast this
        push_cast at hc;linarith
      have hc' : ((p*((a+c)*q) : ℕ) : ℝ)≤((p*(N*D)+q*(D - a - c) : ℕ) : ℝ):=by
        exact_mod_cast vI
      push_cast at hc';rw [vf] at hc';linarith
    dsimp only [S]
    have V0 : (a+c : ℝ) / D - (1 - (a+c : ℝ) / D) / p =
        ((p : ℝ)*((a : ℝ)+(c : ℝ)) - ((D : ℝ) - (a : ℝ) - (c : ℝ))) / ((p : ℝ)*(D : ℝ)):=by
      field_simp;ring
    rw [V0,div_le_div_iff₀ (mul_pos vq v0) v3];nlinarith
lemma xc {K : Type} [Field K] {P : P2 K} (hP : P≠0) (v0 : P.IsHomogeneous 0) :
    IsUnit P:=by
  have hC : P=z1 (z4 0 P):=by
    ext e
    rw [Zn]
    split_ifs with he
    . rw [he]
    . exact v0.coeff_eq_zero (by
        intro h0;apply he;ext k;have:=q6 e k;simp;omega)
  have hc : z4 0 P≠0:=fun h0=>hP (by rw [hC,h0,map_zero])
  rw [hC];exact (IsUnit.mk0 _ hc).map z1
lemma xd {K : Type} [Field K] {P : P2 K} {d : ℕ}
    (hd : 1≤d) (v0 : P.IsHomogeneous d) : ¬ IsUnit P:=by
  intro hu;obtain ⟨Q,hPQ⟩:=hu.exists_right_inv;have hP : P≠0:=fun h0=>by rw [h0,zero_mul] at hPQ;exact zero_ne_one hPQ
  have hQ : Q≠0:=fun h0=>by rw [h0,mul_zero] at hPQ;exact zero_ne_one hPQ
  have h1 : (1 : P2 K).IsHomogeneous 0:=Yn (Fin 2) K;have ⟨_,_,hsum⟩:=Qm hP hQ (hPQ ▸ h1);have hPd : P.totalDegree=d:=Qi hP v0;omega
lemma xe {K : Type} [Field K] {L : P2 K} (hL : L≠0) (v0 : L.IsHomogeneous 1) :
    Irreducible L:=by
  refine ⟨xd le_rfl v0,fun A B hAB=>?_⟩
  have hA : A≠0:=fun h0=>hL (by rw [hAB,h0,zero_mul])
  have hB : B≠0:=fun h0=>hL (by rw [hAB,h0,mul_zero])
  have ⟨hAh,hBh,hsum⟩:=Qm hA hB (hAB ▸ v0)
  by_cases hAd : A.totalDegree=0
  . exact Or.inl (xc hA (hAd ▸ hAh))
  . have hBd : B.totalDegree=0:=by omega
    exact Or.inr (xc hB (hBd ▸ hBh))
lemma xf {K : Type} [Field K] {L : P2 K} (hL : L≠0) (v0 : L.IsHomogeneous 1) :
    Prime L :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (xe hL v0)
lemma xg {K : Type} [Field K] {L₁ L₂ : P2 K}
    (h1 : L₁≠0) (h2 : L₂≠0) (hH1 : L₁.IsHomogeneous 1) (hH2 : L₂.IsHomogeneous 1)
    (hna : ¬ Associated L₁ L₂) : IsRelPrime L₁ L₂:=by
  have v2:=xe h1 hH1;have v1:=xe h2 hH2;intro D hD1 hD2
  by_contra hnu
  obtain ⟨A,hA⟩:=hD1;obtain ⟨B,hB⟩:=hD2;have huA : IsUnit A:=(v2.isUnit_or_isUnit hA).resolve_left hnu;have huB : IsUnit B:=(v1.isUnit_or_isUnit hB).resolve_left hnu;apply hna
  have h1D : Associated L₁ D:=by
    rw [hA];exact (associated_mul_unit_right D A huA).symm
  have v0 : Associated D L₂:=by
    rw [hB];exact associated_mul_unit_right D B huB
  exact h1D.trans v0
lemma xh {K : Type} [Field K] :
    IsRelPrime (z0 (0 : Fin 2) : P2 K) (z0 1):=by
  refine xg (zH (0 : Fin 2))
    (zH (1 : Fin 2))
    (zx K 0) (zx K 1) ?_
  intro ⟨u,hu⟩;have h:=congrArg (zg ![0,1]) hu;simp at h
lemma xi {K : Type} [Field K] (r s : ℕ) :
    IsRelPrime (z0 (0 : Fin 2)^r : P2 K) (z0 1^s) :=
  (xh.pow_left).pow_right
lemma xj {K : Type} [Field K] (r s : ℕ) (F : P2 K) :
    QQ r s F ↔ F ∈ zd ({z0 0^r,z0 1^s} : Set (P2 K)):=by
  constructor
  . intro h
    have v3 : F=∑ d ∈ F.support,z6 d (z4 d F):=by
      ext e;simp
    rw [v3]
    refine yU _ fun d hd=>?_
    have hne : z4 d F≠0:=ze.mp hd;have v2 : ¬ (d 0<r∧d 1< s):=fun ⟨h0,h1⟩=>hne (h d h0 h1);rw [not_and_or] at v2
    rcases v2 with h0 | h1
    . push Not at h0
      have v0 : z6 d (z4 d F) =
          z6 (q0 (d 0 - r) (d 1)) (z4 d F)*z0 0^r:=by
        rw [z0,zk,zK,one_pow,mul_one];apply congrArg (fun x=>z6 x (z4 d F))
        ext k;fin_cases k <;> simp [q0,zi h0]
      rw [v0];exact zE _ _ (zJ (by simp))
    . push Not at h1
      have v0 : z6 d (z4 d F) =
          z6 (q0 (d 0) (d 1 - s)) (z4 d F)*z0 1^s:=by
        rw [z0,zk,zK,one_pow,mul_one];apply congrArg (fun x=>z6 x (z4 d F))
        ext k;fin_cases k <;> simp [q0,zi h1]
      rw [v0];exact zE _ _ (zJ (by simp))
  . intro v1
    rw [ZT] at v1;obtain ⟨A,B,rfl⟩:=v1
    have hX0 : QQ r s (z0 0^r : P2 K):=by
      intro d h0 _;rw [z0,zk,zj,if_neg];intro h;have:=congrArg (fun f=>f 0) h;simp at this;omega
    have hX1 : QQ r s (z0 1^s : P2 K):=by
      intro d _ h1;rw [z0,zk,zj,if_neg];intro h;have:=congrArg (fun f=>f 1) h;simp at this;omega
    exact QS (QT A hX0) (QT B hX1)
noncomputable def xk {K : Type} [CommSemiring K] {N : ℕ}
    (ℓ : Fin N→P2 K) (e : Fin N→ℕ) : P2 K :=
  ∏ i : Fin N,ℓ i^e i
lemma xl {K : Type} [Field K] {N : ℕ}
    {ℓ : Fin N→P2 K} (hℓ : ∀ i,(ℓ i).IsHomogeneous 1) (e : Fin N→ℕ) :
    (xk ℓ e).IsHomogeneous (∑ i : Fin N,e i):=by
  unfold xk
  have : ∀ s : Finset (Fin N),(∏ i ∈ s,ℓ i^e i).IsHomogeneous (∑ i ∈ s,e i):=by
    intro s
    induction s using ZZ with
    | empty=>simpa using Yn (Fin 2) K
    | insert i s hi ih =>
      rw [y0 hi,y9 hi];have v0 : (ℓ i^e i).IsHomogeneous (e i):=by simpa using (hℓ i).pow (e i)
      exact v0.mul ih
  exact this Finset.univ
lemma xm {K : Type} [Field K] {N : ℕ}
    {ℓ : Fin N→P2 K} (hℓ_ne : ∀ i,ℓ i≠0) (e : Fin N→ℕ) :
    xk ℓ e≠0:=by
  unfold xk;rw [Y1];intro i _;exact pow_ne_zero _ (hℓ_ne i)
lemma xn {K : Type} [CommSemiring K] {N : ℕ}
    (ℓ : Fin N→P2 K) (e₁ e₂ : Fin N→ℕ) :
    xk ℓ (fun i=>e₁ i+e₂ i)=xk ℓ e₁*xk ℓ e₂:=by
  unfold xk;rw [← Yk]
  refine zX rfl fun i _=>pow_add _ _ _
lemma xo {K : Type} [CommSemiring K] {N : ℕ}
    (ℓ : Fin N→P2 K) (k : ℕ) (e : Fin N→ℕ) :
    xk ℓ (fun i=>k*e i)=xk ℓ e^k:=by
  unfold xk;rw [← z0k]
  refine zX rfl fun i _=>by dsimp only;rw [mul_comm,pow_mul]
lemma xp {K : Type} [Field K] {N : ℕ}
    (ℓ : Fin N→P2 K) (e : Fin N→ℕ) {i : Fin N} (hi : 1≤e i) :
    xk ℓ e=ℓ i*xk ℓ (zS e i (e i - 1)):=by
  unfold xk;rw [← ZU Finset.univ (fun j=>ℓ j^e j) (zo i)];rw [← ZU Finset.univ (fun j=>ℓ j^zS e i (e i - 1) j) (zo i)];rw [Yo]
  have v0 : ∏ j ∈ Finset.univ.erase i,ℓ j^zS e i (e i - 1) j =
      ∏ j ∈ Finset.univ.erase i,ℓ j^e j:=by
    refine zX rfl fun j hj=>?_
    rw [yg (y3.mp hj).1]
  rw [v0,← mul_assoc]
  congr 1
  cases h : e i with
  | zero=>omega
  | succ m=>simp [pow_succ']
lemma xq {K : Type} [Field K] {N : ℕ}
    {ℓ : Fin N→P2 K} (hℓ_ne : ∀ i,ℓ i≠0) (hℓ_hom : ∀ i,(ℓ i).IsHomogeneous 1)
    (hℓ_na : ∀ i j,i≠j→¬ Associated (ℓ i) (ℓ j)) (i : Fin N) (e : Fin N→ℕ) :
    ¬ ℓ i ∣ ∏ j ∈ Finset.univ.erase i,ℓ j^e j:=by
  have hp:=xf (hℓ_ne i) (hℓ_hom i);intro v4;have v0:=hp.dvd_finset_prod_iff _ |>.mp v4;obtain ⟨j,hj,v1⟩:=v0;have hji : j≠i:=(y3.mp hj).1;have hd1 : ℓ i ∣ ℓ j:=hp.dvd_of_dvd_pow v1;have v3:=xe (hℓ_ne j) (hℓ_hom j);obtain ⟨u,hu⟩:=hd1;have v2 : IsUnit u:=(v3.isUnit_or_isUnit hu).resolve_left hp.not_unit;exact hℓ_na i j hji.symm ⟨v2.unit,by rw [hu,IsUnit.unit_spec]⟩
lemma xr {K : Type} [Field K] {N : ℕ}
    {ℓ : Fin N→P2 K} (hℓ_ne : ∀ i,ℓ i≠0) (hℓ_hom : ∀ i,(ℓ i).IsHomogeneous 1)
    (hℓ_na : ∀ i j,i≠j→¬ Associated (ℓ i) (ℓ j)) (e₁ e₂ : Fin N→ℕ) :
    xk ℓ e₁ ∣ xk ℓ e₂ ↔ ∀ i,e₁ i≤e₂ i:=by
  constructor
  . intro v1 i
    by_contra hlt;push Not at hlt
    have h1 : ℓ i^(e₂ i+1) ∣ xk ℓ e₁:=by
      have v0 : ℓ i^(e₂ i+1) ∣ ℓ i^e₁ i:=pow_dvd_pow (ℓ i) hlt;exact v0.trans (Finset.dvd_prod_of_mem _ (zo i))
    have h2 : ℓ i^(e₂ i+1) ∣ ℓ i^e₂ i*∏ j ∈ Finset.univ.erase i,ℓ j^e₂ j:=by
      rw [ZU Finset.univ (fun j=>ℓ j^e₂ j) (zo i)];exact h1.trans v1
    rw [pow_succ] at h2
    have h3 : ℓ i ∣ ∏ j ∈ Finset.univ.erase i,ℓ j^e₂ j:=by
      obtain ⟨c,hc⟩:=h2
      refine ⟨c,?_⟩
      apply mul_left_cancel₀ (pow_ne_zero (e₂ i) (hℓ_ne i))
      calc ℓ i^e₂ i*∏ j ∈ Finset.univ.erase i,ℓ j^e₂ j
          = ℓ i^e₂ i*ℓ i*c:=hc
        _=ℓ i^e₂ i*(ℓ i*c):=by ring
    exact xq hℓ_ne hℓ_hom hℓ_na i e₂ h3
  . intro hle
    refine ⟨xk ℓ (fun i=>e₂ i - e₁ i),?_⟩
    rw [← xn]
    congr 1;ext i;exact (YL (hle i)).symm
lemma xs {K : Type} [Field K] {N p : ℕ} (hp : p.Prime)
    {ℓ : Fin N→P2 K} (hℓ_ne : ∀ i,ℓ i≠0) (hℓ_hom : ∀ i,(ℓ i).IsHomogeneous 1)
    (hℓ_na : ∀ i j,i≠j→¬ Associated (ℓ i) (ℓ j))
    {v : Fin N→ℕ} {F : P2 K} (heq : xk ℓ v=F^p) :
    ∀ i,p ∣ v i:=by
  have v0 : F≠0:=by
    intro h0;rw [h0,zero_pow hp.pos.ne'] at heq;exact xm hℓ_ne v heq
  intro i;have hpi:=xf (hℓ_ne i) (hℓ_hom i)
  have v1 : ∃ m : ℕ,¬ (ℓ i^m ∣ F):=by
    refine ⟨F.totalDegree+1,fun ⟨R,hR⟩=>?_⟩
    have hR_ne : R≠0:=fun h0=>v0 (by rw [hR,h0,mul_zero])
    have vd : F.IsHomogeneous F.totalDegree:=by
      have va : (F^p).IsHomogeneous (∑ j,v j):=heq ▸ xl hℓ_hom v
      have vb : F^p=F*F^(p - 1):=by
        cases p with | zero=>exact absurd rfl hp.ne_zero | succ k=>simp [pow_succ']
      have hF' : F^(p - 1)≠0:=pow_ne_zero _ v0;exact (Qm v0 hF' (vb ▸ va)).1
    have vc : (ℓ i^(F.totalDegree+1)).IsHomogeneous (F.totalDegree+1):=by
      simpa using (hℓ_hom i).pow (F.totalDegree+1)
    have ⟨hle,_⟩:=Qn v0 vc vd ⟨R,hR⟩;omega
  classical
  let m0:=yM v1
  have hm0_pos : 1≤ m0:=by
    by_contra h0;push Not at h0
    have : m0=0:=by omega
    have v3 : ¬ ℓ i^m0 ∣ F:=yv v1;rw [this,pow_zero] at v3;exact v3 (one_dvd F)
  let m:=m0 - 1
  have v8 : ℓ i^m ∣ F:=by
    by_contra hnd
    exact z0j v1 (by omega : m< m0) hnd
  have v9 : ¬ ℓ i^(m+1) ∣ F:=by
    have : m+1=m0:=by omega
    rw [this];exact yv v1
  obtain ⟨F₀,hF₀⟩:=v8
  have v2₀ : ¬ ℓ i ∣ F₀:=by
    intro ⟨Q,hQ⟩;apply v9;exact ⟨Q,by rw [hF₀,hQ,pow_succ,mul_assoc]⟩
  have v2₀p : ¬ ℓ i ∣ F₀^p:=fun h=>v2₀ (hpi.dvd_of_dvd_pow h);have v7:=xq hℓ_ne hℓ_hom hℓ_na i v
  have v4 : ℓ i^v i*(∏ j ∈ Finset.univ.erase i,ℓ j^v j)=ℓ i^(p*m)*F₀^p:=by
    rw [ZU Finset.univ (fun j=>ℓ j^v j) (zo i)];change xk ℓ v=_;rw [heq,hF₀,mul_pow,← pow_mul,mul_comm m p]
  have v6 : v i=p*m:=by
    rcases lt_trichotomy (v i) (p*m) with hlt | v5 | hgt
    . exfalso
      have h1 : ℓ i^(v i+1) ∣ ℓ i^(p*m)*F₀^p :=
        (pow_dvd_pow (ℓ i) hlt).trans (dvd_mul_right _ _)
      rw [← v4,pow_succ] at h1;obtain ⟨c,hc⟩:=h1
      have h2 : ∏ j ∈ Finset.univ.erase i,ℓ j^v j=ℓ i*c:=by
        apply mul_left_cancel₀ (pow_ne_zero (v i) (hℓ_ne i))
        calc ℓ i^v i*∏ j ∈ Finset.univ.erase i,ℓ j^v j
            = ℓ i^v i*ℓ i*c:=hc
          _=ℓ i^v i*(ℓ i*c):=by ring
      exact v7 ⟨c,h2⟩
    . exact v5
    . exfalso
      have h1 : ℓ i^(p*m+1) ∣ ℓ i^v i*(∏ j ∈ Finset.univ.erase i,ℓ j^v j) :=
        (pow_dvd_pow (ℓ i) hgt).trans (dvd_mul_right _ _)
      rw [v4,pow_succ] at h1;obtain ⟨c,hc⟩:=h1
      have h2 : F₀^p=ℓ i*c:=by
        apply mul_left_cancel₀ (pow_ne_zero (p*m) (hℓ_ne i))
        calc ℓ i^(p*m)*F₀^p
            = ℓ i^(p*m)*ℓ i*c:=hc
          _=ℓ i^(p*m)*(ℓ i*c):=by ring
      exact v2₀p ⟨c,h2⟩
  exact ⟨m,v6⟩
lemma xt {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} (hp : p.Prime) (c : K) :
    ∃ r : K,r^p=c:=by
  let q : Polynomial K:=zv^p - Zb c
  have v1 : q.degree≠0:=by
    have v0 : q.degree=(p : WithBot ℕ):=by
      dsimp only [q];rw [z1r]
      . exact YM p
      . rw [YM]
        calc (Zb c).degree≤(0 : WithBot ℕ):=z1s
          _<(p : WithBot ℕ):=by exact_mod_cast hp.pos
    rw [v0];intro h0;have : p=0:=WithBot.coe_eq_coe.mp h0;exact hp.ne_zero this
  obtain ⟨r,hr⟩:=IsAlgClosed.exists_root q v1
  refine ⟨r,?_⟩
  simp only [q,Polynomial.IsRoot.def,Yp,Yq,
    Yr,z1t] at hr
  exact sub_eq_zero.mp hr
lemma xu {K : Type} [Field K] [IsAlgClosed K] {p : ℕ}
    (hp : p.Prime) [CharP K p] {P : P2 K}
    (h0 : z7 0 P=0) (h1 : z7 1 P=0) :
    ∃ P₀ : P2 K,P=P₀^p:=by
  have v3 : ∀ e ∈ P.support,p ∣ e 0∧p ∣ e 1:=by
    intro e he;have hc : z4 e P≠0:=ze.mp he
    constructor
    . by_cases he0 : e 0=0
      . rw [he0];exact dvd_zero p
      . have hle : z9 (0 : Fin 2) 1≤e:=by
          intro k;fin_cases k <;> simp <;> omega
        let e' : Fin 2 →₀ ℕ:=e - z9 (0 : Fin 2) 1;have hz:=congrArg (z4 e') h0;rw [ZG,zQ,tsub_add_cancel_of_le hle] at hz
        have v1 : e' 0+1=e 0:=by
          have : e' 0=e 0 - 1:=by simp [e']
          omega
        have v0 : (e' 0 : K)+1=(e 0 : K):=by
          rw [← v1];push_cast;rfl
        rw [v0] at hz;exact (zO K p (e 0)).mp ((mul_eq_zero.mp hz).resolve_left hc)
    . by_cases he1 : e 1=0
      . rw [he1];exact dvd_zero p
      . have hle : z9 (1 : Fin 2) 1≤e:=by
          intro k;fin_cases k <;> simp <;> omega
        let e' : Fin 2 →₀ ℕ:=e - z9 (1 : Fin 2) 1;have hz:=congrArg (z4 e') h1;rw [ZG,zQ,tsub_add_cancel_of_le hle] at hz
        have v1 : e' 1+1=e 1:=by
          have : e' 1=e 1 - 1:=by simp [e']
          omega
        have v0 : (e' 1 : K)+1=(e 1 : K):=by
          rw [← v1];push_cast;rfl
        rw [v0] at hz;exact (zO K p (e 1)).mp ((mul_eq_zero.mp hz).resolve_left hc)
  choose rt hrt using fun c : K=>xt hp c
  let P₀ : P2 K:=∑ e ∈ P.support,z6 (q0 (e 0 / p) (e 1 / p)) (rt (z4 e P))
  refine ⟨P₀,?_⟩
  haveI : CharP (P2 K) p:=charP_of_injective_ringHom (yf (Fin 2) K) p
  have v2 : P₀^p=∑ e ∈ P.support,z6 e (z4 e P):=by
    dsimp only [P₀];rw [qa hp]
    refine zp rfl fun e he=>?_
    rw [zk,hrt]
    congr 1
    have ⟨hd0,hd1⟩:=v3 e he;rw [q3,ZF hd0,ZF hd1,← q1]
  rw [v2]
  ext e;simp
def xv {K : Type} [Field K] {N : ℕ} (a c q : ℕ)
    (ℓ : Fin N→P2 K) (e : Fin N→ℕ) : Prop :=
  QQ (a*q) (c*q) (xk ℓ e) ∧
    ∀ i : Fin N,1≤e i→¬ QQ (a*q) (c*q) (xk ℓ (zS e i (e i - 1)))
lemma xw {K : Type} [Field K] {N : ℕ} {a c q : ℕ}
    (ha : 1≤a) (hc : 1≤c) (hq : 1≤q)
    {ℓ : Fin N→P2 K} (hℓ_hom : ∀ i,(ℓ i).IsHomogeneous 1)
    {e : Fin N→ℕ} (v2 : xv a c q ℓ e) :
    ∑ i : Fin N,e i<(a+c)*q:=by
  by_contra hge;push Not at hge
  have hex : ∃ i : Fin N,1≤e i:=by
    by_contra v0;push Not at v0
    have h0 : ∑ i : Fin N,e i=0:=zl fun i _=>by have:=v0 i;omega
    have : 2≤(a+c)*q:=by nlinarith
    omega
  obtain ⟨i,hi⟩:=hex;let e':=zS e i (e i - 1)
  have hsum' : ∑ j : Fin N,e' j=(∑ j : Fin N,e j) - 1:=by
    have h1:=Y2 Finset.univ e (zo i);have h2:=Y2 Finset.univ e' (zo i)
    have h3 : ∑ j ∈ Finset.univ.erase i,e' j=∑ j ∈ Finset.univ.erase i,e j :=
      zp rfl fun j hj=>yg (y3.mp hj).1 _ _
    have h4 : e' i=e i - 1:=Yo _ _ _;omega
  have v1 : xk ℓ e' ∈ zd ({z0 0^(a*q),z0 1^(c*q)} : Set (P2 K)):=by
    have hU : (z0 (0 : Fin 2)^(a*q) : P2 K).IsHomogeneous (a*q):=by
      simpa using (zx K 0).pow (a*q)
    have hV : (z0 (1 : Fin 2)^(c*q) : P2 K).IsHomogeneous (c*q):=by
      simpa using (zx K 1).pow (c*q)
    refine Qq (by nlinarith) (by nlinarith) (xi (a*q) (c*q))
      hU hV (pow_ne_zero _ (zH (0 : Fin 2))) (pow_ne_zero _ (zH (1 : Fin 2)))
      ?_ (xl hℓ_hom e')
    have : a*q+c*q=(a+c)*q:=by ring
    omega
  exact v2.2 i hi ((xj (a*q) (c*q) _).mpr v1)
lemma xx {K : Type} [Field K] {N : ℕ} {a c q : ℕ}
    {ℓ : Fin N→P2 K} (hℓ_ne : ∀ i,ℓ i≠0) (hℓ_hom : ∀ i,(ℓ i).IsHomogeneous 1)
    {e : Fin N→ℕ} (hdeg : ∑ i : Fin N,e i<(a+c)*q)
    {P Q : P2 K} (v3 : xk ℓ e=P*z0 0^(a*q)+Q*z0 1^(c*q))
    (hP0 : ∑ i,e i<a*q→P=0) (hPh : a*q≤∑ i,e i→P.IsHomogeneous (∑ i,e i - a*q))
    (hQ0 : ∑ i,e i<c*q→Q=0) (hQh : c*q≤∑ i,e i→Q.IsHomogeneous (∑ i,e i - c*q)) :
    xv a c q ℓ e ↔ IsRelPrime P Q:=by
  have vg : QQ (a*q) (c*q) (xk ℓ e):=by
    rw [xj,v3];exact Zy _ (zE _ P (zJ (by simp)))
      (zE _ Q (zJ (by simp)))
  have hU : (z0 (0 : Fin 2)^(a*q) : P2 K).IsHomogeneous (a*q):=by
    simpa using (zx K 0).pow (a*q)
  have hV : (z0 (1 : Fin 2)^(c*q) : P2 K).IsHomogeneous (c*q):=by
    simpa using (zx K 1).pow (c*q)
  have va : (z0 (0 : Fin 2)^(a*q) : P2 K)≠0:=pow_ne_zero _ (zH (0 : Fin 2));have vd : (z0 (1 : Fin 2)^(c*q) : P2 K)≠0:=pow_ne_zero _ (zH (1 : Fin 2))
  constructor
  . intro vy D hDP hDQ
    have hDH : D ∣ xk ℓ e:=by
      rw [v3];exact dvd_add (dvd_mul_of_dvd_left hDP _) (dvd_mul_of_dvd_left hDQ _)
    by_contra vb
    have v6 : D≠0:=fun h0=>xm hℓ_ne e (zero_dvd_iff.mp (h0 ▸ hDH));obtain ⟨R,hR⟩:=hDH;have vx : R≠0:=fun h0=>xm hℓ_ne e (by rw [hR,h0,mul_zero])
    have ⟨vw,_,_⟩:=Qm v6 vx (hR ▸ xl hℓ_hom e)
    have hD_pos : 1≤D.totalDegree:=by
      by_contra h0;push Not at h0
      have hd0 : D.totalDegree=0:=by omega
      exact vb (xc v6 (hd0 ▸ vw))
    have vu : ∃ i : Fin N,1≤e i∧ℓ i ∣ D:=by
      obtain ⟨F,vl,vf⟩:=WfDvdMonoid.exists_irreducible_factor vb v6;have v2 : Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp vl;have vo : F ∣ xk ℓ e:=vf.trans ⟨R,hR⟩;obtain ⟨i,_,v5⟩:=(v2.dvd_finset_prod_iff _).mp vo;have vs : F ∣ ℓ i:=v2.dvd_of_dvd_pow v5
      have hei : 1≤e i:=by
        by_contra h0;push Not at h0
        have : e i=0:=by omega
        rw [this,pow_zero] at v5;exact v2.not_unit (isUnit_of_dvd_one v5)
      have vA:=xe (hℓ_ne i) (hℓ_hom i);obtain ⟨u,hu⟩:=vs;have v1 : IsUnit u:=(vA.isUnit_or_isUnit hu).resolve_left v2.not_unit
      have vp : ℓ i ∣ F:=⟨↑v1.unit⁻¹,by
        calc F=F*(↑v1.unit*↑v1.unit⁻¹):=by rw [Units.mul_inv,mul_one]
          _=(F*u)*↑v1.unit⁻¹:=by rw [v1.unit_spec,mul_assoc]
          _=ℓ i*↑v1.unit⁻¹:=by rw [← hu]⟩
      exact ⟨i,hei,vp.trans vf⟩
    obtain ⟨i,hi,hlD⟩:=vu;obtain ⟨P',hP'⟩:=hlD.trans hDP;obtain ⟨Q',hQ'⟩:=hlD.trans hDQ
    have vt : xk ℓ (zS e i (e i - 1)) =
        P'*z0 0^(a*q)+Q'*z0 1^(c*q):=by
      apply mul_left_cancel₀ (hℓ_ne i);rw [← xp ℓ e hi,v3,hP',hQ'];ring
    have v7 : QQ (a*q) (c*q) (xk ℓ (zS e i (e i - 1))):=by
      rw [xj,vt];exact Zy _ (zE _ P' (zJ (by simp)))
        (zE _ Q' (zJ (by simp)))
    exact vy.2 i hi v7
  . intro vk
    refine ⟨vg,fun i hi v7=>?_⟩
    let e':=zS e i (e i - 1)
    have hsum' : ∑ j : Fin N,e' j=(∑ j : Fin N,e j) - 1:=by
      have h1:=Y2 Finset.univ e (zo i);have h2:=Y2 Finset.univ e' (zo i)
      have h3 : ∑ j ∈ Finset.univ.erase i,e' j=∑ j ∈ Finset.univ.erase i,e j :=
        zp rfl fun j hj=>yg (y3.mp hj).1 _ _
      have h4 : e' i=e i - 1:=Yo _ _ _;omega
    have vv : xk ℓ e' ∈ zd ({z0 0^(a*q),z0 1^(c*q)} : Set (P2 K)) :=
      (xj (a*q) (c*q) _).mp v7
    have vB : ∑ j,e' j<a*q+c*q:=by
      have : a*q+c*q=(a+c)*q:=by ring
      omega
    obtain ⟨⟨P',Q'⟩,⟨ve,v4,vi,v9,vh⟩,_⟩ :=
      Qs (xi (a*q) (c*q)) hU hV va vd vB
        (xl hℓ_hom e') vv
    dsimp only at ve v4 vi v9 vh
    have vq : xk ℓ e=(ℓ i*P')*z0 0^(a*q)+(ℓ i*Q')*z0 1^(c*q):=by
      rw [xp ℓ e hi,ve];ring
    have vm : ∑ i,e i<a*q+c*q:=by
      have : a*q+c*q=(a+c)*q:=by ring
      omega
    have v0:=Qs (xi (a*q) (c*q)) hU hV va vd
      vm
      (xl hℓ_hom e) ((xj (a*q) (c*q) _).mp vg)
    have hsum_pos : 1≤∑ j,e j:=hi.trans (ZH (fun _ _=>Z4 _) (zo i))
    have vc : (ℓ i*P',ℓ i*Q')=(P,Q):=by
      have vj : (ℓ i*P',ℓ i*Q')=v0.choose:=v0.unique ⟨vq,
        fun hlt=>by rw [v4 (by omega),mul_zero],
        fun hge=>by
          by_cases v8 : a*q≤∑ j,e' j
          . have : 1+(∑ j,e' j - a*q)=∑ j,e j - a*q:=by omega
            rw [← this];exact (hℓ_hom i).mul (vi v8)
          . rw [v4 (by omega),mul_zero];exact Zx _ _ _,
        fun hlt=>by rw [v9 (by omega),mul_zero],
        fun hge=>by
          by_cases v8 : c*q≤∑ j,e' j
          . have : 1+(∑ j,e' j - c*q)=∑ j,e j - c*q:=by omega
            rw [← this];exact (hℓ_hom i).mul (vh v8)
          . rw [v9 (by omega),mul_zero];exact Zx _ _ _⟩
        v0.choose_spec.1
      have vn : (P,Q)=v0.choose:=v0.unique ⟨v3,hP0,hPh,hQ0,hQh⟩ v0.choose_spec.1;exact vj.trans vn.symm
    have vz : ℓ i*P'=P:=congrArg Prod.fst vc;have vr : ℓ i*Q'=Q:=congrArg Prod.snd vc;have hu : IsUnit (ℓ i):=vk ⟨P',vz.symm⟩ ⟨Q',vr.symm⟩;exact xd le_rfl (hℓ_hom i) hu
lemma xz {K : Type} [Field K] {N p : ℕ} (hp : p.Prime) [CharP K p]
    {a c q : ℕ} (ha : 1≤a) (hc : 1≤c) (hq : 1≤q)
    {ℓ : Fin N→P2 K} (hℓ_ne : ∀ i,ℓ i≠0) (hℓ_hom : ∀ i,(ℓ i).IsHomogeneous 1)
    (e : Fin N→ℕ) :
    xv a c q ℓ e ↔ xv a c (p*q) ℓ (fun i=>p*e i):=by
  haveI : Fact p.Prime:=⟨hp⟩
  haveI : CharP (P2 K) p:=charP_of_injective_ringHom (yf (Fin 2) K) p
  have hU : (z0 (0 : Fin 2)^(a*q) : P2 K).IsHomogeneous (a*q):=by
    simpa using (zx K 0).pow (a*q)
  have hV : (z0 (1 : Fin 2)^(c*q) : P2 K).IsHomogeneous (c*q):=by
    simpa using (zx K 1).pow (c*q)
  have v9 : (z0 (0 : Fin 2)^(a*q) : P2 K)≠0:=pow_ne_zero _ (zH (0 : Fin 2));have vg : (z0 (1 : Fin 2)^(c*q) : P2 K)≠0:=pow_ne_zero _ (zH (1 : Fin 2))
  constructor
  . intro v2
    have v8:=xw ha hc hq hℓ_hom v2;have vk:=(xj (a*q) (c*q) _).mp v2.1
    have vc : ∑ i,e i<a*q+c*q:=by
      have : a*q+c*q=(a+c)*q:=by ring
      omega
    obtain ⟨⟨P,Q⟩,⟨v3,hP0,hPh,hQ0,hQh⟩,_⟩ :=
      Qs (xi (a*q) (c*q)) hU hV v9 vg
        vc
        (xl hℓ_hom e) vk
    dsimp only at v3 hP0 hPh hQ0 hQh;have vb : IsRelPrime P Q:=(xx hℓ_ne hℓ_hom v8 v3 hP0 hPh hQ0 hQh).mp v2
    have vh : xk ℓ (fun i=>p*e i) =
        P^p*z0 0^(a*(p*q))+Q^p*z0 1^(c*(p*q)):=by
      rw [xo,v3,add_pow_char,mul_pow,mul_pow,← pow_mul,← pow_mul];have h1 : a*q*p=a*(p*q):=by ring
      have h2 : c*q*p=c*(p*q):=by ring
      rw [h1,h2]
    have v0 : ∑ i : Fin N,p*e i=p*∑ i : Fin N,e i:=(ZI _ _ _).symm
    have va : ∑ i : Fin N,p*e i<(a+c)*(p*q):=by
      rw [v0];have : (a+c)*(p*q)=p*((a+c)*q):=by ring
      rw [this];exact yi v8 hp.pos
    rw [xx hℓ_ne hℓ_hom va vh]
    . exact vb.pow_left.pow_right
    . intro hlt
      have : ∑ i,e i<a*q:=by
        rw [v0] at hlt;have : a*(p*q)=p*(a*q):=by ring
        rw [this] at hlt;exact lt_of_mul_lt_mul_left hlt (Z4 _)
      rw [hP0 this,zero_pow hp.pos.ne']
    . intro hge
      have v5 : a*q≤∑ i,e i:=by
        rw [v0] at hge;have : a*(p*q)=p*(a*q):=by ring
        rw [this] at hge;exact le_of_mul_le_mul_left hge hp.pos
      have v4 : (∑ i,e i - a*q)*p=∑ i,p*e i - a*(p*q):=by
        rw [v0,mul_comm,Z6];congr 1;ring
      rw [← v4];exact (hPh v5).pow p
    . intro hlt
      have : ∑ i,e i<c*q:=by
        rw [v0] at hlt;have : c*(p*q)=p*(c*q):=by ring
        rw [this] at hlt;exact lt_of_mul_lt_mul_left hlt (Z4 _)
      rw [hQ0 this,zero_pow hp.pos.ne']
    . intro hge
      have v5 : c*q≤∑ i,e i:=by
        rw [v0] at hge;have : c*(p*q)=p*(c*q):=by ring
        rw [this] at hge;exact le_of_mul_le_mul_left hge hp.pos
      have v4 : (∑ i,e i - c*q)*p=∑ i,p*e i - c*(p*q):=by
        rw [v0,mul_comm,Z6];congr 1;ring
      rw [← v4];exact (hQh v5).pow p
  . intro v2
    have vi : QQ (a*(p*q)) (c*(p*q)) (xk ℓ e^p):=by
      rw [← xo];exact v2.1
    have vl : QQ (a*q) (c*q) (xk ℓ e):=by
      have h1:=(x2 hp 1 (a*(p*q)) (c*(p*q)) (xk ℓ e)).mp (by simpa using vi)
      have v6 : (a*(p*q)+p^1 - 1) / p^1=a*q:=by
        rw [pow_one];have v1 : a*(p*q)=p*(a*q):=by ring
        rw [v1,yw hp.pos,zA hp.pos,
            zB (by have:=hp.pos;omega : p - 1<p),add_zero]
      have v7 : (c*(p*q)+p^1 - 1) / p^1=c*q:=by
        rw [pow_one];have v1 : c*(p*q)=p*(c*q):=by ring
        rw [v1,yw hp.pos,zA hp.pos,
            zB (by have:=hp.pos;omega : p - 1<p),add_zero]
      rwa [v6,v7] at h1
    refine ⟨vl,fun i hi ve=>?_⟩
    have vd : QQ (a*(p*q)) (c*(p*q)) (xk ℓ (zS e i (e i - 1))^p):=by
      have h1:=(x2 hp 1 (a*(p*q)) (c*(p*q)) (xk ℓ (zS e i (e i - 1)))).mpr
      have v6 : (a*(p*q)+p^1 - 1) / p^1=a*q:=by
        rw [pow_one];have v1 : a*(p*q)=p*(a*q):=by ring
        rw [v1,yw hp.pos,zA hp.pos,
            zB (by have:=hp.pos;omega : p - 1<p),add_zero]
      have v7 : (c*(p*q)+p^1 - 1) / p^1=c*q:=by
        rw [pow_one];have v1 : c*(p*q)=p*(c*q):=by ring
        rw [v1,yw hp.pos,zA hp.pos,
            zB (by have:=hp.pos;omega : p - 1<p),add_zero]
      rw [v6,v7] at h1;simpa using h1 ve
    have vj : xk ℓ (zS (fun j=>p*e j) i (p*e i - 1)) =
        ℓ i^(p - 1)*xk ℓ (zS e i (e i - 1))^p:=by
      apply mul_left_cancel₀ (hℓ_ne i);rw [← xp ℓ (fun j=>p*e j) (by nlinarith [hp.pos])]
      rw [xo]
      have h1 : ℓ i*(ℓ i^(p - 1)*xk ℓ (zS e i (e i - 1))^p) =
          (ℓ i*xk ℓ (zS e i (e i - 1)))^p:=by
        rw [mul_pow,← mul_assoc,← pow_succ',zi hp.one_le]
      rw [h1,← xp ℓ e hi]
    have vf : QQ (a*(p*q)) (c*(p*q)) (xk ℓ (zS (fun j=>p*e j) i (p*e i - 1))):=by
      rw [vj];exact QT _ vd
    exact v2.2 i (by nlinarith [hp.pos]) vf
lemma xA {K : Type} [Field K] {N p : ℕ} (hp : p.Prime) [CharP K p]
    {a c q : ℕ} (ha : 1≤a) (hc : 1≤c) (hq : 1≤q)
    {ℓ : Fin N→P2 K} (hℓ_ne : ∀ i,ℓ i≠0) (hℓ_hom : ∀ i,(ℓ i).IsHomogeneous 1)
    (t : ℕ) (e : Fin N→ℕ) :
    xv a c q ℓ e ↔ xv a c (p^t*q) ℓ (fun i=>p^t*e i):=by
  induction t with
  | zero=>simp
  | succ t ih =>
    rw [ih,pow_succ',mul_assoc];have heq : (fun i=>p*p^t*e i)=(fun i=>p*(p^t*e i)):=by ext i;ring
    rw [heq];exact xz hp ha hc (Z2 (pow_pos hp.pos t) hq) hℓ_ne hℓ_hom (fun i=>p^t*e i)
lemma xB {K : Type} [Field K] {N : ℕ} {a c q : ℕ}
    (ha : 1≤a) (hc : 1≤c) (hq : 1≤q)
    {ℓ : Fin N→P2 K} (hℓ_ne : ∀ i,ℓ i≠0) (hℓ_hom : ∀ i,(ℓ i).IsHomogeneous 1)
    (hℓ_na : ∀ i j,i≠j→¬ Associated (ℓ i) (ℓ j))
    {e₁ e₂ : Fin N→ℕ} (v4 : xv a c q ℓ e₁)
    (vg : QQ (a*q) (c*q) (xk ℓ e₂))
    (hlcm : ∑ i : Fin N,max (e₁ i) (e₂ i)<(a+c)*q) :
    ∀ i : Fin N,e₁ i≤e₂ i:=by
  have hU : (z0 (0 : Fin 2)^(a*q) : P2 K).IsHomogeneous (a*q):=by
    simpa using (zx K 0).pow (a*q)
  have hV : (z0 (1 : Fin 2)^(c*q) : P2 K).IsHomogeneous (c*q):=by
    simpa using (zx K 1).pow (c*q)
  have v1 : (z0 (0 : Fin 2)^(a*q) : P2 K)≠0:=pow_ne_zero _ (zH (0 : Fin 2));have v2 : (z0 (1 : Fin 2)^(c*q) : P2 K)≠0:=pow_ne_zero _ (zH (1 : Fin 2))
  have vc : ∑ i,e₁ i<a*q+c*q:=by
    have hle : ∑ i,e₁ i≤∑ i,max (e₁ i) (e₂ i):=y4 fun i _=>le_max_left _ _;have : a*q+c*q=(a+c)*q:=by ring
    omega
  have ve : ∑ i,e₂ i<a*q+c*q:=by
    have hle : ∑ i,e₂ i≤∑ i,max (e₁ i) (e₂ i):=y4 fun i _=>le_max_right _ _;have : a*q+c*q=(a+c)*q:=by ring
    omega
  obtain ⟨⟨P,Q⟩,⟨v3,hP0,hPh,hQ0,hQh⟩,_⟩ :=
    Qs (xi (a*q) (c*q)) hU hV v1 v2 vc
      (xl hℓ_hom e₁) ((xj (a*q) (c*q) _).mp v4.1)
  dsimp only at v3 hP0 hPh hQ0 hQh
  obtain ⟨⟨C,F⟩,⟨v5,hC0,hCh,hF0,hFh⟩,_⟩ :=
    Qs (xi (a*q) (c*q)) hU hV v1 v2 ve
      (xl hℓ_hom e₂) ((xj (a*q) (c*q) _).mp vg)
  dsimp only at v5 hC0 hCh hF0 hFh
  have vd : ∑ i,e₁ i<(a+c)*q:=by
    have : a*q+c*q=(a+c)*q:=by ring
    omega
  have va : IsRelPrime P Q :=
    (xx hℓ_ne hℓ_hom vd
      v3 hP0 hPh hQ0 hQh).mp v4
  let eL:=fun i=>max (e₁ i) (e₂ i);let d₁:=fun i=>eL i - e₁ i;let d₂:=fun i=>eL i - e₂ i
  have hL1 : xk ℓ eL=xk ℓ d₁*xk ℓ e₁:=by
    rw [← xn];congr 1;ext i;exact (zi (le_max_left _ _)).symm
  have hL2 : xk ℓ eL=xk ℓ d₂*xk ℓ e₂:=by
    rw [← xn];congr 1;ext i;exact (zi (le_max_right _ _)).symm
  have hsum_d1 : ∑ i,d₁ i+∑ i,e₁ i=∑ i,eL i:=by
    rw [← yS];exact zp rfl fun i _=>zi (le_max_left _ _)
  have hsum_d2 : ∑ i,d₂ i+∑ i,e₂ i=∑ i,eL i:=by
    rw [← yS];exact zp rfl fun i _=>zi (le_max_right _ _)
  have v9 : xk ℓ eL ∈ zd ({z0 0^(a*q),z0 1^(c*q)} : Set (P2 K)):=by
    rw [hL1];exact zE _ _ ((xj (a*q) (c*q) _).mp v4.1)
  have v8 : ∑ i,eL i<a*q+c*q:=by
    change ∑ i,max (e₁ i) (e₂ i)<a*q+c*q;have : a*q+c*q=(a+c)*q:=by ring
    omega
  have v0:=Qs (xi (a*q) (c*q)) hU hV v1 v2
    v8 (xl hℓ_hom eL) v9
  have v6 : (xk ℓ d₁*P,xk ℓ d₁*Q)=(xk ℓ d₂*C,xk ℓ d₂*F):=by
    have h1 : (xk ℓ d₁*P,xk ℓ d₁*Q)=v0.choose:=v0.unique
      ⟨by rw [hL1,v3];ring,
       fun hlt=>by rw [hP0 (by omega),mul_zero],
       fun hge=>by
         by_cases h1' : a*q≤∑ i,e₁ i
         . have : ∑ i,d₁ i+(∑ i,e₁ i - a*q)=∑ i,eL i - a*q:=by omega
           rw [← this];exact (xl hℓ_hom d₁).mul (hPh h1')
         . rw [hP0 (by omega),mul_zero];exact Zx _ _ _,
       fun hlt=>by rw [hQ0 (by omega),mul_zero],
       fun hge=>by
         by_cases h1' : c*q≤∑ i,e₁ i
         . have : ∑ i,d₁ i+(∑ i,e₁ i - c*q)=∑ i,eL i - c*q:=by omega
           rw [← this];exact (xl hℓ_hom d₁).mul (hQh h1')
         . rw [hQ0 (by omega),mul_zero];exact Zx _ _ _⟩
      v0.choose_spec.1
    have h2 : (xk ℓ d₂*C,xk ℓ d₂*F)=v0.choose:=v0.unique
      ⟨by rw [hL2,v5];ring,
       fun hlt=>by rw [hC0 (by omega),mul_zero],
       fun hge=>by
         by_cases h2' : a*q≤∑ i,e₂ i
         . have : ∑ i,d₂ i+(∑ i,e₂ i - a*q)=∑ i,eL i - a*q:=by omega
           rw [← this];exact (xl hℓ_hom d₂).mul (hCh h2')
         . rw [hC0 (by omega),mul_zero];exact Zx _ _ _,
       fun hlt=>by rw [hF0 (by omega),mul_zero],
       fun hge=>by
         by_cases h2' : c*q≤∑ i,e₂ i
         . have : ∑ i,d₂ i+(∑ i,e₂ i - c*q)=∑ i,eL i - c*q:=by omega
           rw [← this];exact (xl hℓ_hom d₂).mul (hFh h2')
         . rw [hF0 (by omega),mul_zero];exact Zx _ _ _⟩
      v0.choose_spec.1
    exact h1.trans h2.symm
  have vf : xk ℓ d₁*P=xk ℓ d₂*C:=congrArg Prod.fst v6;have vb : xk ℓ d₁*Q=xk ℓ d₂*F:=congrArg Prod.snd v6
  have hKP : xk ℓ e₂*P=xk ℓ e₁*C:=by
    apply mul_left_cancel₀ (xm hℓ_ne d₂)
    calc xk ℓ d₂*(xk ℓ e₂*P)=xk ℓ eL*P:=by rw [← mul_assoc,← hL2]
      _=xk ℓ e₁*(xk ℓ d₁*P):=by rw [hL1];ring
      _=xk ℓ e₁*(xk ℓ d₂*C):=by rw [vf]
      _=xk ℓ d₂*(xk ℓ e₁*C):=by ring
  have hKQ : xk ℓ e₂*Q=xk ℓ e₁*F:=by
    apply mul_left_cancel₀ (xm hℓ_ne d₂)
    calc xk ℓ d₂*(xk ℓ e₂*Q)=xk ℓ eL*Q:=by rw [← mul_assoc,← hL2]
      _=xk ℓ e₁*(xk ℓ d₁*Q):=by rw [hL1];ring
      _=xk ℓ e₁*(xk ℓ d₂*F):=by rw [vb]
      _=xk ℓ d₂*(xk ℓ e₁*F):=by ring
  have v7 : xk ℓ e₁ ∣ xk ℓ e₂:=by
    let _:=UniqueFactorizationMonoid.toGCDMonoid (P2 K);have hu : IsUnit (gcd P Q):=va (gcd_dvd_left P Q) (gcd_dvd_right P Q)
    have h1 : xk ℓ e₁ ∣ gcd (xk ℓ e₂*P) (xk ℓ e₂*Q) :=
      dvd_gcd ⟨C,hKP⟩ ⟨F,hKQ⟩
    have h2 : xk ℓ e₁ ∣ xk ℓ e₂*gcd P Q:=h1.trans (gcd_mul_left' (xk ℓ e₂) P Q).dvd;exact hu.dvd_mul_right.mp h2
  exact (xr hℓ_ne hℓ_hom hℓ_na e₁ e₂).mp v7
lemma xC {K : Type} [Field K] {N : ℕ} {a c q : ℕ}
    (ℓ : Fin N→P2 K) {e : Fin N→ℕ}
    (v0 : QQ (a*q) (c*q) (xk ℓ e)) :
    ∃ v : Fin N→ℕ,(∀ i,v i≤e i)∧xv a c q ℓ v:=by
  classical
  have : ∀ s : ℕ,∀ e : Fin N→ℕ,∑ i,e i=s →
      QQ (a*q) (c*q) (xk ℓ e) →
      ∃ v : Fin N→ℕ,(∀ i,v i≤e i)∧xv a c q ℓ v:=by
    intro s
    induction s using z1j with
    | h s ih =>
      intro e hsum v0
      by_cases v1 : ∀ i : Fin N,1≤e i→¬ QQ (a*q) (c*q) (xk ℓ (zS e i (e i - 1)))
      . exact ⟨e,fun _=>le_rfl,v0,v1⟩
      . push Not at v1
        obtain ⟨i,hi,v4⟩:=v1;let e':=zS e i (e i - 1)
        have v5 : ∑ j,e' j=s - 1:=by
          have h1:=Y2 Finset.univ e (zo i);have h2:=Y2 Finset.univ e' (zo i)
          have h3 : ∑ j ∈ Finset.univ.erase i,e' j=∑ j ∈ Finset.univ.erase i,e j :=
            zp rfl fun j hj=>yg (y3.mp hj).1 _ _
          have h4 : e' i=e i - 1:=Yo _ _ _;omega
        have hs_pos : 1≤ s:=by
          have : e i≤∑ j,e j:=ZH (fun _ _=>Z4 _) (zo i);omega
        obtain ⟨v,v2,v3⟩:=ih (s - 1) (by omega) e' v5 v4
        refine ⟨v,fun j=>(v2 j).trans ?_,v3⟩
        by_cases hji : j=i
        . subst hji;simp [e']
        . simp [e',yg hji]
  exact this (∑ i,e i) e rfl v0
lemma xD {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ}
    (hp : p.Prime) [CharP K p] {a c e₀ : ℕ} (ha : 1≤a) (hc : 1≤c) (he₀ : 1≤e₀)
    {ℓ : Fin N→P2 K} (hℓ_ne : ∀ i,ℓ i≠0) (hℓ_hom : ∀ i,(ℓ i).IsHomogeneous 1)
    (hℓ_na : ∀ i j,i≠j→¬ Associated (ℓ i) (ℓ j))
    {v : Fin N→ℕ} (vl : xv a c (p^e₀) ℓ v)
    (vH : ∃ i₀ : Fin N,¬ p ∣ v i₀) :
    (a+c)*p^e₀≤(∑ i : Fin N,v i)+(N - 2):=by
  haveI : Fact p.Prime:=⟨hp⟩
  let q:=p^e₀;have vV : 1≤q:=Zt e₀ p hp.pos;have vf : p ∣ q:=dvd_pow_self p (by omega : e₀≠0)
  let h:=∑ i : Fin N,v i;have vt : h<(a+c)*q:=xw ha hc vV hℓ_hom vl
  have hU : (z0 (0 : Fin 2)^(a*q) : P2 K).IsHomogeneous (a*q):=by
    simpa using (zx K 0).pow (a*q)
  have hV : (z0 (1 : Fin 2)^(c*q) : P2 K).IsHomogeneous (c*q):=by
    simpa using (zx K 1).pow (c*q)
  have vy : (z0 (0 : Fin 2)^(a*q) : P2 K)≠0:=pow_ne_zero _ (zH (0 : Fin 2));have vE : (z0 (1 : Fin 2)^(c*q) : P2 K)≠0:=pow_ne_zero _ (zH (1 : Fin 2))
  have vC : h<a*q+c*q:=by
    have : a*q+c*q=(a+c)*q:=by ring
    omega
  obtain ⟨⟨P,Q⟩,⟨v5,hP0,hPh,hQ0,hQh⟩,_⟩ :=
    Qs (xi (a*q) (c*q)) hU hV vy vE
      vC
      (xl hℓ_hom v) ((xj (a*q) (c*q) _).mp vl.1)
  dsimp only at v5 hP0 hPh hQ0 hQh
  have va : IsRelPrime P Q :=
    (xx hℓ_ne hℓ_hom vt v5 hP0 hPh hQ0 hQh).mp vl
  obtain ⟨i₀,hi₀_ndvd⟩:=vH
  have vm : ∀ F : P2 K,xk ℓ v≠F^p:=fun F hF =>
    hi₀_ndvd (xs hp hℓ_ne hℓ_hom hℓ_na hF i₀)
  have vn : P≠0:=by
    intro h0;rw [h0,zero_mul,zero_add] at v5;have hu : IsUnit Q:=by rw [h0] at va;exact va (dvd_zero Q) dvd_rfl
    have vW : ∃ u : K,u≠0∧Q=z1 u:=by
      have vb : Q≠0:=hu.ne_zero
      have vO : Q.totalDegree=0:=by
        obtain ⟨R,hR⟩:=hu.exists_right_inv;have vk : R≠0:=fun h=>by rw [h,mul_zero] at hR;exact zero_ne_one hR
        have ⟨_,_,hs⟩:=Qm vb vk (hR ▸ Yn (Fin 2) K);omega
      have v2 : Q.IsHomogeneous 0:=by
        have h1 : c*q≤h:=by
          by_contra hlt;push Not at hlt;exact vb (hQ0 hlt)
        have:=hQh h1
        have heq:=Qi vb this;rw [vO] at heq;rwa [← heq] at this
      refine ⟨z4 0 Q,?_,?_⟩
      . intro hc0;apply vb;ext e
        by_cases he : e=0
        . rw [he,hc0,zQ]
        . exact v2.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
      . ext e;rw [Zn];split_ifs with he
        . rw [he]
        . exact v2.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
    obtain ⟨u,_,rfl⟩:=vW;obtain ⟨r,hr⟩:=xt hp u
    have vc : xk ℓ v=(z1 r*z0 1^(c*p^(e₀ - 1)))^p:=by
      rw [v5,mul_pow,← map_pow,hr,← pow_mul]
      congr 2;dsimp only [q]
      have : p^(e₀ - 1)*p=p^e₀:=by rw [← pow_succ,zi he₀]
      calc c*p^e₀=c*(p^(e₀ - 1)*p):=by rw [this]
        _=c*p^(e₀ - 1)*p:=by ring
    exact vm _ vc
  have vb : Q≠0:=by
    intro h0;rw [h0,zero_mul,add_zero] at v5;have hu : IsUnit P:=by rw [h0] at va;exact va dvd_rfl (dvd_zero P)
    have vG : ∃ u : K,u≠0∧P=z1 u:=by
      have vd : P≠0:=hu.ne_zero
      have vK : P.totalDegree=0:=by
        obtain ⟨R,hR⟩:=hu.exists_right_inv;have vk : R≠0:=fun h=>by rw [h,mul_zero] at hR;exact zero_ne_one hR
        have ⟨_,_,hs⟩:=Qm vd vk (hR ▸ Yn (Fin 2) K);omega
      have v0 : P.IsHomogeneous 0:=by
        have h1 : a*q≤h:=by
          by_contra hlt;push Not at hlt;exact vd (hP0 hlt)
        have:=hPh h1
        have heq:=Qi vd this;rw [vK] at heq;rwa [← heq] at this
      refine ⟨z4 0 P,?_,?_⟩
      . intro hc0;apply vd;ext e
        by_cases he : e=0
        . rw [he,hc0,zQ]
        . exact v0.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
      . ext e;rw [Zn];split_ifs with he
        . rw [he]
        . exact v0.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
    obtain ⟨u,_,rfl⟩:=vG;obtain ⟨r,hr⟩:=xt hp u
    have vc : xk ℓ v=(z1 r*z0 0^(a*p^(e₀ - 1)))^p:=by
      rw [v5,mul_pow,← map_pow,hr,← pow_mul]
      congr 2;dsimp only [q]
      have : p^(e₀ - 1)*p=p^e₀:=by rw [← pow_succ,zi he₀]
      calc a*p^e₀=a*(p^(e₀ - 1)*p):=by rw [this]
        _=a*p^(e₀ - 1)*p:=by ring
    exact vm _ vc
  have vj : a*q≤h:=by by_contra hlt;push Not at hlt;exact vn (hP0 hlt)
  have vp : c*q≤h:=by by_contra hlt;push Not at hlt;exact vb (hQ0 hlt)
  have v0 : P.IsHomogeneous (h - a*q):=hPh vj;have v2 : Q.IsHomogeneous (h - c*q):=hQh vp
  have vF : ∀ k : Fin 2,z7 k (z0 (0 : Fin 2)^(a*q) : P2 K)=0:=fun k=>by
    rw [Ze,nsmul_eq_mul]
    have h0 : ((a*q : ℕ) : P2 K)=0:=by
      have : ((a*q : ℕ) : K)=0:=(zO K p (a*q)).mpr (dvd_mul_of_dvd_right vf a);rw [← map_natCast z1,this,map_zero]
    rw [h0,zero_mul]
  have vM : ∀ k : Fin 2,z7 k (z0 (1 : Fin 2)^(c*q) : P2 K)=0:=fun k=>by
    rw [Ze,nsmul_eq_mul]
    have h0 : ((c*q : ℕ) : P2 K)=0:=by
      have : ((c*q : ℕ) : K)=0:=(zO K p (c*q)).mpr (dvd_mul_of_dvd_right vf c);rw [← map_natCast z1,this,map_zero]
    rw [h0,zero_mul]
  have vr : ∀ k : Fin 2,z7 k (xk ℓ v) =
      z7 k P*z0 0^(a*q) +
      z7 k Q*z0 1^(c*q):=fun k=>by
    rw [v5,map_add,ZB,ZB,vF,vM,smul_zero,smul_zero,
        zero_add,zero_add,smul_eq_mul,smul_eq_mul,mul_comm (z0 0^_),
        mul_comm (z0 1^_)]
  let Ω₀:=Q*z7 0 P - P*z7 0 Q;let Ω₁:=Q*z7 1 P - P*z7 1 Q;let Z:=xk ℓ (fun i=>v i - 1)
  have vw : Z ∣ xk ℓ v :=
    (xr hℓ_ne hℓ_hom hℓ_na _ _).mpr (fun i=>Nat.sub_le _ _)
  have vv : ∀ k : Fin 2,Z ∣ z7 k (xk ℓ v):=fun k=>by
    have vD : ∀ s : Finset (Fin N),
        z7 k (∏ i ∈ s,ℓ i^v i) =
          ∑ i ∈ s,(∏ j ∈ s.erase i,ℓ j^v j)*z7 k (ℓ i^v i):=by
      intro s
      induction s using ZZ with
      | empty=>simp
      | insert i s hi ih =>
        rw [y0 hi,ZB,ih,y9 hi,
            z1l hi,smul_eq_mul,smul_eq_mul,ZI,add_comm]
        congr 1
        refine zp rfl fun j hj=>?_
        have hji : j≠i:=fun h=>hi (h ▸ hj);rw [z1m hji.symm,y0 (by simp [hi])];ring
    change Z ∣ z7 k (∏ i : Fin N,ℓ i^v i);rw [vD Finset.univ]
    refine Finset.dvd_sum fun i _=>?_
    by_cases hvi : v i=0
    . rw [hvi,pow_zero,Derivation.map_one_eq_zero,mul_zero];exact dvd_zero Z
    . rw [Ze,smul_eq_mul,nsmul_eq_mul]
      have vS : Z ∣ (∏ j ∈ Finset.univ.erase i,ℓ j^v j)*ℓ i^(v i - 1):=by
        have h1 : (∏ j ∈ Finset.univ.erase i,ℓ j^v j)*ℓ i^(v i - 1) =
            xk ℓ (zS v i (v i - 1)):=by
          unfold xk
          rw [← ZU Finset.univ (fun j=>ℓ j^zS v i (v i - 1) j) (zo i),
              Yo,mul_comm]
          congr 1
          refine zX rfl fun j hj=>by rw [yg (y3.mp hj).1]
        rw [h1]
        refine (xr hℓ_ne hℓ_hom hℓ_na _ _).mpr fun j=>?_
        by_cases hji : j=i
        . subst hji;simp
        . rw [yg hji];exact Nat.sub_le _ _
      have V0 : (∏ j ∈ Finset.univ.erase i,ℓ j^v j) *
          ((v i : P2 K)*(ℓ i^(v i - 1)*z7 k (ℓ i))) =
          ((∏ j ∈ Finset.univ.erase i,ℓ j^v j)*ℓ i^(v i - 1)) *
          ((v i : P2 K)*z7 k (ℓ i)):=by ring
      rw [V0];exact dvd_mul_of_dvd_left vS _
  have v9Ω : ∀ k : Fin 2,Z ∣ (Q*z7 k P - P*z7 k Q):=fun k=>by
    let Ω:=Q*z7 k P - P*z7 k Q
    have h1 : Q*z7 k (xk ℓ v) - z7 k Q*xk ℓ v =
        Ω*z0 0^(a*q):=by rw [vr k,v5];dsimp only [Ω];ring
    have h2 : P*z7 k (xk ℓ v) - z7 k P*xk ℓ v =
        -Ω*z0 1^(c*q):=by rw [vr k,v5];dsimp only [Ω];ring
    have hd1 : Z ∣ Ω*z0 0^(a*q):=by
      rw [← h1];exact dvd_sub (dvd_mul_of_dvd_right (vv k) Q) (dvd_mul_of_dvd_right vw _)
    have hd2 : Z ∣ Ω*z0 1^(c*q):=by
      have : Ω*z0 1^(c*q)=-(-Ω*z0 1^(c*q)):=by ring
      rw [this,← h2];exact dvd_neg.mpr (dvd_sub (dvd_mul_of_dvd_right (vv k) P) (dvd_mul_of_dvd_right vw _))
    let _:=UniqueFactorizationMonoid.toGCDMonoid (P2 K)
    have hu : IsUnit (gcd (z0 (0 : Fin 2)^(a*q) : P2 K) (z0 1^(c*q))) :=
      xi (a*q) (c*q) (gcd_dvd_left _ _) (gcd_dvd_right _ _)
    have vg:=dvd_gcd hd1 hd2;have vX:=vg.trans (gcd_mul_left' Ω _ _).dvd;exact hu.dvd_mul_right.mp vX
  have v9Ω₀ : Z ∣ Ω₀:=v9Ω 0;have v9Ω₁ : Z ∣ Ω₁:=v9Ω 1
  have hΩ_ne : Ω₀≠0∨Ω₁≠0:=by
    by_contra vu;push Not at vu
    obtain ⟨hΩ0,hΩ1⟩:=vu
    have vx : z7 0 P=0:=by
      have heq : Q*z7 0 P=P*z7 0 Q:=sub_eq_zero.mp hΩ0
      have vh : P ∣ z7 0 P :=
        Qh va ⟨z7 0 Q,by rw [mul_comm,← heq,mul_comm]⟩
      by_contra hne
      have vo : (z7 0 P).IsHomogeneous (h - a*q - 1):=by
        have h1 : Qy 1 1 (h - a*q) P:=fun d hd=>by
          have:=v0 hd;rw [Qe] at this;omega
        have v3 : 1≤h - a*q:=by
          by_contra h0;push Not at h0
          have v1 : h - a*q=0:=by omega
          rw [v1] at v0
          have hPC : P=z1 (z4 0 P):=by
            ext e;rw [Zn];split_ifs with he
            . rw [he]
            . exact v0.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
          rw [hPC,Z7] at hne;exact hne rfl
        have h2:=QH h1 v3;intro d hd;rw [Qe];have:=h2 d hd;omega
      have ⟨hle,_⟩:=Qn hne v0 vo vh
      have v3 : 1≤h - a*q:=by
        by_contra h0;push Not at h0
        have v1 : h - a*q=0:=by omega
        rw [v1] at v0
        have hPC : P=z1 (z4 0 P):=by
          ext e;rw [Zn];split_ifs with he
          . rw [he]
          . exact v0.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
        rw [hPC,Z7] at hne;exact hne rfl
      omega
    have vs : z7 1 P=0:=by
      have heq : Q*z7 1 P=P*z7 1 Q:=sub_eq_zero.mp hΩ1
      have vh : P ∣ z7 1 P :=
        Qh va ⟨z7 1 Q,by rw [mul_comm,← heq,mul_comm]⟩
      by_contra hne
      have v3 : 1≤h - a*q:=by
        by_contra h0;push Not at h0
        have v1 : h - a*q=0:=by omega
        rw [v1] at v0
        have hPC : P=z1 (z4 0 P):=by
          ext e;rw [Zn];split_ifs with he
          . rw [he]
          . exact v0.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
        rw [hPC,Z7] at hne;exact hne rfl
      have vo : (z7 1 P).IsHomogeneous (h - a*q - 1):=by
        have h1 : Qy 1 1 (h - a*q) P:=fun d hd=>by
          have:=v0 hd;rw [Qe] at this;omega
        have h2:=QI h1 v3;intro d hd;rw [Qe];have:=h2 d hd;omega
      have ⟨hle,_⟩:=Qn hne v0 vo vh;omega
    have vJ : z7 0 Q=0:=by
      have heq : P*z7 0 Q=0:=by rw [← sub_eq_zero.mp hΩ0,vx,mul_zero]
      exact (mul_eq_zero.mp heq).resolve_left vn
    have vQ : z7 1 Q=0:=by
      have heq : P*z7 1 Q=0:=by rw [← sub_eq_zero.mp hΩ1,vs,mul_zero]
      exact (mul_eq_zero.mp heq).resolve_left vn
    obtain ⟨P₀,rfl⟩:=xu hp vx vs;obtain ⟨Q₀,rfl⟩:=xu hp vJ vQ
    haveI : CharP (P2 K) p:=charP_of_injective_ringHom (yf (Fin 2) K) p
    have vc : xk ℓ v=(P₀*z0 0^(a*p^(e₀ - 1)) +
        Q₀*z0 1^(c*p^(e₀ - 1)))^p:=by
      rw [add_pow_char,mul_pow,mul_pow,← pow_mul,← pow_mul,v5];have h1 : p^(e₀ - 1)*p=q:=by dsimp only [q];rw [← pow_succ,zi he₀]
      have h2 : a*p^(e₀ - 1)*p=a*q:=by rw [mul_assoc,h1]
      have h3 : c*p^(e₀ - 1)*p=c*q:=by rw [mul_assoc,h1]
      rw [h2,h3]
    exact vm _ vc
  have vq : z0 0*Ω₀+z0 1*Ω₁=0:=by
    have v7 : Qy 1 1 (h - a*q) P:=fun d hd=>by
      have:=v0 hd;rw [Qe] at this;omega
    have v6 : Qy 1 1 (h - c*q) Q:=fun d hd=>by
      have:=v2 hd;rw [Qe] at this;omega
    have heP:=QJ v7;have heQ:=QJ v6;simp only [yN,map_one,one_mul] at heP heQ
    have vT : z0 0*Ω₀+z0 1*Ω₁ =
        Q*(z0 0*z7 0 P+z0 1*z7 1 P) -
        P*(z0 0*z7 0 Q+z0 1*z7 1 Q):=by
      dsimp only [Ω₀,Ω₁];ring
    rw [vT,heP,heQ]
    have vP : ((h - a*q : ℕ) : K)=((h - c*q : ℕ) : K):=by
      have ha0 : ((a*q : ℕ) : K)=0:=(zO K p (a*q)).mpr (dvd_mul_of_dvd_right vf a);have hc0 : ((c*q : ℕ) : K)=0:=(zO K p (c*q)).mpr (dvd_mul_of_dvd_right vf c)
      have h1 : ((h - a*q : ℕ) : K)+((a*q : ℕ) : K)=(h : K):=by
        rw [← yC,zi vj]
      have h2 : ((h - c*q : ℕ) : K)+((c*q : ℕ) : K)=(h : K):=by
        rw [← yC,zi vp]
      rw [ha0,add_zero] at h1;rw [hc0,add_zero] at h2;exact h1.trans h2.symm
    rw [vP];ring
  have vL : z0 (1 : Fin 2) ∣ Ω₀:=by
    refine Qh xh.symm ⟨-Ω₁,?_⟩
    linear_combination vq
  obtain ⟨W,hW₀⟩:=vL
  have hW₁ : Ω₁=-z0 0*W:=by
    apply mul_left_cancel₀ (zH (R:=K) (1 : Fin 2))
    linear_combination vq - z0 0*hW₀
  have vi : W≠0:=by
    intro h0;rcases hΩ_ne with h | h
    . exact h (by rw [hW₀,h0,mul_zero])
    . exact h (by rw [hW₁,h0,mul_zero])
  have vB : Z ∣ W:=by
    let _:=UniqueFactorizationMonoid.toGCDMonoid (P2 K)
    have hu : IsUnit (gcd (z0 (0 : Fin 2) : P2 K) (z0 1)) :=
      xh (gcd_dvd_left _ _) (gcd_dvd_right _ _)
    have hd0 : Z ∣ W*z0 0:=by
      have : W*z0 0=-Ω₁:=by rw [hW₁];ring
      rw [this];exact dvd_neg.mpr v9Ω₁
    have hd1 : Z ∣ W*z0 1:=by
      rw [mul_comm,← hW₀];exact v9Ω₀
    have vg:=dvd_gcd hd0 hd1;exact hu.dvd_mul_right.mp (vg.trans (gcd_mul_left' W _ _).dvd)
  have vU : 2≤(h - a*q)+(h - c*q):=by
    rcases hΩ_ne with h0 | h1
    . have hW₀' : z0 1*W≠0:=hW₀ ▸ h0
      have v8Ω : Ω₀.IsHomogeneous ((h - a*q)+(h - c*q) - 1):=by
        have h1' : (Q*z7 0 P).IsHomogeneous ((h - a*q)+(h - c*q) - 1):=by
          by_cases hpd : z7 0 P=0
          . rw [hpd,mul_zero];exact Zx _ _ _
          . have v3 : 1≤h - a*q:=by
              by_contra hle;push Not at hle
              have v1 : h - a*q=0:=by omega
              rw [v1] at v0
              have hPC : P=z1 (z4 0 P):=by
                ext e;rw [Zn];split_ifs with he
                . rw [he]
                . exact v0.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
              rw [hPC,Z7] at hpd;exact hpd rfl
            have v7 : Qy 1 1 (h - a*q) P:=fun d hd=>by
              have:=v0 hd;rw [Qe] at this;omega
            have v4 : (z7 0 P).IsHomogeneous (h - a*q - 1):=fun d hd=>by
              rw [Qe];have:=QH v7 v3 d hd;omega
            have : (h - c*q)+(h - a*q - 1)=(h - a*q)+(h - c*q) - 1:=by omega
            rw [← this];exact v2.mul v4
        have h2' : (P*z7 0 Q).IsHomogeneous ((h - a*q)+(h - c*q) - 1):=by
          by_cases hpd : z7 0 Q=0
          . rw [hpd,mul_zero];exact Zx _ _ _
          . have v3 : 1≤h - c*q:=by
              by_contra hle;push Not at hle
              have v1 : h - c*q=0:=by omega
              rw [v1] at v2
              have hQC : Q=z1 (z4 0 Q):=by
                ext e;rw [Zn];split_ifs with he
                . rw [he]
                . exact v2.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
              rw [hQC,Z7] at hpd;exact hpd rfl
            have v6 : Qy 1 1 (h - c*q) Q:=fun d hd=>by
              have:=v2 hd;rw [Qe] at this;omega
            have v4 : (z7 0 Q).IsHomogeneous (h - c*q - 1):=fun d hd=>by
              rw [Qe];have:=QH v6 v3 d hd;omega
            have : (h - a*q)+(h - c*q - 1)=(h - a*q)+(h - c*q) - 1:=by omega
            rw [← this];exact v0.mul v4
        exact h1'.sub h2'
      have ⟨hle,_⟩:=Qn h0 (zx K 1) v8Ω ⟨W,hW₀⟩;omega
    . have v8Ω : Ω₁.IsHomogeneous ((h - a*q)+(h - c*q) - 1):=by
        have h1' : (Q*z7 1 P).IsHomogeneous ((h - a*q)+(h - c*q) - 1):=by
          by_cases hpd : z7 1 P=0
          . rw [hpd,mul_zero];exact Zx _ _ _
          . have v3 : 1≤h - a*q:=by
              by_contra hle;push Not at hle
              have v1 : h - a*q=0:=by omega
              rw [v1] at v0
              have hPC : P=z1 (z4 0 P):=by
                ext e;rw [Zn];split_ifs with he
                . rw [he]
                . exact v0.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
              rw [hPC,Z7] at hpd;exact hpd rfl
            have v7 : Qy 1 1 (h - a*q) P:=fun d hd=>by
              have:=v0 hd;rw [Qe] at this;omega
            have v4 : (z7 1 P).IsHomogeneous (h - a*q - 1):=fun d hd=>by
              rw [Qe];have:=QI v7 v3 d hd;omega
            have : (h - c*q)+(h - a*q - 1)=(h - a*q)+(h - c*q) - 1:=by omega
            rw [← this];exact v2.mul v4
        have h2' : (P*z7 1 Q).IsHomogeneous ((h - a*q)+(h - c*q) - 1):=by
          by_cases hpd : z7 1 Q=0
          . rw [hpd,mul_zero];exact Zx _ _ _
          . have v3 : 1≤h - c*q:=by
              by_contra hle;push Not at hle
              have v1 : h - c*q=0:=by omega
              rw [v1] at v2
              have hQC : Q=z1 (z4 0 Q):=by
                ext e;rw [Zn];split_ifs with he
                . rw [he]
                . exact v2.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
              rw [hQC,Z7] at hpd;exact hpd rfl
            have v6 : Qy 1 1 (h - c*q) Q:=fun d hd=>by
              have:=v2 hd;rw [Qe] at this;omega
            have v4 : (z7 1 Q).IsHomogeneous (h - c*q - 1):=fun d hd=>by
              rw [Qe];have:=QI v6 v3 d hd;omega
            have : (h - a*q)+(h - c*q - 1)=(h - a*q)+(h - c*q) - 1:=by omega
            rw [← this];exact v0.mul v4
        exact h1'.sub h2'
      have ⟨hle,_⟩:=Qn h1 (zx K 0) v8Ω ⟨-W,by rw [hW₁];ring⟩
      omega
  have vZ : W.IsHomogeneous ((h - a*q)+(h - c*q) - 2):=by
    rcases hΩ_ne with h0 | h1
    . have v8Ω : Ω₀.IsHomogeneous ((h - a*q)+(h - c*q) - 1):=by
        have h1' : (Q*z7 0 P).IsHomogeneous ((h - a*q)+(h - c*q) - 1):=by
          by_cases hpd : z7 0 P=0
          . rw [hpd,mul_zero];exact Zx _ _ _
          . have v3 : 1≤h - a*q:=by
              by_contra hle;push Not at hle
              have v1 : h - a*q=0:=by omega
              rw [v1] at v0
              have hPC : P=z1 (z4 0 P):=by
                ext e;rw [Zn];split_ifs with he
                . rw [he]
                . exact v0.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
              rw [hPC,Z7] at hpd;exact hpd rfl
            have v7 : Qy 1 1 (h - a*q) P:=fun d hd=>by
              have:=v0 hd;rw [Qe] at this;omega
            have v4 : (z7 0 P).IsHomogeneous (h - a*q - 1):=fun d hd=>by
              rw [Qe];have:=QH v7 v3 d hd;omega
            have : (h - c*q)+(h - a*q - 1)=(h - a*q)+(h - c*q) - 1:=by omega
            rw [← this];exact v2.mul v4
        have h2' : (P*z7 0 Q).IsHomogeneous ((h - a*q)+(h - c*q) - 1):=by
          by_cases hpd : z7 0 Q=0
          . rw [hpd,mul_zero];exact Zx _ _ _
          . have v3 : 1≤h - c*q:=by
              by_contra hle;push Not at hle
              have v1 : h - c*q=0:=by omega
              rw [v1] at v2
              have hQC : Q=z1 (z4 0 Q):=by
                ext e;rw [Zn];split_ifs with he
                . rw [he]
                . exact v2.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
              rw [hQC,Z7] at hpd;exact hpd rfl
            have v6 : Qy 1 1 (h - c*q) Q:=fun d hd=>by
              have:=v2 hd;rw [Qe] at this;omega
            have v4 : (z7 0 Q).IsHomogeneous (h - c*q - 1):=fun d hd=>by
              rw [Qe];have:=QH v6 v3 d hd;omega
            have : (h - a*q)+(h - c*q - 1)=(h - a*q)+(h - c*q) - 1:=by omega
            rw [← this];exact v0.mul v4
        exact h1'.sub h2'
      have ⟨_,ve,vR⟩:=Qm (zH (R:=K) (1 : Fin 2)) vi (hW₀ ▸ v8Ω)
      have hX1d : (z0 (1 : Fin 2) : P2 K).totalDegree=1 :=
        Qi (zH (R:=K) (1 : Fin 2)) (zx K 1)
      have hWd : W.totalDegree=(h - a*q)+(h - c*q) - 2:=by omega
      rwa [hWd] at ve
    . have v8Ω : Ω₁.IsHomogeneous ((h - a*q)+(h - c*q) - 1):=by
        have h1' : (Q*z7 1 P).IsHomogeneous ((h - a*q)+(h - c*q) - 1):=by
          by_cases hpd : z7 1 P=0
          . rw [hpd,mul_zero];exact Zx _ _ _
          . have v3 : 1≤h - a*q:=by
              by_contra hle;push Not at hle
              have v1 : h - a*q=0:=by omega
              rw [v1] at v0
              have hPC : P=z1 (z4 0 P):=by
                ext e;rw [Zn];split_ifs with he
                . rw [he]
                . exact v0.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
              rw [hPC,Z7] at hpd;exact hpd rfl
            have v7 : Qy 1 1 (h - a*q) P:=fun d hd=>by
              have:=v0 hd;rw [Qe] at this;omega
            have v4 : (z7 1 P).IsHomogeneous (h - a*q - 1):=fun d hd=>by
              rw [Qe];have:=QI v7 v3 d hd;omega
            have : (h - c*q)+(h - a*q - 1)=(h - a*q)+(h - c*q) - 1:=by omega
            rw [← this];exact v2.mul v4
        have h2' : (P*z7 1 Q).IsHomogeneous ((h - a*q)+(h - c*q) - 1):=by
          by_cases hpd : z7 1 Q=0
          . rw [hpd,mul_zero];exact Zx _ _ _
          . have v3 : 1≤h - c*q:=by
              by_contra hle;push Not at hle
              have v1 : h - c*q=0:=by omega
              rw [v1] at v2
              have hQC : Q=z1 (z4 0 Q):=by
                ext e;rw [Zn];split_ifs with he
                . rw [he]
                . exact v2.coeff_eq_zero (fun hd=>he (by ext k;have:=q6 e k;simp;omega))
              rw [hQC,Z7] at hpd;exact hpd rfl
            have v6 : Qy 1 1 (h - c*q) Q:=fun d hd=>by
              have:=v2 hd;rw [Qe] at this;omega
            have v4 : (z7 1 Q).IsHomogeneous (h - c*q - 1):=fun d hd=>by
              rw [Qe];have:=QI v6 v3 d hd;omega
            have : (h - a*q)+(h - c*q - 1)=(h - a*q)+(h - c*q) - 1:=by omega
            rw [← this];exact v0.mul v4
        exact h1'.sub h2'
      have vY : -W≠0:=neg_ne_zero.mpr vi;have vI : (z0 (0 : Fin 2) : P2 K)*(-W)=Ω₁:=by rw [hW₁];ring
      have ⟨_,ve,vR⟩:=Qm (zH (R:=K) (0 : Fin 2)) vY
        (vI.symm ▸ v8Ω)
      have hX0d : (z0 (0 : Fin 2) : P2 K).totalDegree=1 :=
        Qi (zH (R:=K) (0 : Fin 2)) (zx K 0)
      have hWd : (-W).totalDegree=(h - a*q)+(h - c*q) - 2:=by omega
      rw [hWd] at ve;simpa using ve.neg
  have ⟨vz,_⟩:=Qn vi (xl hℓ_hom (fun i=>v i - 1)) vZ vB
  have vN : h≤(∑ i : Fin N,(v i - 1))+N:=by
    have h1 : ∀ i : Fin N,v i≤(v i - 1)+1:=fun i=>by omega
    calc h=∑ i : Fin N,v i:=rfl
      _≤∑ i : Fin N,((v i - 1)+1):=y4 fun i _=>h1 i
      _=(∑ i : Fin N,(v i - 1))+N:=by rw [yS,yk,ys,Fintype.card_fin,smul_eq_mul,mul_one]
  have vA : a*q+c*q=(a+c)*q:=by ring
  change (a+c)*q≤h+(N - 2)
  clear*- vz vN vj vp vA vU vt
  omega
theorem xE {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ}
    (hp : p.Prime) [CharP K p] {a c : ℕ} (ha : 1≤a) (hc : 1≤c)
    (hN : 1≤N)
    {ℓ : Fin N→P2 K} (hℓ_ne : ∀ i,ℓ i≠0) (hℓ_hom : ∀ i,(ℓ i).IsHomogeneous 1)
    (hℓ_na : ∀ i j,i≠j→¬ Associated (ℓ i) (ℓ j))
    {b : Fin N→ℕ} (hb : ∀ i,1≤b i)
    {T : ℝ}
    (vy : ∀ e m : ℕ,QQ (a*p^e) (c*p^e) (xk ℓ b^m) →
      T≤(m : ℝ) / (p : ℝ)^e)
    (vk : ∀ t : ℝ,T<t→∃ e m : ℕ,
      QQ (a*p^e) (c*p^e) (xk ℓ b^m)∧(m : ℝ) / (p : ℝ)^e<t)
    (hTS : T<(a+c : ℝ) / (∑ i : Fin N,b i : ℕ)) :
    let D:=∑ i : Fin N,b i;let S : ℝ:=(a+c : ℝ) / D
    ∃ (e₀ : ℕ) (v : Fin N→ℕ),
      xv a c (p^e₀) ℓ v ∧
      (∀ i,(v i : ℝ) / (p : ℝ)^e₀<S*(b i : ℝ)) ∧
      (∀ i,(v i : ℝ) / ((p : ℝ)^e₀*(b i : ℝ))≤T) ∧
      (∃ i,(v i : ℝ) / ((p : ℝ)^e₀*(b i : ℝ))=T) ∧
      (∀ (e' : ℕ) (w : Fin N→ℕ),
        xv a c (p^e') ℓ w →
        (∀ i,(w i : ℝ) / (p : ℝ)^e'<S*(b i : ℝ)) →
        ∀ i,v i*p^e'=w i*p^e₀) ∧
      (1≤e₀→S - T≤((N - 2 : ℕ) : ℝ) / ((p : ℝ)*(D : ℝ))):=by
  intro D S
  have vn : 1≤D:=by
    dsimp only [D];have h0 : (⟨0,hN⟩ : Fin N) ∈ Finset.univ:=zo _;exact (hb ⟨0,hN⟩).trans (ZH (fun _ _=>Z4 _) h0)
  have v6 : (0 : ℝ)<(D : ℝ):=by exact_mod_cast vn
  have v1 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
  obtain ⟨e₁,m₁,vJ,vi⟩:=vk S hTS;have vS : xk ℓ b^m₁=xk ℓ (fun i=>m₁*b i):=(xo ℓ m₁ b).symm;obtain ⟨v₁,vz,vK⟩:=xC ℓ (vS ▸ vJ)
  have vF : ∀ i,(v₁ i : ℝ) / (p : ℝ)^e₁<S*(b i : ℝ):=fun i=>by
    have h1 : (v₁ i : ℝ)≤(m₁ : ℝ)*(b i : ℝ):=by exact_mod_cast vz i
    have hpe : (0 : ℝ)<(p : ℝ)^e₁:=pow_pos v1 e₁;have hbi : (0 : ℝ)<(b i : ℝ):=by exact_mod_cast hb i
    calc (v₁ i : ℝ) / (p : ℝ)^e₁≤((m₁ : ℝ)*(b i : ℝ)) / (p : ℝ)^e₁ :=
          div_le_div_of_nonneg_right h1 hpe.le
      _=((m₁ : ℝ) / (p : ℝ)^e₁)*(b i : ℝ):=by ring
      _<S*(b i : ℝ):=mul_lt_mul_of_pos_right vi hbi
  classical
  have vd : ∃ e : ℕ,∃ v : Fin N→ℕ,
      xv a c (p^e) ℓ v∧∀ i,(v i : ℝ) / (p : ℝ)^e<S*(b i : ℝ) :=
    ⟨e₁,v₁,vK,vF⟩
  let e₀:=yM vd;obtain ⟨v,v5,v7⟩:=yv vd;have v2 : (0 : ℝ)<(p : ℝ)^e₀:=pow_pos v1 e₀
  have vw : ∀ (e' : ℕ) (w : Fin N→ℕ),
      xv a c (p^e') ℓ w →
      (∀ i,(w i : ℝ) / (p : ℝ)^e'<S*(b i : ℝ)) →
      ∀ i,v i*p^e'=w i*p^e₀:=by
    intro e' w vD vC i;let v0:=max e₀ e';let v':=fun j=>p^(v0 - e₀)*v j;let w':=fun j=>p^(v0 - e')*w j
    have v8 : xv a c (p^v0) ℓ v':=by
      have h1:=(xA hp ha hc (Zt e₀ p hp.pos) hℓ_ne hℓ_hom (v0 - e₀) v).mp v5;rwa [← pow_add,zi (le_max_left e₀ e')] at h1
    have vg : xv a c (p^v0) ℓ w':=by
      have h1:=(xA hp ha hc (Zt e' p hp.pos) hℓ_ne hℓ_hom (v0 - e') w).mp vD;rwa [← pow_add,zi (le_max_right e₀ e')] at h1
    have ve : ∀ j,((max (v' j) (w' j) : ℕ) : ℝ)<S*(b j : ℝ)*(p : ℝ)^v0:=fun j=>by
      have h1 : (v' j : ℝ)<S*(b j : ℝ)*(p : ℝ)^v0:=by
        dsimp only [v']
        have v3 : (p : ℝ)^v0=(p : ℝ)^(v0 - e₀)*(p : ℝ)^e₀:=by
          rw [← pow_add,zi (le_max_left e₀ e')]
        have hlt:=(div_lt_iff₀ v2).mp (v7 j);push_cast;rw [v3];have : (0 : ℝ)<(p : ℝ)^(v0 - e₀):=pow_pos v1 _;nlinarith
      have h2 : (w' j : ℝ)<S*(b j : ℝ)*(p : ℝ)^v0:=by
        dsimp only [w']
        have v3 : (p : ℝ)^v0=(p : ℝ)^(v0 - e')*(p : ℝ)^e':=by
          rw [← pow_add,zi (le_max_right e₀ e')]
        have hlt:=(div_lt_iff₀ (pow_pos v1 e')).mp (vC j);push_cast;rw [v3];have : (0 : ℝ)<(p : ℝ)^(v0 - e'):=pow_pos v1 _;nlinarith
      rw [z0m];exact max_lt h1 h2
    have v9 : ∑ j : Fin N,max (v' j) (w' j)<(a+c)*p^v0:=by
      have vc : ((∑ j : Fin N,max (v' j) (w' j) : ℕ) : ℝ)<((a+c)*p^v0 : ℕ):=by
        rw [y5]
        calc ∑ j : Fin N,((max (v' j) (w' j) : ℕ) : ℝ)
            < ∑ j : Fin N,(S*(b j : ℝ)*(p : ℝ)^v0) :=
              z1u (YN.mpr ⟨⟨0,hN⟩⟩) (fun j _=>ve j)
          _=S*(∑ j : Fin N,(b j : ℝ))*(p : ℝ)^v0:=by
              rw [← z0n,← ZI]
          _=((a+c)*p^v0 : ℕ):=by
              dsimp only [S,D];have vb : (∑ x : Fin N,(b x : ℝ))≠0:=by rw [← y5];exact v6.ne'
              rw [← y5];push_cast;field_simp [vb]
      exact_mod_cast vc
    have vM:=xB ha hc (Zt v0 p hp.pos) hℓ_ne hℓ_hom hℓ_na v8 vg.1 v9 i;have vP:=xB ha hc (Zt v0 p hp.pos) hℓ_ne hℓ_hom hℓ_na vg v8.1
      (by simpa [max_comm] using v9) i
    have vf : v' i=w' i:=le_antisymm vM vP;dsimp only [v',w'] at vf
    have vQ : p^v0*(v i*p^e')=p^v0*(w i*p^e₀):=by
      have h1 : p^v0=p^(v0 - e₀)*p^e₀:=by rw [← pow_add,zi (le_max_left e₀ e')]
      have h2 : p^v0=p^(v0 - e')*p^e':=by rw [← pow_add,zi (le_max_right e₀ e')]
      calc p^v0*(v i*p^e')=(p^(v0 - e₀)*v i)*(p^e₀*p^e'):=by rw [h1];ring
        _=(p^(v0 - e')*w i)*(p^e₀*p^e'):=by rw [vf]
        _=p^v0*(w i*p^e₀):=by rw [h2];ring
    exact mul_left_cancel₀ (pow_pos hp.pos v0).ne' vQ
  let t₀ : ℝ:=Finset.univ.sup' (YN.mpr ⟨⟨0,hN⟩⟩)
    (fun i : Fin N=>(v i : ℝ) / ((p : ℝ)^e₀*(b i : ℝ)))
  have ht₀_ge : ∀ i,(v i : ℝ) / ((p : ℝ)^e₀*(b i : ℝ))≤t₀:=fun i =>
    Finset.le_sup' (fun i : Fin N=>(v i : ℝ) / ((p : ℝ)^e₀*(b i : ℝ))) (zo i)
  have ht₀_ex : ∃ i,(v i : ℝ) / ((p : ℝ)^e₀*(b i : ℝ))=t₀:=by
    obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_sup' (YN.mpr ⟨⟨0,hN⟩⟩)
      (fun i : Fin N=>(v i : ℝ) / ((p : ℝ)^e₀*(b i : ℝ)))
    exact ⟨i,hi.symm⟩
  have ht₀_lt_S : t₀<S:=by
    obtain ⟨i,hi⟩:=ht₀_ex;rw [← hi];have hbi : (0 : ℝ)<(b i : ℝ):=by exact_mod_cast hb i
    rw [div_lt_iff₀ (mul_pos v2 hbi)];have hlt:=(div_lt_iff₀ v2).mp (v7 i);linarith
  have vv₀ : T≤t₀:=by
    by_contra hgt;push Not at hgt
    have vL : 0<T - t₀:=by linarith
    obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one vL (by
      rw [inv_lt_one_iff₀];exact Or.inr (by exact_mod_cast hp.one_lt) : ((p : ℝ)⁻¹)<1)
    let e':=max e₀ k;have v4 : (0 : ℝ)<(p : ℝ)^e':=pow_pos v1 e'
    have vs : 1 / (p : ℝ)^e'<T - t₀:=by
      have h1 : (p : ℝ)^k≤(p : ℝ)^e':=pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (le_max_right e₀ k)
      calc 1 / (p : ℝ)^e'≤1 / (p : ℝ)^k:=one_div_le_one_div_of_le (pow_pos v1 k) h1
        _=((p : ℝ)⁻¹)^k:=by rw [inv_pow,one_div]
        _<T - t₀:=hk
    have ht₀_nonneg : 0≤t₀:=by
      have:=ht₀_ge ⟨0,hN⟩
      exact le_trans (div_nonneg (y6 _) (mul_nonneg v2.le (y6 _))) this
    let m:=Nat.floor ((p : ℝ)^e'*t₀)+1
    have hm_gt : (p : ℝ)^e'*t₀<(m : ℝ):=by
      dsimp only [m];push_cast;exact Nat.lt_floor_add_one _
    have hm_lt : (m : ℝ) / (p : ℝ)^e'<T:=by
      have hfl : (Nat.floor ((p : ℝ)^e'*t₀) : ℝ)≤(p : ℝ)^e'*t₀ :=
        Nat.floor_le (mul_nonneg v4.le ht₀_nonneg)
      rw [div_lt_iff₀ v4];have h1 : (1 : ℝ)<(T - t₀)*(p : ℝ)^e':=by rwa [div_lt_iff₀ v4] at vs
      dsimp only [m];push_cast;linarith
    have vo : ∀ i,p^(e' - e₀)*v i≤ m*b i:=fun i=>by
      have h1:=ht₀_ge i;have hbi : (0 : ℝ)<(b i : ℝ):=by exact_mod_cast hb i
      have h2 : (v i : ℝ)≤t₀*((p : ℝ)^e₀*(b i : ℝ)):=(div_le_iff₀ (mul_pos v2 hbi)).mp h1
      have h3 : ((p^(e' - e₀)*v i : ℕ) : ℝ)<((m*b i : ℕ) : ℝ):=by
        have vA : (p : ℝ)^e'=(p : ℝ)^(e' - e₀)*(p : ℝ)^e₀:=by
          rw [← pow_add,zi (le_max_left e₀ k)]
        push_cast;have vh : (0 : ℝ)<(p : ℝ)^(e' - e₀):=pow_pos v1 _
        have h4 : (p : ℝ)^(e' - e₀)*(v i : ℝ)≤(p : ℝ)^e'*t₀*(b i : ℝ):=by
          rw [vA];nlinarith
        nlinarith
      exact_mod_cast h3.le
    have vt : xv a c (p^e') ℓ (fun i=>p^(e' - e₀)*v i):=by
      have h1:=(xA hp ha hc (Zt e₀ p hp.pos) hℓ_ne hℓ_hom (e' - e₀) v).mp v5;rwa [← pow_add,zi (le_max_left e₀ k)] at h1
    have vq : xk ℓ (fun i=>p^(e' - e₀)*v i) ∣ xk ℓ b^m:=by
      rw [← xo];exact (xr hℓ_ne hℓ_hom hℓ_na _ _).mpr vo
    obtain ⟨Q,hQ⟩:=vq
    have vr : QQ (a*p^e') (c*p^e') (xk ℓ b^m):=by
      rw [hQ];exact QU vt.1 Q
    have hle_T:=vy e' m vr;linarith
  have ht₀_le_T : t₀≤T:=by
    by_contra hlt;push Not at hlt
    obtain ⟨e',m',hmem',vu⟩:=vk t₀ hlt;let v0:=max e₀ e';let v':=fun j=>p^(v0 - e₀)*v j;let w':=fun j=>p^(v0 - e')*(m'*b j)
    have v8 : xv a c (p^v0) ℓ v':=by
      have h1:=(xA hp ha hc (Zt e₀ p hp.pos) hℓ_ne hℓ_hom (v0 - e₀) v).mp v5;rwa [← pow_add,zi (le_max_left e₀ e')] at h1
    have vB : QQ (a*p^v0) (c*p^v0) (xk ℓ w'):=by
      have h1 : xk ℓ w'=(xk ℓ b^m')^p^(v0 - e'):=by
        rw [← xo ℓ m' b,← xo ℓ (p^(v0 - e'))]
      rw [h1,x2 hp (v0 - e')]
      have hpe : p^v0=p^(v0 - e')*p^e':=by
        rw [← pow_add,zi (le_max_right e₀ e')]
      have hpt : 0<p^(v0 - e'):=pow_pos hp.pos _
      have vR : (a*p^v0+p^(v0 - e') - 1) / p^(v0 - e')=a*p^e':=by
        rw [hpe];have : a*(p^(v0 - e')*p^e')=p^(v0 - e')*(a*p^e'):=by ring
        rw [this,yw hpt,zA hpt,
            zB (by omega : p^(v0 - e') - 1<p^(v0 - e')),add_zero]
      have vT : (c*p^v0+p^(v0 - e') - 1) / p^(v0 - e')=c*p^e':=by
        rw [hpe];have : c*(p^(v0 - e')*p^e')=p^(v0 - e')*(c*p^e'):=by ring
        rw [this,yw hpt,zA hpt,
            zB (by omega : p^(v0 - e') - 1<p^(v0 - e')),add_zero]
      rwa [vR,vT]
    have ve : ∀ j,((max (v' j) (w' j) : ℕ) : ℝ)<S*(b j : ℝ)*(p : ℝ)^v0:=fun j=>by
      have h1 : (v' j : ℝ)<S*(b j : ℝ)*(p : ℝ)^v0:=by
        dsimp only [v']
        have v3 : (p : ℝ)^v0=(p : ℝ)^(v0 - e₀)*(p : ℝ)^e₀:=by
          rw [← pow_add,zi (le_max_left e₀ e')]
        have vi:=(div_lt_iff₀ v2).mp (v7 j);push_cast;rw [v3];have : (0 : ℝ)<(p : ℝ)^(v0 - e₀):=pow_pos v1 _;nlinarith
      have h2 : (w' j : ℝ)<S*(b j : ℝ)*(p : ℝ)^v0:=by
        dsimp only [w']
        have v3 : (p : ℝ)^v0=(p : ℝ)^(v0 - e')*(p : ℝ)^e':=by
          rw [← pow_add,zi (le_max_right e₀ e')]
        have hlt2 : (m' : ℝ)<S*(p : ℝ)^e':=(div_lt_iff₀ (pow_pos v1 e')).mp (vu.trans ht₀_lt_S);push_cast;rw [v3];have vh : (0 : ℝ)<(p : ℝ)^(v0 - e'):=pow_pos v1 _;have hbi : (0 : ℝ)<(b j : ℝ):=by exact_mod_cast hb j
        have hpb : 0<(p : ℝ)^(v0 - e')*(b j : ℝ):=mul_pos vh hbi;nlinarith
      rw [z0m];exact max_lt h1 h2
    have v9 : ∑ j : Fin N,max (v' j) (w' j)<(a+c)*p^v0:=by
      have vc : ((∑ j : Fin N,max (v' j) (w' j) : ℕ) : ℝ)<((a+c)*p^v0 : ℕ):=by
        rw [y5]
        calc ∑ j : Fin N,((max (v' j) (w' j) : ℕ) : ℝ)
            < ∑ j : Fin N,(S*(b j : ℝ)*(p : ℝ)^v0) :=
              z1u (YN.mpr ⟨⟨0,hN⟩⟩) (fun j _=>ve j)
          _=S*(∑ j : Fin N,(b j : ℝ))*(p : ℝ)^v0:=by rw [← z0n,← ZI]
          _=((a+c)*p^v0 : ℕ):=by
              dsimp only [S,D];have vb : (∑ x : Fin N,(b x : ℝ))≠0:=by rw [← y5];exact v6.ne'
              rw [← y5];push_cast;field_simp [vb]
      exact_mod_cast vc
    have hle:=xB ha hc (Zt v0 p hp.pos) hℓ_ne hℓ_hom hℓ_na v8 vB v9;obtain ⟨i₀,hi₀⟩:=ht₀_ex;have vj:=hle i₀;dsimp only [v',w'] at vj
    have vN : ((p^(v0 - e₀)*v i₀ : ℕ) : ℝ)≤((p^(v0 - e')*(m'*b i₀) : ℕ) : ℝ):=by
      exact_mod_cast vj
    push_cast at vN
    have vp : (p : ℝ)^v0=(p : ℝ)^(v0 - e₀)*(p : ℝ)^e₀:=by
      rw [← pow_add,zi (le_max_left e₀ e')]
    have vO : (p : ℝ)^v0=(p : ℝ)^(v0 - e')*(p : ℝ)^e':=by
      rw [← pow_add,zi (le_max_right e₀ e')]
    have hbi : (0 : ℝ)<(b i₀ : ℝ):=by exact_mod_cast hb i₀
    have v4 : (0 : ℝ)<(p : ℝ)^e':=pow_pos v1 e';have hpem_pos : (0 : ℝ)<(p : ℝ)^v0:=pow_pos v1 v0
    have ht₀_le_m' : t₀≤(m' : ℝ) / (p : ℝ)^e':=by
      rw [← hi₀,div_le_div_iff₀ (mul_pos v2 hbi) v4]
      have : (p : ℝ)^v0*((v i₀ : ℝ)*(p : ℝ)^e') ≤
          (p : ℝ)^v0*((m' : ℝ)*((p : ℝ)^e₀*(b i₀ : ℝ))):=by
        calc (p : ℝ)^v0*((v i₀ : ℝ)*(p : ℝ)^e')
            = ((p : ℝ)^(v0 - e₀)*(v i₀ : ℝ))*((p : ℝ)^e₀*(p : ℝ)^e'):=by rw [vp];ring
          _≤((p : ℝ)^(v0 - e')*((m' : ℝ)*(b i₀ : ℝ)))*((p : ℝ)^e₀*(p : ℝ)^e'):=by
              nlinarith [mul_pos v2 v4]
          _=(p : ℝ)^v0*((m' : ℝ)*((p : ℝ)^e₀*(b i₀ : ℝ))):=by rw [vO];ring
      nlinarith
    linarith
  have va : T=t₀:=le_antisymm vv₀ ht₀_le_T
  refine ⟨e₀,v,v5,v7,fun i=>va ▸ ht₀_ge i,?_,vw,?_⟩
  . obtain ⟨i,hi⟩:=ht₀_ex;exact ⟨i,hi.trans va.symm⟩
  . intro he₀
    have vx : ∃ i₀ : Fin N,¬ p ∣ v i₀:=by
      by_contra vl;push Not at vl
      let v₀:=fun i=>v i / p;have vm : v=fun i=>p*v₀ i:=by ext i;exact (ZF (vl i)).symm
      have vE₀ : xv a c (p^(e₀ - 1)) ℓ v₀:=by
        have h1:=(xz hp ha hc (Zt (e₀ - 1) p hp.pos) hℓ_ne hℓ_hom v₀).mpr;have hpe : p*p^(e₀ - 1)=p^e₀:=by rw [← pow_succ',zi he₀]
        rw [hpe,← vm] at h1;exact h1 v5
      have hv₀_lt : ∀ i,(v₀ i : ℝ) / (p : ℝ)^(e₀ - 1)<S*(b i : ℝ):=fun i=>by
        have h1:=v7 i
        have hvi : (v i : ℝ)=(p : ℝ)*(v₀ i : ℝ):=by
          have : v i=p*v₀ i:=congrFun vm i;exact_mod_cast this
        have hpe : (p : ℝ)^e₀=(p : ℝ)*(p : ℝ)^(e₀ - 1):=by
          rw [← pow_succ',zi he₀]
        rw [hvi,hpe,mul_div_mul_left _ _ v1.ne'] at h1;exact h1
      exact z0j vd (by omega : e₀ - 1<e₀) ⟨v₀,vE₀,hv₀_lt⟩
    have vI:=xD hp ha hc he₀ hℓ_ne hℓ_hom hℓ_na v5 vx
    have hsum_le : ((∑ i : Fin N,v i : ℕ) : ℝ)≤(p : ℝ)^e₀*T*(D : ℝ):=by
      rw [y5]
      calc ∑ i : Fin N,(v i : ℝ)
          ≤ ∑ i : Fin N,((p : ℝ)^e₀*T*(b i : ℝ)):=by
            refine y4 fun i _=>?_
            have hbi : (0 : ℝ)<(b i : ℝ):=by exact_mod_cast hb i
            have h1 : (v i : ℝ) / ((p : ℝ)^e₀*(b i : ℝ))≤T:=va ▸ ht₀_ge i;have h2:=(div_le_iff₀ (mul_pos v2 hbi)).mp h1;linarith
        _=(p : ℝ)^e₀*T*(D : ℝ):=by dsimp only [D];rw [← ZI,y5]
    have hgap_R : ((a : ℝ)+(c : ℝ))*(p : ℝ)^e₀≤((∑ i : Fin N,v i : ℕ) : ℝ)+((N - 2 : ℕ) : ℝ):=by
      have : (((a+c)*p^e₀ : ℕ) : ℝ)≤(((∑ i : Fin N,v i)+(N - 2) : ℕ) : ℝ):=by exact_mod_cast vI
      rw [Ys,yC,Nat.cast_pow,yC] at this;exact this
    have vH : (p : ℝ)≤(p : ℝ)^e₀:=by
      calc (p : ℝ)=(p : ℝ)^1:=(pow_one _).symm
        _≤(p : ℝ)^e₀:=pow_le_pow_right₀ (by exact_mod_cast hp.one_le) he₀
    have h1 : S - T≤((N - 2 : ℕ) : ℝ) / ((p : ℝ)^e₀*(D : ℝ)):=by
      dsimp only [S]
      have vG : (a+c : ℝ) / (D : ℝ) - T=(((a : ℝ)+(c : ℝ))*(p : ℝ)^e₀ - (p : ℝ)^e₀*T*(D : ℝ)) /
          ((p : ℝ)^e₀*(D : ℝ)):=by
        field_simp
      rw [vG];exact div_le_div_of_nonneg_right (by linarith) (mul_pos v2 v6).le
    have h2 : ((N - 2 : ℕ) : ℝ) / ((p : ℝ)^e₀*(D : ℝ))≤((N - 2 : ℕ) : ℝ) / ((p : ℝ)*(D : ℝ)) :=
      div_le_div_of_nonneg_left (y6 _) (mul_pos v1 v6)
        (mul_le_mul_of_nonneg_right vH v6.le)
    exact h1.trans h2
lemma xF {K : Type} [Field K] [IsAlgClosed K] {m : ℕ} (hm : 1≤ m) (c : K) :
    ∃ r : K,r^m=c:=by
  let q : Polynomial K:=zv^m - Zb c
  have v1 : q.degree≠0:=by
    have v0 : q.degree=(m : WithBot ℕ):=by
      dsimp only [q];rw [z1r]
      . exact YM m
      . rw [YM]
        calc (Zb c).degree≤(0 : WithBot ℕ):=z1s
          _<(m : WithBot ℕ):=by exact_mod_cast (by omega : 0< m)
    rw [v0];intro h0;have : m=0:=WithBot.coe_eq_coe.mp h0;omega
  obtain ⟨r,hr⟩:=IsAlgClosed.exists_root q v1
  refine ⟨r,?_⟩
  simp only [q,Polynomial.IsRoot.def,Yp,Yq,
    Yr,z1t] at hr
  exact sub_eq_zero.mp hr
lemma xG {K : Type} [Field K] [IsAlgClosed K] {p m : ℕ}
    (hp : p.Prime) [CharP K p] (hm : 1≤ m) (v9 : ¬ p ∣ m) :
    ∃ ζ : K,IsPrimitiveRoot ζ m:=by
  classical
  have vb : (m : K)≠0:=fun h0=>v9 ((zO K p m).mp h0)
  have v7 : Polynomial.Separable (zv^m - 1 : Polynomial K):=by
    change IsCoprime (zv^m - 1 : Polynomial K) (z1w (zv^m - 1 : Polynomial K))
    have v8 : z1w (zv^m - 1 : Polynomial K) =
        Zb (m : K)*zv^(m - 1):=by
      simp [Polynomial.derivative_sub,Polynomial.derivative_X_pow]
    rw [v8]
    refine IsCoprime.mul_right ?_ ?_
    . exact ⟨0,Zb (m : K)⁻¹,by rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ vb,map_one]⟩
    . refine IsCoprime.pow_right ?_
      refine ⟨-1,zv^(m - 1),?_⟩
      have : zv*zv^(m - 1)=(zv : Polynomial K)^m:=by
        rw [← pow_succ',zi hm]
      linear_combination this
  have v0 : (zv^m - 1 : Polynomial K).Monic :=
    z1x 1 (by omega)
  have v2 : (zv^m - 1 : Polynomial K).natDegree=m :=
    z1y
  have va : (zv^m - 1 : Polynomial K).roots.Nodup :=
    Polynomial.nodup_roots v7
  have v5 : (zv^m - 1 : Polynomial K).roots.card=m :=
    calc (zv^m - 1 : Polynomial K).roots.card
        = (zv^m - 1 : Polynomial K).natDegree :=
          (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
      _=m:=v2
  let G : Subgroup Kˣ :=
    { carrier:={ u : Kˣ | (u : K)^m=1 }
      one_mem':=by simp
      mul_mem':=fun {a b} ha hb=>by
        change (a : K)^m=1 at ha;change (b : K)^m=1 at hb;change ((a*b : Kˣ) : K)^m=1;rw [Units.val_mul,mul_pow,ha,hb,one_mul]
      inv_mem':=fun {a} ha=>by
        change (a : K)^m=1 at ha;change ((a⁻¹ : Kˣ) : K)^m=1
        rw [Units.val_inv_eq_inv_val,inv_pow,ha,inv_one] }
  have v6 : ∀ z ∈ (zv^m - 1 : Polynomial K).roots,z^m=1:=fun z hz=>by
    have h0:=(z0o v0.ne_zero).mp hz
    simp only [Polynomial.IsRoot.def,Yp,Yq,Yr,
      z0p] at h0
    exact sub_eq_zero.mp h0
  let v3 : G→(zv^m - 1 : Polynomial K).roots.toFinset:=fun u =>
    ⟨(u.val : K),by
      rw [YO,z0o v0.ne_zero,Polynomial.IsRoot.def];simp only [Yp,Yq,Yr,z0p];have hu : (u.val : K)^m=1:=u.prop
      rw [hu,sub_self]⟩
  let v1 : (zv^m - 1 : Polynomial K).roots.toFinset→G:=fun z =>
    let hz' : z.val^m=1:=v6 z.val (YO.mp z.prop);let vc : z.val≠0:=fun h0=>by rw [h0,zero_pow (by omega)] at hz';exact zero_ne_one hz'
    ⟨Units.mk0 z.val vc,hz'⟩
  let eG : G ≃ (zv^m - 1 : Polynomial K).roots.toFinset :=
    { toFun:=v3
      invFun:=v1
      left_inv:=fun u=>Subtype.ext (Units.ext rfl)
      right_inv:=fun z=>Subtype.ext rfl }
  haveI : Fintype G:=Fintype.ofEquiv _ eG.symm
  have v4 : Fintype.card G=m:=by
    rw [Fintype.card_congr eG,Fintype.card_coe,Multiset.toFinset_card_of_nodup va,v5]
  obtain ⟨u,hu⟩:=IsCyclic.exists_generator (α:=G)
  have vd : orderOf u=m:=by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu,Nat.card_eq_fintype_card,v4]
  refine ⟨(u.val : K),?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨u.prop,fun l hl=>?_⟩
  have hul : u^l=1:=by
    apply Subtype.ext;apply Units.ext;simpa [Subgroup.coe_pow] using hl
  rw [← vd];exact orderOf_dvd_of_pow_eq_one hul
lemma xH {K : Type} [Field K] {m : ℕ} (hm : 1≤ m)
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) (ρ : K) :
    (z0 (1 : Fin 2)^m - z1 (ρ^m)*z0 0^m : P2 K) =
      ∏ k : Fin m,(z0 1 - z1 (ρ*ζ^k.val)*z0 0):=by
  have v9 : (zv^m - 1 : Polynomial K) =
      ∏ k : Fin m,(zv - Zb (ζ^k.val)):=by
    let P : Polynomial K:=zv^m - 1;let Q : Polynomial K:=∏ k : Fin m,(zv - Zb (ζ^k.val));have v0 : P.Monic:=z1x 1 (by omega)
    have v3 : Q.Monic:=Polynomial.monic_prod_of_monic _ _ fun k _=>z1z _;have vd : P.natDegree=m:=z1y
    have vc : Q.natDegree=m:=by
      dsimp only [Q];rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _=>z1z _)]
      simp only [Polynomial.natDegree_X_sub_C,yk,ys,Fintype.card_fin,
        smul_eq_mul,mul_one]
    have v6 : Q ∣ P:=by
      dsimp only [Q]
      refine Finset.prod_dvd_of_coprime ?_ ?_
      . intro i _ j _ hij
        refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
        apply IsUnit.mk0;intro h0;have heq : ζ^i.val=ζ^j.val:=sub_eq_zero.mp h0
        exact hij (Z3 (hζ.injOn_pow
          (YP.mpr (zV.mpr i.isLt))
          (YP.mpr (zV.mpr j.isLt)) heq))
      . intro k _
        rw [Polynomial.dvd_iff_isRoot]
        simp only [P,Polynomial.IsRoot.def,Yp,Yq,
          Yr,z0p]
        rw [← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow,sub_self]
    obtain ⟨R,hR⟩:=v6;have vb : R≠0:=fun h0=>v0.ne_zero (by rw [hR,h0,mul_zero])
    have va : R.natDegree=0:=by
      have:=Polynomial.natDegree_mul v3.ne_zero vb
      rw [← hR,vd,vc] at this;omega
    have v4 : R.Monic:=by
      have hlc:=congrArg z1A hR;rw [Polynomial.leadingCoeff_mul,v0.leadingCoeff,v3.leadingCoeff,one_mul] at hlc;exact hlc.symm
    have v8 : R=1:=Polynomial.eq_one_of_monic_natDegree_zero v4 va;change P=Q;rw [hR,v8,mul_one]
  have hAB : ∀ A B : P2 K,A^m - B^m=∏ k : Fin m,(A - z1 (ζ^k.val)*B):=by
    intro A B
    by_cases hB : B=0
    . subst hB;simp [zero_pow (by omega : m≠0)]
    . let F:=FractionRing (P2 K)
      let ι : P2 K →+* F:=algebraMap (P2 K) F;have hι_inj : Zj ι:=IsFractionRing.injective (P2 K) F;apply hι_inj;have hιB : ι B≠0:=fun h0=>hB (hι_inj (by rw [h0,map_zero]))
      let t : F:=ι A / ι B;have v2:=congrArg (YQ (ι.comp z1) t) v9
      simp only [z1B,z1C,Polynomial.eval₂_one,
        z1D,z1E,YR,Yj] at v2
      have v1:=congrArg (fun x=>x*ι B^m) v2
      have v5 : (t^m - 1)*ι B^m=ι (A^m - B^m):=by
        dsimp only [t];rw [div_pow,sub_mul,div_mul_cancel₀ _ (pow_ne_zero m hιB),one_mul,map_sub,map_pow,map_pow]
      have v7 : (∏ k : Fin m,(t - ι (z1 (ζ^k.val))))*ι B^m =
          ι (∏ k : Fin m,(A - z1 (ζ^k.val)*B)):=by
        rw [map_prod];have hBm : ι B^m=∏ _k : Fin m,ι B:=by simp
        rw [hBm,← Yk]
        refine zX rfl fun k _=>?_
        dsimp only [t];rw [sub_mul,div_mul_cancel₀ _ hιB,map_sub,map_mul]
      rw [v5,v7] at v1;exact v1
  have h1:=hAB (z0 1) (z1 ρ*z0 0);rw [mul_pow,← map_pow] at h1;rw [h1]
  refine zX rfl fun k _=>?_
  rw [map_mul];ring
lemma xI {K : Type} [Field K] {r m : ℕ} (hm : 1≤ m)
    (θ : Fin r→K) (e_bin : Fin r→ℕ) (vX vY : ℕ) (d : Fin 2 →₀ ℕ)
    (v5 : z4 d (z0 0^vX*z0 1^vY *
      ∏ i : Fin r,(z0 1^m - z1 (θ i)*z0 0^m)^e_bin i)≠0) :
    d 0 % m=vX % m∧d 1 % m=vY % m:=by
  have v3 : ∀ (P : P2 K) (a₀ b₀ : ℕ),
      (∀ e : Fin 2 →₀ ℕ,z4 e P≠0→e 0 % m=a₀ % m∧e 1 % m=b₀ % m) →
      ∀ (c : K) (e : Fin 2 →₀ ℕ),
        z4 e (P*(z0 1^m - z1 c*z0 0^m))≠0 →
        e 0 % m=a₀ % m∧e 1 % m=b₀ % m:=by
    intro P a₀ b₀ hP c e he;rw [zG] at he;obtain ⟨pq,hpq,hne⟩:=z1h he;have h1:=hP pq.1 (left_ne_zero_of_mul hne)
    have h2 : pq.2 0 % m=0∧pq.2 1 % m=0:=by
      have v0:=right_ne_zero_of_mul hne;rw [yJ,Zl] at v0
      by_cases hz : z4 pq.2 (z0 (1 : Fin 2)^m : P2 K)≠0
      . rw [z0,zk,zj] at hz
        split_ifs at hz with h
        . rw [← h];simp
        . exact absurd rfl hz
      . push Not at hz
        rw [hz,zero_sub,neg_ne_zero] at v0;have hz0:=right_ne_zero_of_mul v0;rw [z0,zk,zj] at hz0
        split_ifs at hz0 with h
        . rw [← h];simp
        . exact absurd rfl hz0
    have v1:=HasAntidiagonal.mem_antidiagonal.mp hpq;have he0 : e 0=pq.1 0+pq.2 0:=by have:=congrArg (fun f=>f 0) v1;simpa using this.symm
    have he1 : e 1=pq.1 1+pq.2 1:=by have:=congrArg (fun f=>f 1) v1;simpa using this.symm
    rw [he0,he1]
    exact ⟨by rw [Nat.add_mod,h1.1,h2.1,add_zero,yO],
           by rw [Nat.add_mod,h1.2,h2.2,add_zero,yO]⟩
  have v4 : ∀ (P : P2 K) (a₀ b₀ : ℕ),
      (∀ e : Fin 2 →₀ ℕ,z4 e P≠0→e 0 % m=a₀ % m∧e 1 % m=b₀ % m) →
      ∀ (c : K) (k : ℕ) (e : Fin 2 →₀ ℕ),
        z4 e (P*(z0 1^m - z1 c*z0 0^m)^k)≠0 →
        e 0 % m=a₀ % m∧e 1 % m=b₀ % m:=by
    intro P a₀ b₀ hP c k
    induction k with
    | zero=>intro e he;simp at he;exact hP e he
    | succ k ih =>
      intro e he;rw [pow_succ,← mul_assoc] at he;exact v3 _ a₀ b₀ ih c e he
  have v6 : ∀ (s : Finset (Fin r)) (e : Fin 2 →₀ ℕ),
      z4 e (z0 0^vX*z0 1^vY *
        ∏ i ∈ s,(z0 1^m - z1 (θ i)*z0 0^m)^e_bin i)≠0 →
      e 0 % m=vX % m∧e 1 % m=vY % m:=by
    intro s
    induction s using ZZ with
    | empty =>
      intro e he;simp only [YS,mul_one] at he
      have v2 : (z0 (0 : Fin 2)^vX*z0 1^vY : P2 K) =
          z6 (q0 vX vY) 1:=by
        rw [z0,z0,zk,zk,
          zK,one_pow,one_pow,one_mul]
        apply congrArg (fun x=>z6 x (1 : K))
        ext k;fin_cases k <;> simp [q0]
      rw [v2,zj] at he
      split_ifs at he with h
      . rw [← h];simp
      . exact absurd rfl he
    | insert i s hi ih =>
      intro e he;rw [y0 hi] at he;exact v4 _ vX vY ih (θ i) (e_bin i) e (by convert he using 2;ring)
  exact v6 Finset.univ d v5
lemma xJ (g : ℕ→ℕ) (r m : ℕ) :
    ∑ t ∈ zT (r*m),g t=∑ i ∈ zT r,∑ j ∈ zT m,g (i*m+j):=by
  induction r with
  | zero=>simp
  | succ r' ih=>rw [yL,z0q,Finset.sum_range_succ,ih]
lemma xK {M : Type*} [CommMonoid M] (g : ℕ→M) (r m : ℕ) :
    ∏ t ∈ zT (r*m),g t=∏ i ∈ zT r,∏ j ∈ zT m,g (i*m+j):=by
  induction r with
  | zero=>simp
  | succ r' ih=>rw [yL,Yt,Finset.prod_range_succ,ih]
lemma xL {K : Type} [Field K] (c : K) :
    (z0 (1 : Fin 2) - z1 c*z0 0 : P2 K).IsHomogeneous 1:=by
  have h1 : (z1 c*z0 (0 : Fin 2) : P2 K).IsHomogeneous 1:=by
    simpa using (ye (Fin 2) c).mul (zx K 0)
  exact (zx K 1).sub h1
set_option maxHeartbeats 2000000 in
theorem xM {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {a c c' k r α β : ℕ} (ha : 1≤a) (hc' : 1≤c') (vo : c=c'*p^k)
    (hpa : ¬ p ∣ a) (vN : ¬ p ∣ c') (hr : 1≤r)
    (η : Fin r→K) (hη_ne : ∀ i,η i≠0) (hη_inj : Zj η)
    (d : Fin r→ℕ) (hd : ∀ i,1≤d i)
    (hTS : U1 p
      (((z0 0^α*z0 1^β *
        ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i : P2 K) : S2 K)) <
      (a+c : ℝ) / (a*α+c*β+a*c*∑ i : Fin r,d i : ℕ)) :
    let g : P2 K:=z0 0^α*z0 1^β *
      ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i
    let D : ℕ:=a*α+c*β+a*c*∑ i : Fin r,d i;let S : ℝ:=(a+c : ℝ) / D;let T : ℝ:=U1 p (g : S2 K);let N : ℕ:=a*c'*r+(if α=0 then 0 else 1)+(if β=0 then 0 else 1)
    S - T≤((N - 2 : ℕ) : ℝ) / ((p : ℝ)*(D : ℝ)) ∨
    (∃ (vX vY : ℕ) (v5 : Fin r→ℕ),
      a ∣ vX∧c' ∣ vY ∧
      (α=0→vX=0)∧(0<α→(vX : ℝ)<S*(a*α : ℝ)) ∧
      (β=0→vY=0)∧(0<β→(vY : ℝ)<S*(c*β : ℝ)) ∧
      (∀ i,(v5 i : ℝ)<S*((p^k*d i : ℕ) : ℝ)) ∧
      (0<β→(vY : ℝ)≤T*(c*β : ℝ)) ∧
      (∀ i,(v5 i : ℝ)≤T*((p^k*d i : ℕ) : ℝ)) ∧
      (vX=0→c≤vY+a*c'*∑ i : Fin r,v5 i)):=by
  intro g D S T N;have hc : 1≤c:=by rw [vo];exact Z2 hc' (pow_pos hp.pos k)
  have v2 : 1≤a*c':=Z2 ha hc';have vE : ¬ p ∣ a*c':=fun h=>(hp.dvd_mul.mp h).elim hpa vN;obtain ⟨ζ,hζ⟩:=xG (K:=K) hp v2 vE;have hζ_ne : ζ≠0:=hζ.ne_zero (by omega)
  have hθ_ex : ∀ i : Fin r,∃ θ : K,θ^p^k=η i:=fun i =>
    xF (Zt k p hp.pos) (η i)
  choose θ hθ using hθ_ex
  have hρ_ex : ∀ i : Fin r,∃ ρ : K,ρ^(a*c')=θ i:=fun i =>
    xF v2 (θ i)
  choose ρ hρ using hρ_ex
  have hθ_ne : ∀ i,θ i≠0:=fun i h0=>hη_ne i (by rw [← hθ i,h0,zero_pow (pow_pos hp.pos k).ne'])
  have hρ_ne : ∀ i,ρ i≠0:=fun i h0=>hθ_ne i (by rw [← hρ i,h0,zero_pow (by omega : a*c'≠0)])
  haveI : CharP (P2 K) p:=charP_of_injective_ringHom (yf (Fin 2) K) p
  let m:=a*c';let v0:=r*m;let nX:=if α=0 then 0 else 1;let nY:=if β=0 then 0 else 1;have v1 : N=v0+nX+nY:=by dsimp only [N,v0,m,nX,nY];ring
  let ℓ : Fin N→P2 K:=fun idx =>
    if h1 : idx.val<v0 then
      let i : Fin r:=⟨idx.val / m,Zg (by dsimp only [v0] at h1;rwa [mul_comm] at h1)⟩
      let j : ℕ:=idx.val % m
      z0 1 - z1 (ρ i*ζ^j)*z0 0
    else if idx.val<v0+nX then z0 0
    else z0 1
  let b : Fin N→ℕ:=fun idx =>
    if h1 : idx.val<v0 then
      let i : Fin r:=⟨idx.val / m,Zg (by dsimp only [v0] at h1;rwa [mul_comm] at h1)⟩
      p^k*d i
    else if idx.val<v0+nX then a*α
    else c*β
  have V9 : 1≤N:=by
    have : 1≤a*c'*r:=Z2 v2 hr;dsimp only [N];omega
  have hℓ_hom : ∀ idx : Fin N,(ℓ idx).IsHomogeneous 1:=fun idx=>by
    dsimp only [ℓ]
    split_ifs
    . exact xL _
    . exact zx K 0
    . exact zx K 1
  have hℓ_ne : ∀ idx : Fin N,ℓ idx≠0:=fun idx=>by
    dsimp only [ℓ]
    split_ifs
    . intro h0;have:=congrArg (zg ![0,1]) h0;simp at this
    . exact zH (0 : Fin 2)
    . exact zH (1 : Fin 2)
  have vL : ∀ idx : Fin N,1≤b idx:=fun idx=>by
    dsimp only [b]
    split_ifs with h1 h2
    . exact Z2 (pow_pos hp.pos k) (hd _)
    . have hα : α≠0:=by intro h0;simp [nX,h0] at h2;omega
      exact Z2 ha (Zf hα)
    . have hβ : β≠0:=by intro h0;simp [nY,h0] at v1;have:=idx.isLt;omega
      exact Z2 hc (Zf hβ)
  have hℓ_na : ∀ idx₁ idx₂ : Fin N,idx₁≠idx₂→¬ Associated (ℓ idx₁) (ℓ idx₂):=by
    intro idx₁ idx₂ hne ⟨u,hu⟩
    have v7 : ∀ x y : K,zg ![x,y] (ℓ idx₁)=0→zg ![x,y] (ℓ idx₂)=0:=by
      intro x y h0;have h1:=congrArg (zg ![x,y]) hu;rw [map_mul,h0,zero_mul] at h1;exact h1.symm
    dsimp only [ℓ] at v7
    by_cases h1 : idx₁.val<v0
    . by_cases h2 : idx₂.val<v0
      . simp only [dif_pos h1,dif_pos h2] at v7
        let i₁ : Fin r:=⟨idx₁.val / m,Zg (by dsimp only [v0] at h1;rwa [mul_comm] at h1)⟩
        let i₂ : Fin r:=⟨idx₂.val / m,Zg (by dsimp only [v0] at h2;rwa [mul_comm] at h2)⟩
        let j₁:=idx₁.val % m;let j₂:=idx₂.val % m;have hev:=v7 1 (ρ i₁*ζ^j₁) (by simp [i₁,j₁])
        simp only [map_sub,map_mul,Z1,ZD,
          zn,zs,mul_one] at hev
        have vw : ρ i₁*ζ^j₁=ρ i₂*ζ^j₂:=sub_eq_zero.mp hev
        have vT : θ i₁=θ i₂:=by
          have hpm:=congrArg (fun x : K=>x^m) vw
          rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm j₁ m,mul_comm j₂ m,
              pow_mul ζ m j₁,pow_mul ζ m j₂,hζ.pow_eq_one,one_pow,one_pow,mul_one,mul_one,hρ i₁,hρ i₂] at hpm
          exact hpm
        have vb : i₁=i₂:=hη_inj (by rw [← hθ i₁,← hθ i₂,vT])
        have hζ_eq : ζ^j₁=ζ^j₂:=mul_left_cancel₀ (hρ_ne i₁) (vb ▸ vw);have vz : j₁=j₂:=hζ.injOn_pow
          (YP.mpr (zV.mpr (zW _ v2)))
          (YP.mpr (zV.mpr (zW _ v2))) hζ_eq
        apply hne;apply Z3;have v4 : idx₁.val / m=idx₂.val / m:=congrArg Fin.val vb;have hd1:=Zq idx₁.val m;have hd2:=Zq idx₂.val m;dsimp only [j₁,j₂] at vz;rw [v4,vz] at hd1;omega
      . simp only [dif_pos h1,dif_neg h2] at v7
        let i₁ : Fin r:=⟨idx₁.val / m,Zg (by dsimp only [v0] at h1;rwa [mul_comm] at h1)⟩
        split_ifs at v7
        . have:=v7 1 (ρ i₁*ζ^(idx₁.val % m)) (by simp [i₁])
          simp at this
        . have:=v7 1 (ρ i₁*ζ^(idx₁.val % m)) (by simp [i₁])
          simp only [Z1,zs,zn] at this;exact mul_ne_zero (hρ_ne i₁) (pow_ne_zero _ hζ_ne) this
    . by_cases h2 : idx₂.val<v0
      . simp only [dif_neg h1,dif_pos h2] at v7
        split_ifs at v7
        . have:=v7 0 1 (by simp)
          simp at this
        . have:=v7 1 0 (by simp)
          simp only [map_sub,map_mul,Z1,ZD,
            zn,zs,zero_sub,neg_eq_zero,mul_one] at this
          exact mul_ne_zero (hρ_ne _) (pow_ne_zero _ hζ_ne) this
      . simp only [dif_neg h1,dif_neg h2] at v7
        by_cases h1x : idx₁.val<v0+nX
        . by_cases h2x : idx₂.val<v0+nX
          . apply hne;apply Z3;dsimp only [nX] at h1x h2x;split_ifs at h1x h2x <;> omega
          . simp only [if_pos h1x,if_neg h2x] at v7
            have:=v7 0 1 (by simp);simp at this
        . by_cases h2x : idx₂.val<v0+nX
          . simp only [if_neg h1x,if_pos h2x] at v7
            have:=v7 1 0 (by simp);simp at this
          . apply hne;apply Z3;have:=idx₁.isLt;have:=idx₂.isLt
            dsimp only [nY] at v1;split_ifs at v1 <;> omega
  have vj : ∑ idx : Fin N,b idx=D:=by
    let e_idx : Fin N ≃ Fin v0 ⊕ Fin (nX+nY) :=
      (finCongr (by rw [v1,add_assoc])).trans finSumFinEquiv.symm
    have vt : ∀ (f : Fin N→ℕ),∑ idx : Fin N,f idx =
        (∑ i : Fin r,∑ j : Fin m,f ⟨i.val*m+j.val,by
            have:=i.isLt;have:=j.isLt
            have : i.val*m+j.val<r*m:=by
              calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                _=(i.val+1)*m:=by ring
                _≤r*m:=zD m i.isLt
            omega⟩) +
        (if hα : α=0 then 0 else f ⟨v0,by dsimp only [nX] at v1;rw [if_neg hα] at v1;omega⟩) +
        (if hβ : β=0 then 0 else f ⟨v0+nX,by dsimp only [nY] at v1;rw [if_neg hβ] at v1;omega⟩):=by
      intro f;let v3 : ℕ→ℕ:=fun t=>if ht : t<N then f ⟨t,ht⟩ else 0
      have hfg : ∑ idx : Fin N,f idx=∑ t ∈ zT N,v3 t:=by
        rw [← z0r v3]
        refine zp rfl fun idx _=>by simp [v3,idx.isLt]
      rw [hfg]
      conv_lhs=>rw [v1]
      rw [z0q,z0q]
      congr 1
      . congr 1
        . rw [xJ v3 r m,← z0r]
          refine zp rfl fun i _=>?_
          rw [← z0r]
          refine zp rfl fun j _=>?_
          have hlt : i.val*m+j.val<N:=by
            have : i.val*m+j.val<r*m:=by
              calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                _=(i.val+1)*m:=by ring
                _≤r*m:=zD m i.isLt
            omega
          simp [v3,hlt]
        . dsimp only [nX];split_ifs with hα
          . simp
          . simp only [z1G,add_zero,v3]
            rw [dif_pos (by dsimp only [nX] at v1;rw [if_neg hα] at v1;omega)]
      . dsimp only [nY];split_ifs with hβ
        . simp
        . simp only [z1G,add_zero,v3]
          rw [dif_pos (by dsimp only [nY] at v1;rw [if_neg hβ] at v1;omega)]
    rw [vt b]
    have vl : ∑ i : Fin r,∑ j : Fin m,b ⟨i.val*m+j.val,by
        have : i.val*m+j.val<r*m:=by
          calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
            _=(i.val+1)*m:=by ring
            _≤r*m:=zD m i.isLt
        omega⟩=a*c*∑ i : Fin r,d i:=by
      have va : ∀ (i : Fin r) (j : Fin m),
          b ⟨i.val*m+j.val,by
            have : i.val*m+j.val<r*m:=by
              calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                _=(i.val+1)*m:=by ring
                _≤r*m:=zD m i.isLt
            omega⟩=p^k*d i:=fun i j=>by
        have hlt : i.val*m+j.val<v0:=by
          calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
            _=(i.val+1)*m:=by ring
            _≤r*m:=zD m i.isLt
        dsimp only [b];rw [dif_pos hlt]
        have v4 : (i.val*m+j.val) / m=i.val:=by
          rw [mul_comm,zA v2,zB j.isLt,add_zero]
        congr 2;exact Z3 v4
      simp_rw [va,yk,ys,Fintype.card_fin,smul_eq_mul];rw [← ZI,← ZI,← mul_assoc];have hmc : m*p^k=a*c:=by dsimp only [m];rw [vo];ring
      rw [hmc]
    rw [vl]
    have hX : (if hα : α=0 then 0 else b ⟨v0,by
        dsimp only [nX] at v1;rw [if_neg hα] at v1;omega⟩)=a*α:=by
      split_ifs with hα
      . rw [hα,mul_zero]
      . dsimp only [b];rw [dif_neg (lt_irrefl _),if_pos (by dsimp only [nX];rw [if_neg hα];omega)]
    have hY : (if hβ : β=0 then 0 else b ⟨v0+nX,by
        dsimp only [nY] at v1;rw [if_neg hβ] at v1;omega⟩)=c*β:=by
      split_ifs with hβ
      . rw [hβ,mul_zero]
      . dsimp only [b];rw [dif_neg (by omega),if_neg (lt_irrefl _)]
    rw [hX,hY];dsimp only [D];ring
  have Vg : QK a c g=xk ℓ b:=by
    have vu : ∀ (f : Fin N→P2 K),∏ idx : Fin N,f idx =
        (∏ i : Fin r,∏ j : Fin m,f ⟨i.val*m+j.val,by
            have : i.val*m+j.val<r*m:=by
              calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                _=(i.val+1)*m:=by ring
                _≤r*m:=zD m i.isLt
            omega⟩) *
        (if hα : α=0 then 1 else f ⟨v0,by dsimp only [nX] at v1;rw [if_neg hα] at v1;omega⟩) *
        (if hβ : β=0 then 1 else f ⟨v0+nX,by dsimp only [nY] at v1;rw [if_neg hβ] at v1;omega⟩):=by
      intro f;let v3 : ℕ→P2 K:=fun t=>if ht : t<N then f ⟨t,ht⟩ else 1
      have hfg : ∏ idx : Fin N,f idx=∏ t ∈ zT N,v3 t:=by
        rw [← Y3 v3]
        refine zX rfl fun idx _=>by simp [v3,idx.isLt]
      rw [hfg]
      conv_lhs=>rw [v1]
      rw [Yt,Yt]
      congr 1
      . congr 1
        . rw [xK v3 r m,← Y3]
          refine zX rfl fun i _=>?_
          rw [← Y3]
          refine zX rfl fun j _=>?_
          have hlt : i.val*m+j.val<N:=by
            have : i.val*m+j.val<r*m:=by
              calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                _=(i.val+1)*m:=by ring
                _≤r*m:=zD m i.isLt
            omega
          simp [v3,hlt]
        . dsimp only [nX];split_ifs with hα
          . simp
          . simp only [YT,add_zero,v3]
            rw [dif_pos (by dsimp only [nX] at v1;rw [if_neg hα] at v1;omega)]
      . dsimp only [nY];split_ifs with hβ
        . simp
        . simp only [YT,add_zero,v3]
          rw [dif_pos (by dsimp only [nY] at v1;rw [if_neg hβ] at v1;omega)]
    unfold xk;rw [vu (fun idx=>ℓ idx^b idx)]
    have vZ : ∏ i : Fin r,∏ j : Fin m,
        (ℓ ⟨i.val*m+j.val,by
            have : i.val*m+j.val<r*m:=by
              calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                _=(i.val+1)*m:=by ring
                _≤r*m:=zD m i.isLt
            omega⟩^b ⟨i.val*m+j.val,by
            have : i.val*m+j.val<r*m:=by
              calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                _=(i.val+1)*m:=by ring
                _≤r*m:=zD m i.isLt
            omega⟩) =
        ∏ i : Fin r,(z0 1^(a*c) - z1 (η i)*z0 0^(a*c))^d i:=by
      refine zX rfl fun i _=>?_
      have va : ∀ j : Fin m,
          ℓ ⟨i.val*m+j.val,by
            have : i.val*m+j.val<r*m:=by
              calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                _=(i.val+1)*m:=by ring
                _≤r*m:=zD m i.isLt
            omega⟩^b ⟨i.val*m+j.val,by
            have : i.val*m+j.val<r*m:=by
              calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                _=(i.val+1)*m:=by ring
                _≤r*m:=zD m i.isLt
            omega⟩ =
          (z0 1 - z1 (ρ i*ζ^j.val)*z0 0)^(p^k*d i):=fun j=>by
        have hlt : i.val*m+j.val<v0:=by
          calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
            _=(i.val+1)*m:=by ring
            _≤r*m:=zD m i.isLt
        have v4 : (i.val*m+j.val) / m=i.val:=by
          rw [mul_comm,zA v2,zB j.isLt,add_zero]
        have v6 : (i.val*m+j.val) % m=j.val:=by
          rw [mul_comm,ZL,y2 j.isLt]
        dsimp only [ℓ,b];rw [dif_pos hlt,dif_pos hlt];have vb : (⟨(i.val*m+j.val) / m,Zg (by rw [mul_comm m r];exact hlt)⟩ : Fin r)=i:=Z3 v4
        rw [vb,v6]
      simp_rw [va];rw [z0k,← xH v2 hζ (ρ i),hρ i,pow_mul]
      have Ve : (z0 (1 : Fin 2)^m - z1 (θ i)*z0 0^m : P2 K)^p^k =
          z0 1^(a*c) - z1 (η i)*z0 0^(a*c):=by
        haveI : Fact (Nat.Prime p):=⟨hp⟩
        have V8 : ∀ (A B : P2 K) (t : ℕ),(A - B)^p^t=A^p^t - B^p^t:=fun A B t=>by
          induction t with
          | zero=>simp
          | succ t ih=>rw [pow_succ,pow_mul,ih,sub_pow_char,← pow_mul,← pow_mul]
        rw [V8,mul_pow,← pow_mul,← pow_mul,← map_pow,hθ i];have : m*p^k=a*c:=by dsimp only [m];rw [vo];ring
        rw [this]
      rw [Ve]
    have Vh : (if hα : α=0 then (1 : P2 K) else ℓ ⟨v0,by
        dsimp only [nX] at v1;rw [if_neg hα] at v1;omega⟩^b ⟨v0,by
        dsimp only [nX] at v1;rw [if_neg hα] at v1;omega⟩)=z0 0^(a*α):=by
      split_ifs with hα
      . rw [hα,mul_zero,pow_zero]
      . dsimp only [ℓ,b];rw [dif_neg (lt_irrefl _),dif_neg (lt_irrefl _),
          if_pos (by dsimp only [nX];rw [if_neg hα];omega),
          if_pos (by dsimp only [nX];rw [if_neg hα];omega)]
    have vU : (if hβ : β=0 then (1 : P2 K) else ℓ ⟨v0+nX,by
        dsimp only [nY] at v1;rw [if_neg hβ] at v1;omega⟩^b ⟨v0+nX,by
        dsimp only [nY] at v1;rw [if_neg hβ] at v1;omega⟩)=z0 1^(c*β):=by
      split_ifs with hβ
      . rw [hβ,mul_zero,pow_zero]
      . dsimp only [ℓ,b];rw [dif_neg (by omega),dif_neg (by omega),if_neg (lt_irrefl _),if_neg (lt_irrefl _)]
    rw [vZ,Vh,vU];dsimp only [g]
    simp only [map_mul,map_pow,map_prod,map_sub,QK,ZV,
      ZW,Zc,zn,zs,← pow_mul]
    have hac : c*a=a*c:=mul_comm c a;simp_rw [hac];ring
  have vx : ∀ (q M : ℕ),QQ (a*q) (c*q) (xk ℓ b^M) ↔
      ((g : S2 K)^M) ∈ U0 q:=fun q M=>by
    rw [← yh,← QR,← Vg,← map_pow]
    constructor
    . intro h d h0 h1
      have hz:=h (q0 (a*d 0) (c*d 1))
        (by simp;exact yi h0 (by omega))
        (by simp;exact yi h1 (by omega))
      rw [QL (by omega) (by omega),if_pos (by simp [dvd_mul_right])] at hz
      simp only [mkExp_zero,mkExp_one,zN _ (by omega : 0<a),
        zN _ (by omega : 0<c),← q1] at hz
      exact hz
    . intro h e h0 h1
      rw [QL (by omega) (by omega)]
      split_ifs with v4
      . refine h (q0 (e 0 / a) (e 1 / c)) ?_ ?_
        . simp only [mkExp_zero];exact Zg h0
        . simp only [mkExp_one];exact Zg h1
      . rfl
  have vA : (g : S2 K) ∈ U0 1:=by
    have vD : 1≤D:=by
      have V0 : 1≤∑ i : Fin r,d i :=
        (hd ⟨0,hr⟩).trans (ZH (fun _ _=>Z4 _) (zo _))
      have vH : 1≤a*c:=Z2 ha hc;have hprod1 : 1≤a*c*∑ i : Fin r,d i:=Z2 vH V0;dsimp only [D];omega
    have hgh : Qy a c D g:=by
      dsimp only [g,D];have h1:=QG (QE (K:=K) a c) α;have h2:=QG (QF (K:=K) a c) β;rw [mul_comm α a] at h1;rw [mul_comm β c] at h2
      refine QC (QC h1 h2) ?_
      have vF : ∀ s : Finset (Fin r),
          Qy a c (a*c*∑ i ∈ s,d i)
            (∏ i ∈ s,(z0 1^a - z1 (η i)*z0 0^c)^d i):=by
        intro s
        induction s using ZZ with
        | empty=>simpa using QD a c (1 : K)
        | insert i s hi ih =>
          rw [y0 hi,y9 hi,mul_add]
          refine QC ?_ ih
          have vl : Qy a c (a*c) (z0 1^a - z1 (η i)*z0 0^c):=by
            refine QB ?_ ?_
            . exact QG (QF (K:=K) a c) a
            . have h':=QC (QD a c (η i)) (QG (QE (K:=K) a c) c)
              simpa [mul_comm] using h'
          have hp':=QG vl (d i);rwa [mul_comm (d i) (a*c)] at hp'
      exact vF Finset.univ
    exact x8 vD hgh
  have vO : ∀ e M : ℕ,QQ (a*p^e) (c*p^e) (xk ℓ b^M) →
      T≤(M : ℝ) / (p : ℝ)^e:=fun e M hm =>
    ql hp vA ((vx (p^e) M).mp hm)
  have Vb : ∀ t : ℝ,T<t→∃ e M : ℕ,
      QQ (a*p^e) (c*p^e) (xk ℓ b^M)∧(M : ℝ) / (p : ℝ)^e<t:=by
    intro t ht;have V1 : 0<t - T:=by linarith
    obtain ⟨e,he⟩:=exists_pow_lt_of_lt_one V1 (by
      rw [inv_lt_one_iff₀];exact Or.inr (by exact_mod_cast hp.one_lt) : ((p : ℝ)⁻¹)<1)
    refine ⟨e,nu p (g : S2 K) e+1,(vx (p^e) _).mpr (qg hp vA e),?_⟩
    have hle:=nu_div_le_fPureThreshold hp.two_le (g : S2 K) e;have hpe : (0 : ℝ)<(p : ℝ)^e:=pow_pos (by exact_mod_cast hp.pos) e
    have hinv : 1 / (p : ℝ)^e<t - T:=by rwa [inv_pow,← one_div] at he
    have vt : ((nu p (g : S2 K) e+1 : ℕ) : ℝ) / (p : ℝ)^e =
        (nu p (g : S2 K) e : ℝ) / (p : ℝ)^e+1 / (p : ℝ)^e:=by push_cast;ring
    rw [vt];linarith
  obtain ⟨e₀,v,vc,vm,vs,_,vM,Vf⟩ :=
    xE hp ha hc V9 hℓ_ne hℓ_hom hℓ_na vL vO Vb (vj.symm ▸ hTS)
  by_cases he₀ : 1≤e₀
  . left;dsimp only [S];rw [← vj];exact Vf he₀
  . right
    have he₀0 : e₀=0:=by omega
    subst he₀0;simp only [xv,pow_zero,mul_one,div_one,one_mul] at vc vm vs;let σ : P2 K →ₐ[K] P2 K:=zC ![z0 0,z1 ζ*z0 1]
    have vyσ : ∀ (F : P2 K) (e : Fin 2 →₀ ℕ),
        z4 e (σ F)=ζ^(e 1)*z4 e F:=fun F e=>by
      have V3 : F=∑ d ∈ F.support,z6 d (z4 d F):=by ext d;simp
      conv_lhs=>rw [V3,map_sum]
      rw [Z0]
      have va : ∀ d : Fin 2 →₀ ℕ,
          σ (z6 d (z4 d F)) =
            z6 d (ζ^(d 1)*z4 d F):=fun d=>by
        simp only [σ,Zr,Zw _ _ (fun _=>pow_zero _),
          zL,zn,zs,Zc,
          mul_pow,← map_pow]
        rw [z0,z0,zk,zk,
            one_pow,one_pow]
        have h1 : z1 (z4 d F) *
            ((z6 (d 0 • z9 (0 : Fin 2) 1)) 1 *
             (z1 (ζ^d 1)*(z6 (d 1 • z9 (1 : Fin 2) 1)) 1)) =
            z1 (ζ^d 1*z4 d F) *
            ((z6 (d 0 • z9 (0 : Fin 2) 1)) 1 *
             (z6 (d 1 • z9 (1 : Fin 2) 1)) 1):=by
          rw [map_mul];ring
        rw [h1,zK,Zd,mul_one,mul_one];apply congrArg (fun x=>z6 x (ζ^d 1*z4 d F));rw [q1 d];ext s;fin_cases s <;> simp [q0]
      simp_rw [va,zj]
      by_cases vg : e ∈ F.support
      . rw [zz e]
        . rw [if_pos rfl]
        . intro d _ hne;rw [if_neg hne]
        . intro h;exact absurd vg h
      . rw [Zp.mp vg,mul_zero]
        refine zl fun d hd=>?_
        rw [if_neg (fun (h : d=e)=>vg (h ▸ hd))]
    have hσ_mon : ∀ (F : P2 K),QQ a c (σ F) ↔ QQ a c F:=fun F=>by
      constructor
      . intro h e h0 h1
        have hz:=h e h0 h1;rw [vyσ] at hz;exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hζ_ne)
      . intro h e h0 h1;rw [vyσ,h e h0 h1,mul_zero]
    let π_fun : Fin N→Fin N:=fun idx =>
      if h1 : idx.val<v0 then
        ⟨(idx.val / m)*m+(idx.val % m+1) % m,by
          have hi : idx.val / m<r:=Zg (by dsimp only [v0] at h1;rwa [mul_comm] at h1)
          have hj : (idx.val % m+1) % m< m:=zW _ v2
          have : (idx.val / m)*m+(idx.val % m+1) % m<r*m:=by
            calc (idx.val / m)*m+(idx.val % m+1) % m<(idx.val / m)*m+m:=zI hj _
              _=(idx.val / m+1)*m:=by ring
              _≤r*m:=zD m hi
          omega⟩
      else idx
    let π_inv : Fin N→Fin N:=fun idx =>
      if h1 : idx.val<v0 then
        ⟨(idx.val / m)*m+(idx.val % m+(m - 1)) % m,by
          have hi : idx.val / m<r:=Zg (by dsimp only [v0] at h1;rwa [mul_comm] at h1)
          have hj : (idx.val % m+(m - 1)) % m< m:=zW _ v2
          have : (idx.val / m)*m+(idx.val % m+(m - 1)) % m<r*m:=by
            calc (idx.val / m)*m+(idx.val % m+(m - 1)) % m<(idx.val / m)*m+m:=zI hj _
              _=(idx.val / m+1)*m:=by ring
              _≤r*m:=zD m hi
          omega⟩
      else idx
    have hπ_lr : Function.LeftInverse π_inv π_fun:=fun idx=>by
      apply Z3;dsimp only [π_fun,π_inv]
      by_cases h1 : idx.val<v0
      . have h1' : (idx.val / m)*m+(idx.val % m+1) % m<v0:=by
          have hi : idx.val / m<r:=Zg (by dsimp only [v0] at h1;rwa [mul_comm] at h1)
          have hj : (idx.val % m+1) % m< m:=zW _ v2
          calc (idx.val / m)*m+(idx.val % m+1) % m<(idx.val / m)*m+m:=zI hj _
            _=(idx.val / m+1)*m:=by ring
            _≤r*m:=zD m hi
        rw [dif_pos h1,dif_pos h1'];dsimp only
        have v4 : ((idx.val / m)*m+(idx.val % m+1) % m) / m=idx.val / m:=by
          rw [mul_comm,zA v2,zB (zW _ v2),add_zero]
        have v6 : ((idx.val / m)*m+(idx.val % m+1) % m) % m=(idx.val % m+1) % m:=by
          rw [mul_comm,ZL,yO]
        rw [v4,v6,Nat.mod_add_mod,add_assoc,YL v2,Nat.add_mod_right,
            yO,mul_comm,Zq]
      . rw [dif_neg h1,dif_neg h1]
    have hπ_rl : Function.RightInverse π_inv π_fun:=fun idx=>by
      apply Z3;dsimp only [π_fun,π_inv]
      by_cases h1 : idx.val<v0
      . have h1' : (idx.val / m)*m+(idx.val % m+(m - 1)) % m<v0:=by
          have hi : idx.val / m<r:=Zg (by dsimp only [v0] at h1;rwa [mul_comm] at h1)
          have hj : (idx.val % m+(m - 1)) % m< m:=zW _ v2
          calc (idx.val / m)*m+(idx.val % m+(m - 1)) % m<(idx.val / m)*m+m:=zI hj _
            _=(idx.val / m+1)*m:=by ring
            _≤r*m:=zD m hi
        rw [dif_pos h1,dif_pos h1'];dsimp only
        have v4 : ((idx.val / m)*m+(idx.val % m+(m - 1)) % m) / m=idx.val / m:=by
          rw [mul_comm,zA v2,zB (zW _ v2),add_zero]
        have v6 : ((idx.val / m)*m+(idx.val % m+(m - 1)) % m) % m=(idx.val % m+(m - 1)) % m:=by
          rw [mul_comm,ZL,yO]
        rw [v4,v6,Nat.mod_add_mod,add_assoc,zi v2,Nat.add_mod_right,
            yO,mul_comm,Zq]
      . rw [dif_neg h1,dif_neg h1]
    let π : Fin N ≃ Fin N:=⟨π_fun,π_inv,hπ_lr,hπ_rl⟩
    have hσ_ℓ : ∀ idx : Fin N,∃ c₀ : K,c₀≠0∧σ (ℓ (π idx))=z1 c₀*ℓ idx:=fun idx=>by
      by_cases h1 : idx.val<v0
      . have h1' : (π idx).val<v0:=by
          change (π_fun idx).val<v0;dsimp only [π_fun];rw [dif_pos h1];have hi : idx.val / m<r:=Zg (by dsimp only [v0] at h1;rwa [mul_comm] at h1)
          have hj : (idx.val % m+1) % m< m:=zW _ v2
          calc (idx.val / m)*m+(idx.val % m+1) % m<(idx.val / m)*m+m:=zI hj _
            _=(idx.val / m+1)*m:=by ring
            _≤r*m:=zD m hi
        refine ⟨ζ,hζ_ne,?_⟩
        dsimp only [ℓ];rw [dif_pos h1',dif_pos h1]
        have v4 : (π idx).val / m=idx.val / m:=by
          change (π_fun idx).val / m=_;dsimp only [π_fun];rw [dif_pos h1];dsimp only;rw [mul_comm,zA v2,zB (zW _ v2),add_zero]
        have v6 : (π idx).val % m=(idx.val % m+1) % m:=by
          change (π_fun idx).val % m=_;dsimp only [π_fun];rw [dif_pos h1];dsimp only;rw [mul_comm,ZL,yO]
        have hζ_pow : ζ^((idx.val % m+1) % m)=ζ*ζ^(idx.val % m):=by
          have hq:=Zq (idx.val % m+1) m
          have vJ : ζ^(idx.val % m+1)=ζ^((idx.val % m+1) % m):=by
            conv_lhs=>rw [← hq]
            rw [pow_add,pow_mul,hζ.pow_eq_one,one_pow,one_mul]
          rw [← vJ,pow_succ']
        have vb : (⟨(π idx).val / m,Zg (by rwa [mul_comm])⟩ : Fin r) =
            ⟨idx.val / m,Zg (by rwa [mul_comm])⟩:=Z3 v4
        rw [vb,v6,hζ_pow]
        simp only [σ,map_sub,map_mul,ZV,ZW,
          Zc,zn,zs]
        ring
      . have hπ_fix : π idx=idx:=by change π_fun idx=idx;dsimp only [π_fun];exact dif_neg h1
        rw [hπ_fix];dsimp only [ℓ];rw [dif_neg h1]
        split_ifs
        . refine ⟨1,one_ne_zero,?_⟩;simp [σ]
        . refine ⟨ζ,hζ_ne,?_⟩;simp [σ]
    have hσ_linProd : ∀ w : Fin N→ℕ,∃ c₀ : K,c₀≠0∧σ (xk ℓ (w ∘ π.symm))=z1 c₀*xk ℓ w:=by
      intro w
      choose c₀ hc₀ hσeq using hσ_ℓ
      refine ⟨∏ idx : Fin N,c₀ idx^w idx,
        Y1.mpr fun idx _=>pow_ne_zero _ (hc₀ idx),?_⟩
      unfold xk;rw [map_prod,← Equiv.prod_comp π (fun idx=>σ (ℓ idx^(w ∘ π.symm) idx))];simp only [z1J,Equiv.symm_apply_apply,map_pow]
      have va : ∀ idx : Fin N,σ (ℓ (π idx))^w idx=z1 (c₀ idx^w idx)*ℓ idx^w idx:=fun idx=>by
        rw [hσeq idx,mul_pow,← map_pow]
      simp_rw [va,Yk,← map_prod]
    have hσ_mem_iff : ∀ w : Fin N→ℕ,
        QQ a c (xk ℓ (w ∘ π.symm)) ↔ QQ a c (xk ℓ w):=fun w=>by
      obtain ⟨c₀,hc₀,heq⟩:=hσ_linProd w;rw [← hσ_mon,heq]
      constructor
      . intro h e h0 h1;have hz:=h e h0 h1;rw [Zl] at hz
        exact (mul_eq_zero.mp hz).resolve_left hc₀
      . intro h e h0 h1;rw [Zl,h e h0 h1,mul_zero]
    have hv_π_crit : xv a c 1 ℓ (v ∘ π.symm):=by
      simp only [xv,mul_one]
      refine ⟨(hσ_mem_iff v).mpr vc.1,fun idx hi vg=>?_⟩
      have vS : zS (v ∘ π.symm) idx ((v ∘ π.symm) idx - 1) =
          zS v (π.symm idx) (v (π.symm idx) - 1) ∘ π.symm:=by
        ext j;simp only [z1J]
        by_cases hji : j=idx
        . subst hji;simp
        . rw [yg hji,
              yg (fun h=>hji (π.symm.injective h))];rfl
      rw [vS,hσ_mem_iff] at vg;exact vc.2 (π.symm idx) hi vg
    have hb_π : ∀ idx : Fin N,b (π.symm idx)=b idx:=fun idx=>by
      by_cases h1 : idx.val<v0
      . have h1' : (π.symm idx).val<v0:=by
          change (π_inv idx).val<v0;dsimp only [π_inv];rw [dif_pos h1];have hi : idx.val / m<r:=Zg (by dsimp only [v0] at h1;rwa [mul_comm] at h1)
          have hj : (idx.val % m+(m - 1)) % m< m:=zW _ v2
          calc (idx.val / m)*m+(idx.val % m+(m - 1)) % m<(idx.val / m)*m+m:=zI hj _
            _=(idx.val / m+1)*m:=by ring
            _≤r*m:=zD m hi
        dsimp only [b];rw [dif_pos h1',dif_pos h1]
        have v4 : (π.symm idx).val / m=idx.val / m:=by
          change (π_inv idx).val / m=_;dsimp only [π_inv];rw [dif_pos h1];dsimp only;rw [mul_comm,zA v2,zB (zW _ v2),add_zero]
        congr 2;exact Z3 v4
      . have vV : π.symm idx=idx:=by change π_inv idx=idx;dsimp only [π_inv];exact dif_neg h1
        rw [vV]
    have hv_π_eq : ∀ idx : Fin N,v idx=v (π.symm idx):=fun idx=>by
      have h1:=vM 0 (v ∘ π.symm) (by simpa using hv_π_crit)
        (fun j=>by simpa [hb_π j] using vm (π.symm j)) idx
      simpa using h1
    have vG : ∀ (i : Fin r) (j : Fin m),
        v ⟨i.val*m+j.val,by
          have : i.val*m+j.val<r*m:=by
            calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
              _=(i.val+1)*m:=by ring
              _≤r*m:=zD m i.isLt
          omega⟩ =
        v ⟨i.val*m,by
          have : i.val*m<r*m:=Y4 i.isLt v2
          omega⟩:=by
      intro i ⟨j,hj⟩
      induction j with
      | zero=>rfl
      | succ j ih =>
        have Vi : i.val*m+j<v0:=by
          calc i.val*m+j< i.val*m+m:=zI (by omega) _
            _=(i.val+1)*m:=by ring
            _≤r*m:=zD m i.isLt
        let vn : Fin N:=⟨i.val*m+j,by omega⟩
        let vi : Fin N:=⟨i.val*m+(j+1),by
          have : i.val*m+(j+1)<r*m:=by
            calc i.val*m+(j+1)< i.val*m+m:=zI hj _
              _=(i.val+1)*m:=by ring
              _≤r*m:=zD m i.isLt
          omega⟩
        have hπ_step : π vn=vi:=by
          apply Z3;change (π_fun vn).val=vi.val;dsimp only [π_fun,vn,vi];rw [dif_pos Vi];dsimp only
          have v4 : (i.val*m+j) / m=i.val:=by
            rw [mul_comm,zA v2,zB (by omega : j< m),add_zero]
          have v6 : (i.val*m+j) % m=j:=by
            rw [mul_comm,ZL,y2 (by omega : j< m)]
          rw [v4,v6,y2 hj]
        have Va : v vi=v vn:=by
          have:=hv_π_eq vi
          conv_rhs at this=>rw [← hπ_step,Equiv.symm_apply_apply]
          exact this
        exact Va.trans (ih (by omega))
    let vX : ℕ:=if hα : α=0 then 0 else v ⟨v0,by dsimp only [nX] at v1;rw [if_neg hα] at v1;omega⟩
    let vY : ℕ:=if hβ : β=0 then 0 else v ⟨v0+nX,by dsimp only [nY] at v1;rw [if_neg hβ] at v1;omega⟩
    let v5 : Fin r→ℕ:=fun i=>v ⟨i.val*m,by
      have : i.val*m<r*m:=Y4 i.isLt v2;omega⟩
    have vp : xk ℓ v=z0 0^vX*z0 1^vY *
        ∏ i : Fin r,(z0 1^m - z1 (θ i)*z0 0^m)^v5 i:=by
      have vu : ∀ (f : Fin N→P2 K),∏ idx : Fin N,f idx =
          (∏ i : Fin r,∏ j : Fin m,f ⟨i.val*m+j.val,by
              have : i.val*m+j.val<r*m:=by
                calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                  _=(i.val+1)*m:=by ring
                  _≤r*m:=zD m i.isLt
              omega⟩) *
          (if hα : α=0 then 1 else f ⟨v0,by dsimp only [nX] at v1;rw [if_neg hα] at v1;omega⟩) *
          (if hβ : β=0 then 1 else f ⟨v0+nX,by dsimp only [nY] at v1;rw [if_neg hβ] at v1;omega⟩):=by
        intro f;let v3 : ℕ→P2 K:=fun t=>if ht : t<N then f ⟨t,ht⟩ else 1
        have hfg : ∏ idx : Fin N,f idx=∏ t ∈ zT N,v3 t:=by
          rw [← Y3 v3]
          refine zX rfl fun idx _=>by simp [v3,idx.isLt]
        rw [hfg]
        conv_lhs=>rw [v1]
        rw [Yt,Yt]
        congr 1
        . congr 1
          . rw [xK v3 r m,← Y3]
            refine zX rfl fun i _=>?_
            rw [← Y3]
            refine zX rfl fun j _=>?_
            have hlt : i.val*m+j.val<N:=by
              have : i.val*m+j.val<r*m:=by
                calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                  _=(i.val+1)*m:=by ring
                  _≤r*m:=zD m i.isLt
              omega
            simp [v3,hlt]
          . dsimp only [nX];split_ifs with hα
            . simp
            . simp only [YT,add_zero,v3]
              rw [dif_pos (by dsimp only [nX] at v1;rw [if_neg hα] at v1;omega)]
        . dsimp only [nY];split_ifs with hβ
          . simp
          . simp only [YT,add_zero,v3]
            rw [dif_pos (by dsimp only [nY] at v1;rw [if_neg hβ] at v1;omega)]
      unfold xk;rw [vu (fun idx=>ℓ idx^v idx)]
      have V7 : ∏ i : Fin r,∏ j : Fin m,(ℓ ⟨i.val*m+j.val,by
              have : i.val*m+j.val<r*m:=by
                calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                  _=(i.val+1)*m:=by ring
                  _≤r*m:=zD m i.isLt
              omega⟩^v ⟨i.val*m+j.val,by
              have : i.val*m+j.val<r*m:=by
                calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                  _=(i.val+1)*m:=by ring
                  _≤r*m:=zD m i.isLt
              omega⟩) =
          ∏ i : Fin r,(z0 1^m - z1 (θ i)*z0 0^m)^v5 i:=by
        refine zX rfl fun i _=>?_
        have va : ∀ j : Fin m,
            ℓ ⟨i.val*m+j.val,by
              have : i.val*m+j.val<r*m:=by
                calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                  _=(i.val+1)*m:=by ring
                  _≤r*m:=zD m i.isLt
              omega⟩^v ⟨i.val*m+j.val,by
              have : i.val*m+j.val<r*m:=by
                calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
                  _=(i.val+1)*m:=by ring
                  _≤r*m:=zD m i.isLt
              omega⟩ =
            (z0 1 - z1 (ρ i*ζ^j.val)*z0 0)^v5 i:=fun j=>by
          rw [vG i j]
          have hlt : i.val*m+j.val<v0:=by
            calc i.val*m+j.val< i.val*m+m:=zI j.isLt _
              _=(i.val+1)*m:=by ring
              _≤r*m:=zD m i.isLt
          have v4 : (i.val*m+j.val) / m=i.val:=by
            rw [mul_comm,zA v2,zB j.isLt,add_zero]
          have v6 : (i.val*m+j.val) % m=j.val:=by
            rw [mul_comm,ZL,y2 j.isLt]
          dsimp only [ℓ,v5];rw [dif_pos hlt];have vb : (⟨(i.val*m+j.val) / m,Zg (by rw [mul_comm m r];exact hlt)⟩ : Fin r)=i:=Z3 v4
          rw [vb,v6]
        simp_rw [va];rw [z0k,← xH v2 hζ (ρ i),hρ i]
      have vR : (if hα : α=0 then (1 : P2 K) else ℓ ⟨v0,by
          dsimp only [nX] at v1;rw [if_neg hα] at v1;omega⟩^v ⟨v0,by
          dsimp only [nX] at v1;rw [if_neg hα] at v1;omega⟩)=z0 0^vX:=by
        dsimp only [vX];split_ifs with hα
        . simp
        . dsimp only [ℓ];rw [dif_neg (lt_irrefl _),if_pos (by dsimp only [nX];rw [if_neg hα];omega)]
      have V6 : (if hβ : β=0 then (1 : P2 K) else ℓ ⟨v0+nX,by
          dsimp only [nY] at v1;rw [if_neg hβ] at v1;omega⟩^v ⟨v0+nX,by
          dsimp only [nY] at v1;rw [if_neg hβ] at v1;omega⟩)=z0 1^vY:=by
        dsimp only [vY];split_ifs with hβ
        . simp
        . dsimp only [ℓ];rw [dif_neg (by omega),if_neg (lt_irrefl _)]
      rw [V7,vR,V6];ring
    have vP : a ∣ vX:=by
      by_cases vf : vX=0
      . rw [vf];exact dvd_zero a
      . have hα_ne : α≠0:=by intro h0;dsimp only [vX] at vf;rw [dif_pos h0] at vf;exact vf rfl
        let v9 : Fin N:=⟨v0,by dsimp only [nX] at v1;rw [if_neg hα_ne] at v1;omega⟩
        have hvX_eq : v v9=vX:=by dsimp only [vX,v9];rw [dif_neg hα_ne]
        have hℓX : ℓ v9=z0 0:=by
          dsimp only [ℓ,v9];rw [dif_neg (lt_irrefl _),if_pos (by dsimp only [nX];rw [if_neg hα_ne];omega)]
        have ve:=vc.2 v9 (by omega)
        unfold QQ at ve;push Not at ve;obtain ⟨e,he0,he1,hce⟩:=ve
        have vr : xk ℓ v=z0 0*xk ℓ (zS v v9 (v v9 - 1)):=by
          rw [← hℓX];exact xp ℓ v (by omega)
        have vk : z4 (e+z9 (0 : Fin 2) (1 : ℕ)) (xk ℓ v)≠0:=by
          rw [vr,z0,zZ,if_pos le_add_self,
              add_tsub_cancel_right,one_mul]
          exact hce
        have vQ : ((e+z9 (0 : Fin 2) (1 : ℕ)) : Fin 2 →₀ ℕ) 0=a:=by
          have hge : a≤((e+z9 (0 : Fin 2) (1 : ℕ)) : Fin 2 →₀ ℕ) 0:=by
            by_contra hlt;push Not at hlt
            exact vk (vc.1 (e+z9 (0 : Fin 2) (1 : ℕ)) hlt (by simpa using he1))
          simp only [Zs,ZC] at hge ⊢;omega
        have v6:=(xI v2 θ v5 vX vY (e+z9 0 1) (vp ▸ vk)).1;rw [vQ] at v6;have vh : a ∣ m:=dvd_mul_right a c'
        have vB : a % a=vX % a:=by
          calc a % a=(a % m) % a:=(YU a vh).symm
            _=(vX % m) % a:=by rw [v6]
            _=vX % a:=YU vX vh
        rw [Nat.mod_self] at vB;exact z0t vB.symm
    have Vc : c' ∣ vY:=by
      by_cases vq : vY=0
      . rw [vq];exact dvd_zero c'
      . have hβ_ne : β≠0:=by intro h0;dsimp only [vY] at vq;rw [dif_pos h0] at vq;exact vq rfl
        let v8 : Fin N:=⟨v0+nX,by dsimp only [nY] at v1;rw [if_neg hβ_ne] at v1;omega⟩
        have hvY_eq : v v8=vY:=by dsimp only [vY,v8];rw [dif_neg hβ_ne]
        have hℓY : ℓ v8=z0 1:=by
          dsimp only [ℓ,v8];rw [dif_neg (by omega),if_neg (lt_irrefl _)]
        have ve:=vc.2 v8 (by omega)
        unfold QQ at ve;push Not at ve;obtain ⟨e,he0,he1,hce⟩:=ve
        have vr : xk ℓ v=z0 1*xk ℓ (zS v v8 (v v8 - 1)):=by
          rw [← hℓY];exact xp ℓ v (by omega)
        have vk : z4 (e+z9 (1 : Fin 2) (1 : ℕ)) (xk ℓ v)≠0:=by
          rw [vr,z0,zZ,if_pos le_add_self,
              add_tsub_cancel_right,one_mul]
          exact hce
        have V4 : ((e+z9 (1 : Fin 2) (1 : ℕ)) : Fin 2 →₀ ℕ) 1=c:=by
          have hge : c≤((e+z9 (1 : Fin 2) (1 : ℕ)) : Fin 2 →₀ ℕ) 1:=by
            by_contra hlt;push Not at hlt
            exact vk (vc.1 (e+z9 (1 : Fin 2) (1 : ℕ)) (by simpa using he0) hlt)
          simp only [Zs,ZC] at hge ⊢;omega
        have v6:=(xI v2 θ v5 vX vY (e+z9 1 1) (vp ▸ vk)).2;rw [V4] at v6;have vh : c' ∣ m:=dvd_mul_left c' a;have V5 : c' ∣ c:=by rw [vo];exact dvd_mul_right c' _
        have vC : c % c'=vY % c':=by
          calc c % c'=(c % m) % c':=(YU c vh).symm
            _=(vY % m) % c':=by rw [v6]
            _=vY % c':=YU vY vh
        rw [Nat.mod_eq_zero_of_dvd V5] at vC;exact z0t vC.symm
    refine ⟨vX,vY,v5,vP,Vc,?_,?_,?_,?_,?_,?_,?_,?_⟩
    . intro hα;dsimp only [vX];rw [dif_pos hα]
    . intro hα
      have hα_ne : α≠0:=hα.ne';let v9 : Fin N:=⟨v0,by dsimp only [nX] at v1;rw [if_neg hα_ne] at v1;omega⟩
      have hbX : b v9=a*α:=by
        dsimp only [b,v9];rw [dif_neg (lt_irrefl _),if_pos (by dsimp only [nX];rw [if_neg hα_ne];omega)]
      have h1:=vm v9;rw [vj,hbX] at h1;dsimp only [vX,S];rw [dif_neg hα_ne];exact_mod_cast h1
    . intro hβ;dsimp only [vY];rw [dif_pos hβ]
    . intro hβ
      have hβ_ne : β≠0:=hβ.ne';let v8 : Fin N:=⟨v0+nX,by dsimp only [nY] at v1;rw [if_neg hβ_ne] at v1;omega⟩
      have hbY : b v8=c*β:=by
        dsimp only [b,v8];rw [dif_neg (by omega),if_neg (lt_irrefl _)]
      have h1:=vm v8;rw [vj,hbY] at h1;dsimp only [vY,S];rw [dif_neg hβ_ne];exact_mod_cast h1
    . intro i
      let vd : Fin N:=⟨i.val*m,by
        have : i.val*m<r*m:=Y4 i.isLt v2;omega⟩
      have hbi : b vd=p^k*d i:=by
        have hlt : i.val*m<v0:=Y4 i.isLt v2;have v4 : (i.val*m) / m=i.val:=Nat.mul_div_cancel i.val v2;dsimp only [b,vd];rw [dif_pos hlt]
        congr 2;exact Z3 v4
      have h1:=vm vd;rw [vj,hbi] at h1;exact h1
    . intro hβ
      have hβ_ne : β≠0:=hβ.ne';let v8 : Fin N:=⟨v0+nX,by dsimp only [nY] at v1;rw [if_neg hβ_ne] at v1;omega⟩
      have hbY : b v8=c*β:=by
        dsimp only [b,v8];rw [dif_neg (by omega),if_neg (lt_irrefl _)]
      have h1:=vs v8;rw [hbY] at h1;have Vd : (0 : ℝ)<(c*β : ℝ):=by exact_mod_cast Z2 hc hβ
      have h2:=(div_le_iff₀ Vd).mp (by exact_mod_cast h1 : (v v8 : ℝ) / (c*β : ℝ)≤T)
      dsimp only [vY];rw [dif_neg hβ_ne];exact h2
    . intro i
      let vd : Fin N:=⟨i.val*m,by
        have : i.val*m<r*m:=Y4 i.isLt v2;omega⟩
      have hbi : b vd=p^k*d i:=by
        have hlt : i.val*m<v0:=Y4 i.isLt v2;have v4 : (i.val*m) / m=i.val:=Nat.mul_div_cancel i.val v2;dsimp only [b,vd];rw [dif_pos hlt]
        congr 2;exact Z3 v4
      have h1:=vs vd;rw [hbi] at h1;have V2 : (0 : ℝ)<((p^k*d i : ℕ) : ℝ):=by exact_mod_cast Z2 (pow_pos hp.pos k) (hd i)
      exact (div_le_iff₀ V2).mp h1
    . intro vf
      have vW : (xk ℓ v).IsHomogeneous (vY+m*∑ i : Fin r,v5 i):=by
        rw [vp,vf,pow_zero,one_mul]
        have h1 : (z0 (1 : Fin 2)^vY : P2 K).IsHomogeneous vY:=by
          simpa using (zx K 1).pow vY
        have h2 : (∏ i : Fin r,((z0 (1 : Fin 2) : P2 K)^m - z1 (θ i)*z0 0^m)^v5 i).IsHomogeneous
            (m*∑ i : Fin r,v5 i):=by
          have hp' : ∀ s : Finset (Fin r),
              (∏ i ∈ s,((z0 (1 : Fin 2) : P2 K)^m - z1 (θ i)*z0 0^m)^v5 i).IsHomogeneous
                (m*∑ i ∈ s,v5 i):=by
            intro s
            induction s using ZZ with
            | empty=>simpa using Yn (Fin 2) K
            | insert i s hi ih =>
              rw [y0 hi,y9 hi,mul_add]
              refine MvPolynomial.IsHomogeneous.mul ?_ ih
              have vK : (z0 (0 : Fin 2)^m : P2 K).IsHomogeneous m:=by
                simpa using (zx K 0).pow m
              have vI : (z0 (1 : Fin 2)^m : P2 K).IsHomogeneous m:=by
                simpa using (zx K 1).pow m
              have hC0 : (z1 (θ i)*z0 (0 : Fin 2)^m : P2 K).IsHomogeneous m:=by
                simpa using (ye (Fin 2) (θ i)).mul vK
              have vl : (z0 1^m - z1 (θ i)*z0 0^m : P2 K).IsHomogeneous m :=
                vI.sub hC0
              exact vl.pow (v5 i)
          exact hp' Finset.univ
        exact h1.mul h2
      have vv : zg ![0,1] (xk ℓ v)=1:=by
        rw [vp,vf,pow_zero,one_mul,map_mul,map_pow,map_prod];simp only [Z1,zs,zn,one_pow,one_mul]
        refine Finset.prod_eq_one fun i _=>?_
        simp [zero_pow (by omega : m≠0)]
      rw [Qt vW,one_pow,mul_one] at vv
      by_contra hlt;push Not at hlt
      have hz:=vc.1 (q0 0 (vY+m*∑ i : Fin r,v5 i)) (by simp;omega) (by simp;exact hlt)
      rw [vv] at hz;exact one_ne_zero hz
lemma xN {K : Type} [CommSemiring K] {n : ℕ} (c : K) :
    algebraMap K (Series K n) c=z3 c:=rfl
lemma xO {K : Type} [CommSemiring K] (c : K) (e : Fin 2 →₀ ℕ) (x : K) :
    z3 c*ZE e x=ZE e (c*x):=by
  ext d;rw [Zo,zu,zu]
  split_ifs <;> ring
lemma xP {K : Type} [Field K] {n : ℕ} [NeZero n]
    {a : Fin n→Series K n} (ha0 : ∀ i,zq (a i)=0) (f : Series K n) :
    zq (zh a f)=zq f:=by
  rw [← Y5,← Y5];have h1:=qu ha0 f 0 1 (by simp)
  rw [h1,yx];let P:=Zz K (q7 n 1) f;have v2 : P=∑ d ∈ P.support,z6 d (z4 d P):=by ext d;simp
  change z5 0 (zC a P)=_;rw [v2,map_sum,map_sum]
  have hc0 : z4 0 P=z5 0 f:=by
    dsimp only [P];rw [Z5,if_pos (q8 fun i=>by simp)]
  have v1 : ∀ d : Fin n →₀ ℕ,d≠0 →
      z5 0 (zC a (z6 d (z4 d P)))=0:=by
    intro d hd;rw [Y5,Zr,map_mul,map_finsuppProd,Finsupp.prod];have hex : ∃ i,d i≠0:=by by_contra h;push Not at h;exact hd (Finsupp.ext h)
    obtain ⟨i,hi⟩:=hex;have hzi : zq (a i^d i)=0:=by rw [map_pow,ha0 i,zero_pow hi]
    rw [yA (Finsupp.mem_support_iff.mpr hi) hzi,mul_zero]
  by_cases v0 : (0 : Fin n →₀ ℕ) ∈ P.support
  . rw [zz 0]
    . rw [Y5,Zr,Finsupp.prod_zero_index,
          mul_one,xN,MvPowerSeries.constantCoeff_C,hc0]
    . intro d _ hd0;exact v1 d hd0
    . intro h;exact absurd v0 h
  . rw [← hc0,Zp.mp v0]
    refine zl fun d hd=>v1 d (fun h0=>v0 (h0 ▸ hd))
lemma xQ {K : Type} [CommSemiring K] (e : Fin 2 →₀ ℕ) (A : S2 K) (d : Fin 2 →₀ ℕ) :
    z5 d (ZE e (1 : K)*A) =
      if e≤d then z5 (d - e) A else 0:=by
  rw [ZJ]
  by_cases hle : e≤d
  . rw [if_pos hle,zz (e,d - e)]
    . rw [zu,if_pos rfl,one_mul]
    . intro pq hpq hne
      have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;rw [zu,if_neg,zero_mul];intro h1;apply hne;apply Zh
      . exact h1
      . rw [h1] at v0;exact (add_tsub_cancel_left e pq.2).symm.trans (congrArg (· - e) v0)
    . intro v1;exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle)) v1
  . rw [if_neg hle]
    refine zl fun pq hpq=>?_
    have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq;rw [zu,if_neg,zero_mul];intro h1;apply hle;rw [← h1,← v0];exact le_self_add
lemma xR {K : Type} [CommSemiring K] (i j : ℕ) :
    ((z2 (0 : Fin 2) : S2 K)^i*z2 1^j) =
      ZE (q0 i j) (1 : K):=by
  ext d
  rw [z2,z2,zM,zM,
      one_pow,one_pow,xQ,zu,zu]
  by_cases v0 : d=q0 i j
  . subst v0
    have hle : i • z9 (0 : Fin 2) 1≤q0 i j:=fun k=>by fin_cases k <;> simp [q0]
    have v1 : q0 i j - i • z9 (0 : Fin 2) 1=j • z9 (1 : Fin 2) 1:=by
      ext k;fin_cases k <;> simp [q0]
    rw [if_pos hle,if_pos v1,if_pos rfl]
  . rw [if_neg v0]
    split_ifs with hle heq
    . exfalso;apply v0;ext k
      have hk:=congrArg (fun f=>f k) heq;have v2:=hle k
      fin_cases k <;> simp [q0] at hk v2 ⊢ <;> omega
    . rfl
    . rfl
namespace U5
noncomputable def comp {K : Type} [Field K] {n : ℕ} [NeZero n]
    (Φ₁ Φ₂ : U5 K n) : U5 K n where
  a:=fun i=>zh Φ₁.a (Φ₂.a i)
  b:=fun i=>zh Φ₂.b (Φ₁.b i)
  ha0:=fun i=>by rw [xP Φ₁.ha0,Φ₂.ha0 i]
  hb0:=fun i=>by rw [xP Φ₂.hb0,Φ₁.hb0 i]
  ab:=fun i=>by
    have h1:=zt Φ₁.ha0;have h2:=zt Φ₂.ha0
    have h3 : yl (fun j=>zh Φ₁.a (Φ₂.a j)) :=
      zt (fun j=>by rw [xP Φ₁.ha0,Φ₂.ha0 j])
    have v0 : zh (fun j=>zh Φ₁.a (Φ₂.a j)) (zh Φ₂.b (Φ₁.b i)) =
        zh Φ₁.a (zh Φ₂.a (zh Φ₂.b (Φ₁.b i))):=by
      rw [← yE h2 h1]
    rw [v0,yE (zt Φ₂.hb0) h2];have v2 : (fun j=>zh Φ₂.a (Φ₂.b j))=z2:=funext Φ₂.ab;rw [v2,ZQ,id_eq,Φ₁.ab i]
  ba:=fun i=>by
    have h1:=zt Φ₁.hb0;have h2:=zt Φ₂.hb0
    have v0 : zh (fun j=>zh Φ₂.b (Φ₁.b j)) (zh Φ₁.a (Φ₂.a i)) =
        zh Φ₂.b (zh Φ₁.b (zh Φ₁.a (Φ₂.a i))):=by
      rw [← yE h1 h2]
    rw [v0,yE (zt Φ₁.ha0) h1];have v1 : (fun j=>zh Φ₁.b (Φ₁.a j))=z2:=funext Φ₁.ba;rw [v1,ZQ,id_eq,Φ₂.ba i]
lemma comp_apply {K : Type} [Field K] {n : ℕ} [NeZero n]
    (Φ₁ Φ₂ : U5 K n) (f : Series K n) :
    (Φ₁.comp Φ₂).toAlgEquiv f=Φ₁.toAlgEquiv (Φ₂.toAlgEquiv f):=by
  rw [apply_eq,apply_eq,apply_eq]
  exact (yE
    (zt Φ₂.ha0)
    (zt Φ₁.ha0) f).symm
noncomputable def swap (K : Type) [Field K] : U5 K 2 where
  a:=![z2 1,z2 0]
  b:=![z2 1,z2 0]
  ha0:=fun i=>by fin_cases i <;> simp
  hb0:=fun i=>by fin_cases i <;> simp
  ab:=fun i=>by
    have hs:=zt (fun j : Fin 2=>by fin_cases j <;> simp : ∀ j,zq (![z2 1,z2 0] j : S2 K)=0)
    fin_cases i <;> simp [zY hs]
  ba:=fun i=>by
    have hs:=zt (fun j : Fin 2=>by fin_cases j <;> simp : ∀ j,zq (![z2 1,z2 0] j : S2 K)=0)
    fin_cases i <;> simp [zY hs]
lemma coeff_swap {K : Type} [Field K] (f : S2 K) (d : Fin 2 →₀ ℕ) :
    z5 d ((swap K).toAlgEquiv f)=z5 (q0 (d 1) (d 0)) f:=by
  rw [apply_eq];have hs:=zt (swap K).ha0;let N:=d.degree+2;have h1:=qu (swap K).ha0 f d N (by simp [N])
  rw [h1,yx];let P:=Zz K (q7 2 N) f;have v3 : P=∑ e ∈ P.support,z6 e (z4 e P):=by ext e;simp
  have v1 : zC (swap K).a P =
      ∑ e ∈ P.support,ZE (q0 (e 1) (e 0)) (z4 e P):=by
    conv_lhs=>rw [v3,map_sum]
    refine zp rfl fun e _=>?_
    rw [Zr,Zw _ _ (fun _=>pow_zero _),zL];simp only [swap,zn,zs,xN];rw [mul_comm (z2 (1 : Fin 2)^e 0),xR,xO,mul_one]
  change z5 d (zC (swap K).a P)=_;rw [v1,map_sum]
  have v2 : q0 (d 1) (d 0)<q7 2 N:=q8 fun i=>by
    fin_cases i <;> simp [N] <;> [have:=q6 d 1;have:=q6 d 0] <;> omega
  have hcP : z4 (q0 (d 1) (d 0)) P=z5 (q0 (d 1) (d 0)) f:=by
    dsimp only [P];rw [Z5,if_pos v2]
  by_cases v0 : q0 (d 1) (d 0) ∈ P.support
  . rw [zz (q0 (d 1) (d 0))]
    . rw [zu,if_pos (by rw [q1 d];simp),hcP]
    . intro e _ hne
      rw [zu,if_neg];intro h;apply hne;have h0:=congrArg (fun g=>g 0) h;have h1':=congrArg (fun g=>g 1) h;simp at h0 h1';rw [q1 e,h0,h1']
    . intro h;exact absurd v0 h
  . rw [← hcP,Zp.mp v0]
    refine zl fun e he=>?_
    rw [zu,if_neg];intro h;apply v0;have h0:=congrArg (fun g=>g 0) h;have h1':=congrArg (fun g=>g 1) h;simp at h0 h1';have heq : e=q0 (d 1) (d 0):=by rw [q1 e,h0,h1']
    rwa [← heq]
noncomputable def linear {K : Type} [Field K] (α β γ δ : K) (v2 : α*δ - β*γ≠0) :
    U5 K 2 where
  a:=![z3 α*z2 0+z3 β*z2 1,
         z3 γ*z2 0+z3 δ*z2 1]
  b:=![z3 (δ / (α*δ - β*γ))*z2 0 +
           z3 (-β / (α*δ - β*γ))*z2 1,
         z3 (-γ / (α*δ - β*γ))*z2 0 +
           z3 (α / (α*δ - β*γ))*z2 1]
  ha0:=fun i=>by fin_cases i <;> simp
  hb0:=fun i=>by fin_cases i <;> simp
  ab:=fun i=>by
    let v0 : Fin 2→S2 K:=![z3 α*z2 0+z3 β*z2 1,
         z3 γ*z2 0+z3 δ*z2 1]
    have hs : yl v0 :=
      zt (fun j=>by fin_cases j <;> simp [v0])
    let φ:=ZP (R:=K) hs;have hφ : ∀ g,zh v0 g=φ g:=fun g=>(zr hs g).symm;change zh v0 _=_;rw [hφ]
    fin_cases i
    . change φ (z3 (δ / (α*δ - β*γ))*z2 0+z3 (-β / (α*δ - β*γ))*z2 1)=z2 0
      simp only [φ,map_add,map_mul,zr,
        y7,zY hs,v0,zn,zs]
      have h1 : z3 (δ / (α*δ - β*γ))*z3 α +
          z3 (-β / (α*δ - β*γ))*z3 γ=(1 : S2 K):=by
        rw [← map_mul,← map_mul,← map_add,← map_one z3]
        congr 1;calc (δ / (α*δ - β*γ))*α+(-β / (α*δ - β*γ))*γ
            = (α*δ - β*γ) / (α*δ - β*γ):=by ring
          _=1:=div_self v2
      have h2 : z3 (δ / (α*δ - β*γ))*z3 β +
          z3 (-β / (α*δ - β*γ))*z3 δ=(0 : S2 K):=by
        rw [← map_mul,← map_mul,← map_add,← map_zero z3]
        congr 1;ring
      calc (z3 (δ / (α*δ - β*γ)) : S2 K)*(z3 α*z2 0+z3 β*z2 1) +
            z3 (-β / (α*δ - β*γ))*(z3 γ*z2 0+z3 δ*z2 1)
          = (z3 (δ / (α*δ - β*γ))*z3 α +
              z3 (-β / (α*δ - β*γ))*z3 γ)*z2 0 +
            (z3 (δ / (α*δ - β*γ))*z3 β +
              z3 (-β / (α*δ - β*γ))*z3 δ)*z2 1:=by ring
        _=z2 0:=by rw [h1,h2];ring
    . change φ (z3 (-γ / (α*δ - β*γ))*z2 0+z3 (α / (α*δ - β*γ))*z2 1)=z2 1
      simp only [φ,map_add,map_mul,zr,
        y7,zY hs,v0,zn,zs]
      have h1 : z3 (-γ / (α*δ - β*γ))*z3 α +
          z3 (α / (α*δ - β*γ))*z3 γ=(0 : S2 K):=by
        rw [← map_mul,← map_mul,← map_add,← map_zero z3]
        congr 1;ring
      have h2 : z3 (-γ / (α*δ - β*γ))*z3 β +
          z3 (α / (α*δ - β*γ))*z3 δ=(1 : S2 K):=by
        rw [← map_mul,← map_mul,← map_add,← map_one z3]
        congr 1;calc (-γ / (α*δ - β*γ))*β+(α / (α*δ - β*γ))*δ
            = (α*δ - β*γ) / (α*δ - β*γ):=by ring
          _=1:=div_self v2
      calc (z3 (-γ / (α*δ - β*γ)) : S2 K)*(z3 α*z2 0+z3 β*z2 1) +
            z3 (α / (α*δ - β*γ))*(z3 γ*z2 0+z3 δ*z2 1)
          = (z3 (-γ / (α*δ - β*γ))*z3 α +
              z3 (α / (α*δ - β*γ))*z3 γ)*z2 0 +
            (z3 (-γ / (α*δ - β*γ))*z3 β +
              z3 (α / (α*δ - β*γ))*z3 δ)*z2 1:=by ring
        _=z2 1:=by rw [h1,h2];ring
  ba:=fun i=>by
    let v1 : Fin 2→S2 K:=![z3 (δ / (α*δ - β*γ))*z2 0 +
           z3 (-β / (α*δ - β*γ))*z2 1,
         z3 (-γ / (α*δ - β*γ))*z2 0 +
           z3 (α / (α*δ - β*γ))*z2 1]
    have hs : yl v1 :=
      zt (fun j=>by fin_cases j <;> simp [v1])
    let φ:=ZP (R:=K) hs;have hφ : ∀ g,zh v1 g=φ g:=fun g=>(zr hs g).symm;change zh v1 _=_;rw [hφ]
    fin_cases i
    . change φ (z3 α*z2 0+z3 β*z2 1)=z2 0
      simp only [φ,map_add,map_mul,zr,
        y7,zY hs,v1,zn,zs]
      have h1 : z3 α*z3 (δ / (α*δ - β*γ)) +
          z3 β*z3 (-γ / (α*δ - β*γ))=(1 : S2 K):=by
        rw [← map_mul,← map_mul,← map_add,← map_one z3]
        congr 1;calc α*(δ / (α*δ - β*γ))+β*(-γ / (α*δ - β*γ))
            = (α*δ - β*γ) / (α*δ - β*γ):=by ring
          _=1:=div_self v2
      have h2 : z3 α*z3 (-β / (α*δ - β*γ)) +
          z3 β*z3 (α / (α*δ - β*γ))=(0 : S2 K):=by
        rw [← map_mul,← map_mul,← map_add,← map_zero z3]
        congr 1;ring
      calc (z3 α : S2 K)*(z3 (δ / (α*δ - β*γ))*z2 0+z3 (-β / (α*δ - β*γ))*z2 1) +
            z3 β*(z3 (-γ / (α*δ - β*γ))*z2 0+z3 (α / (α*δ - β*γ))*z2 1)
          = (z3 α*z3 (δ / (α*δ - β*γ)) +
              z3 β*z3 (-γ / (α*δ - β*γ)))*z2 0 +
            (z3 α*z3 (-β / (α*δ - β*γ)) +
              z3 β*z3 (α / (α*δ - β*γ)))*z2 1:=by ring
        _=z2 0:=by rw [h1,h2];ring
    . change φ (z3 γ*z2 0+z3 δ*z2 1)=z2 1
      simp only [φ,map_add,map_mul,zr,
        y7,zY hs,v1,zn,zs]
      have h1 : z3 γ*z3 (δ / (α*δ - β*γ)) +
          z3 δ*z3 (-γ / (α*δ - β*γ))=(0 : S2 K):=by
        rw [← map_mul,← map_mul,← map_add,← map_zero z3]
        congr 1;ring
      have h2 : z3 γ*z3 (-β / (α*δ - β*γ)) +
          z3 δ*z3 (α / (α*δ - β*γ))=(1 : S2 K):=by
        rw [← map_mul,← map_mul,← map_add,← map_one z3]
        congr 1;calc γ*(-β / (α*δ - β*γ))+δ*(α / (α*δ - β*γ))
            = (α*δ - β*γ) / (α*δ - β*γ):=by ring
          _=1:=div_self v2
      calc (z3 γ : S2 K)*(z3 (δ / (α*δ - β*γ))*z2 0+z3 (-β / (α*δ - β*γ))*z2 1) +
            z3 δ*(z3 (-γ / (α*δ - β*γ))*z2 0+z3 (α / (α*δ - β*γ))*z2 1)
          = (z3 γ*z3 (δ / (α*δ - β*γ)) +
              z3 δ*z3 (-γ / (α*δ - β*γ)))*z2 0 +
            (z3 γ*z3 (-β / (α*δ - β*γ)) +
              z3 δ*z3 (α / (α*δ - β*γ)))*z2 1:=by ring
        _=z2 1:=by rw [h1,h2];ring
lemma subst_onlyX0 {K : Type} [Field K] {h g : S2 K}
    (hg0 : zq g=0)
    (v2 : ∀ d : Fin 2 →₀ ℕ,d 1≠0→z5 d h=0) :
    zh ![z2 0,g] h=h:=by
  have ha0 : ∀ i : Fin 2,zq (![z2 0,g] i : S2 K)=0:=fun i=>by
    fin_cases i <;> simp [hg0]
  ext d
  let N:=d.degree+2;have h1:=qu ha0 h d N (by simp [N])
  rw [h1,yx];let P:=Zz K (q7 2 N) h;have v1 : P=∑ e ∈ P.support,z6 e (z4 e P):=by ext e;simp
  have v0 : zC ![z2 0,g] P=(P : S2 K):=by
    change zC ![z2 0,g] P=MvPolynomial.coeToMvPowerSeries.ringHom P;rw [v1,map_sum,map_sum]
    refine zp rfl fun e he=>?_
    have he1 : e 1=0:=by
      by_contra hne
      have hce : z4 e P≠0:=ze.mp he;dsimp only [P] at hce;rw [Z5] at hce
      split_ifs at hce with hlt
      . exact hce (v2 e hne)
      . exact hce rfl
    rw [Zr,Zw _ _ (fun _=>pow_zero _),zL,
        he1,pow_zero,mul_one,xN]
    simp only [zn]
    change z3 (z4 e P)*(z2 0 : S2 K)^e 0 =
        ((z6 e (z4 e P) : P2 K) : S2 K)
    rw [MvPolynomial.coe_monomial,z2,zM,
        xO,one_pow,mul_one]
    apply congrArg (fun x=>ZE x (z4 e P));rw [q1 e,he1];ext k;fin_cases k <;> simp [q0]
  change z5 d (zC ![z2 0,g] P)=_;rw [v0,zw];dsimp only [P]
  rw [Z5,if_pos (q8 fun i=>by
    simp [N];have:=q6 d i;omega)]
noncomputable def shear {K : Type} [Field K] (h : S2 K)
    (hh0 : zq h=0)
    (v0 : ∀ d : Fin 2 →₀ ℕ,d 1≠0→z5 d h=0) :
    U5 K 2 where
  a:=![z2 0,z2 1+h]
  b:=![z2 0,z2 1 - h]
  ha0:=fun i=>by fin_cases i <;> simp [hh0]
  hb0:=fun i=>by fin_cases i <;> simp [hh0]
  ab:=fun i=>by
    have ha0 : ∀ j : Fin 2,zq (![z2 0,z2 1+h] j : S2 K)=0 :=
      fun j=>by fin_cases j <;> simp [hh0]
    have hs:=zt ha0
    fin_cases i
    . change zh ![z2 0,z2 1+h] (z2 0)=z2 0
      exact zY hs 0
    . change zh ![z2 0,z2 1+h] (z2 1 - h)=z2 1
      rw [← zr (R:=K) hs,map_sub,zr,zr,
          zY hs,subst_onlyX0 (by simp [hh0]) v0]
      simp
  ba:=fun i=>by
    have hb0 : ∀ j : Fin 2,zq (![z2 0,z2 1 - h] j : S2 K)=0 :=
      fun j=>by fin_cases j <;> simp [hh0]
    have hs:=zt hb0
    fin_cases i
    . change zh ![z2 0,z2 1 - h] (z2 0)=z2 0
      exact zY hs 0
    . change zh ![z2 0,z2 1 - h] (z2 1+h)=z2 1
      rw [← zr (R:=K) hs,map_add,zr,zr,
          zY hs,subst_onlyX0 (by simp [hh0]) v0]
      simp
lemma shear_comp_shear {K : Type} [Field K] {h₁ h₂ : S2 K}
    (v3 : zq h₁=0) (v2 : ∀ d : Fin 2 →₀ ℕ,d 1≠0→z5 d h₁=0)
    (v0 : zq h₂=0) (v1 : ∀ d : Fin 2 →₀ ℕ,d 1≠0→z5 d h₂=0)
    (f : S2 K) :
    (shear h₂ v0 v1).toAlgEquiv ((shear h₁ v3 v2).toAlgEquiv f) =
      (shear (h₁+h₂) (by simp [v3,v0])
        (fun d hd=>by rw [map_add,v2 d hd,v1 d hd,add_zero])).toAlgEquiv f:=by
  rw [← comp_apply,apply_eq,apply_eq];apply congrArg (fun a=>zh a f)
  funext i
  fin_cases i
  . have hs:=zt (shear h₂ v0 v1).ha0
    change zh (shear h₂ v0 v1).a (z2 0)=z2 0;exact zY hs 0
  . have hs:=zt (shear h₂ v0 v1).ha0
    change zh (shear h₂ v0 v1).a (z2 1+h₁)=z2 1+(h₁+h₂)
    rw [← zr (R:=K) hs,map_add,zr,zr,
        zY hs]
    change (z2 1+h₂)+zh ![z2 0,z2 1+h₂] h₁=z2 1+(h₁+h₂);rw [subst_onlyX0 (by simp [v0]) v2];ring
end U5
lemma weightedOrder_ge_iff {K : Type} [CommSemiring K] (w : Fin 2→ℕ) (f : S2 K) (D : ℕ) :
    (D : ENat)≤zb w f ↔
      ∀ d : Fin 2 →₀ ℕ,zP w d<D→z5 d f=0:=by
  constructor
  . intro v0 d hlt
    exact Yb w (lt_of_lt_of_le (ZA.mpr hlt) v0)
  . intro h
    exact MvPowerSeries.nat_le_weightedOrder w h
noncomputable def xS {K : Type} [CommSemiring K] (a c D : ℕ) (f : S2 K) : P2 K :=
  Zz K (q7 2 (D+1)) (ZO (wVec a c) D f)
lemma xT {K : Type} [CommSemiring K] {a c D : ℕ} (ha : 1≤a) (hc : 1≤c)
    (f : S2 K) (d : Fin 2 →₀ ℕ) :
    z4 d (xS a c D f) =
      if a*d 0+c*d 1=D then z5 d f else 0:=by
  dsimp only [xS];rw [Z5]
  split_ifs with hlt hwt
  . rw [yj,weight_wVec,if_pos hwt]
  . rw [yj,weight_wVec,if_neg hwt]
  . exfalso;apply hlt
    exact q8 fun i=>by
      fin_cases i
      . change d 0<q7 2 (D+1) 0;simp only [constExp_apply]
        have : d 0≤a*d 0:=YV _ ha;omega
      . change d 1<q7 2 (D+1) 1;simp only [constExp_apply]
        have : d 1≤c*d 1:=YV _ hc;omega
  . rfl
lemma xU {K : Type} [CommSemiring K] {a c D : ℕ} (ha : 1≤a) (hc : 1≤c)
    (f : S2 K) : Qy a c D (xS a c D f):=by
  intro d hd;rw [xT ha hc] at hd
  split_ifs at hd with hwt
  . exact hwt
  . exact absurd rfl hd
lemma xV {K : Type} [CommSemiring K] (D : ℕ) (f : S2 K) :
    (xS 1 1 D f).IsHomogeneous D:=by
  intro d hd;rw [Qe]
  have:=xU le_rfl le_rfl f d hd
  omega
lemma xW {K : Type} [CommSemiring K] {a c D : ℕ} (ha : 1≤a) (hc : 1≤c)
    (f : S2 K) :
    (xS a c D f : S2 K)=ZO (wVec a c) D f:=by
  ext d
  rw [zw,xT ha hc,
      yj,weight_wVec]
lemma xX {K : Type} [CommSemiring K] {a c D₁ D₂ : ℕ} (ha : 1≤a) (hc : 1≤c)
    {A B : S2 K} (hA : (D₁ : ENat)≤zb (wVec a c) A)
    (hB : (D₂ : ENat)≤zb (wVec a c) B) :
    xS a c (D₁+D₂) (A*B)=xS a c D₁ A*xS a c D₂ B:=by
  ext d
  rw [xT ha hc,zG]
  split_ifs with hwt
  . rw [ZJ]
    refine zp rfl fun pq hpq=>?_
    have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq
    have v2 : (a*pq.1 0+c*pq.1 1)+(a*pq.2 0+c*pq.2 1)=D₁+D₂:=by
      have h0 : d 0=pq.1 0+pq.2 0:=by rw [← v0];rfl
      have h1 : d 1=pq.1 1+pq.2 1:=by rw [← v0];rfl
      rw [← hwt,h0,h1];ring
    by_cases h1 : a*pq.1 0+c*pq.1 1=D₁
    . have h2 : a*pq.2 0+c*pq.2 1=D₂:=by omega
      rw [xT ha hc,xT ha hc,if_pos h1,if_pos h2]
    . by_cases v3 : a*pq.1 0+c*pq.1 1<D₁
      . have hz1 : z5 pq.1 A=0 :=
          (weightedOrder_ge_iff (wVec a c) A D₁).mp hA pq.1 (by rw [weight_wVec];exact v3)
        rw [hz1,zero_mul,xT ha hc,if_neg h1,zero_mul]
      . have v1 : a*pq.2 0+c*pq.2 1<D₂:=by omega
        have hz2 : z5 pq.2 B=0 :=
          (weightedOrder_ge_iff (wVec a c) B D₂).mp hB pq.2 (by rw [weight_wVec];exact v1)
        rw [hz2,mul_zero,xT ha hc,if_neg h1,zero_mul]
  . symm
    refine zl fun pq hpq=>?_
    have v0 : pq.1+pq.2=d:=HasAntidiagonal.mem_antidiagonal.mp hpq
    have v2 : (a*pq.1 0+c*pq.1 1)+(a*pq.2 0+c*pq.2 1)=a*d 0+c*d 1:=by
      have h0 : d 0=pq.1 0+pq.2 0:=by rw [← v0];rfl
      have h1 : d 1=pq.1 1+pq.2 1:=by rw [← v0];rfl
      rw [h0,h1];ring
    by_cases h1 : a*pq.1 0+c*pq.1 1=D₁
    . rw [xT ha hc A,xT ha hc B,if_pos h1,if_neg (by omega),mul_zero]
    . rw [xT ha hc A,if_neg h1,zero_mul]
lemma weightedOrder_ge_iff_one {K : Type} [CommSemiring K] (f : S2 K) (D : ℕ) :
    (D : ENat)≤zb (wVec 1 1) f ↔ (D : ENat)≤f.order:=by
  have hw : zb (wVec 1 1) f=f.order:=by
    have h1 : wVec 1 1=(fun _ : Fin 2=>1):=by ext i;fin_cases i <;> rfl
    rw [h1,z1L]
  rw [hw]
lemma xY {K : Type} [CommSemiring K] {g : S2 K} (hg : g≠0) :
    xS 1 1 g.order.toNat g≠0:=by
  have v1 : g.order≠⊤:=Zk.not.mpr hg;have v0 : g.order=(g.order.toNat : ENat):=(Z9 v1).symm;intro h0
  have hge : ((g.order.toNat+1 : ℕ) : ENat)≤g.order:=by
    rw [← weightedOrder_ge_iff_one,weightedOrder_ge_iff];intro d hd;rw [weight_wVec,one_mul,one_mul] at hd
    by_cases hlt : d 0+d 1<g.order.toNat
    . exact (weightedOrder_ge_iff (wVec 1 1) g g.order.toNat).mp ((weightedOrder_ge_iff_one g _).mpr v0.ge) d (by rw [weight_wVec];omega)
    . have heq : 1*d 0+1*d 1=g.order.toNat:=by omega
      have:=congrArg (z4 d) h0
      rwa [xT le_rfl le_rfl,if_pos heq,zQ] at this
  rw [v0] at hge;have : g.order.toNat+1≤g.order.toNat:=by exact_mod_cast hge
  omega
lemma coeff_eq_zero_of_mem_m_sq {K : Type} [Field K] {f : S2 K}
    (hf : f ∈ (U0 1 : Ideal (S2 K))^2) {d : Fin 2 →₀ ℕ} (hd : d 0+d 1<2) :
    z5 d f=0:=by
  have v2 : ((2 : ℕ) : ENat)≤f.order:=by
    rw [← weightedOrder_ge_iff_one f 2,weightedOrder_ge_iff];intro e he;rw [weight_wVec,one_mul,one_mul] at he
    have v1 : ∀ x ∈ (U0 (K:=K) (n:=2) 1)^2,
        ∀ e' : Fin 2 →₀ ℕ,e' 0+e' 1<2→z5 e' x=0:=by
      intro x hx;rw [sq] at hx
      refine z06 hx ?_ ?_
      . intro a ha b hb e' he'
        rw [ZJ]
        refine zl fun pq hpq=>?_
        have v0:=HasAntidiagonal.mem_antidiagonal.mp hpq;have h0 : e' 0=pq.1 0+pq.2 0:=by rw [← v0];rfl
        have h1 : e' 1=pq.1 1+pq.2 1:=by rw [← v0];rfl
        by_cases hp1 : pq.1 0+pq.1 1=0
        . have hz1 : ∀ i : Fin 2,pq.1 i<1:=fun i=>by
            fin_cases i
            . change pq.1 0<1;omega
            . change pq.1 1<1;omega
          rw [coeff_eq_zero_of_mem_variablePowerIdeal ha pq.1 hz1,zero_mul]
        . have hp2 : pq.2 0+pq.2 1=0:=by omega
          have hz2 : ∀ i : Fin 2,pq.2 i<1:=fun i=>by
            fin_cases i
            . change pq.2 0<1;omega
            . change pq.2 1<1;omega
          rw [coeff_eq_zero_of_mem_variablePowerIdeal hb pq.2 hz2,mul_zero]
      . intro a b ha hb e' he'
        rw [map_add,ha e' he',hb e' he',add_zero]
    exact v1 f hf e he
  exact (weightedOrder_ge_iff (wVec 1 1) f 2).mp ((weightedOrder_ge_iff_one f 2).mpr v2) d (by rw [weight_wVec];omega)
lemma pderiv_zero_ne_zero_of_finite_milnor {K : Type} [Field K] {f : S2 K}
    (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)] :
    za K (0 : Fin 2) f≠0:=by
  intro h0;let N:=z8 K (U2 f);have hN : qz K^N≤U3 f:=qJ (I:=U3 f);let g:=za K (1 : Fin 2) f
  have v9 : U3 f≤zd {g}:=by
    rw [U3,yn];rintro _ ⟨i,rfl⟩
    fin_cases i
    . change za K (0 : Fin 2) f ∈ zd {g};rw [h0];exact Yx _
    . exact zJ rfl
  have vb : (z2 (0 : Fin 2) : S2 K) ∈ qz K :=
    qC.mpr (by simp)
  have vl : (z2 (1 : Fin 2) : S2 K) ∈ qz K :=
    qC.mpr (by simp)
  have hX0 : (z2 (0 : Fin 2) : S2 K)^N ∈ zd {g} :=
    v9 (hN (YG vb N))
  have hX1 : (z2 (1 : Fin 2) : S2 K)^N ∈ zd {g} :=
    v9 (hN (YG vl N))
  rw [yc] at hX0 hX1;obtain ⟨A,hA⟩:=hX0;obtain ⟨B,hB⟩:=hX1
  have v7 : (z2 (0 : Fin 2) : S2 K)^N≠0:=by
    intro hz
    have:=congrArg (z5 (q0 N 0)) hz
    rw [z2,zM,one_pow,zu,
        if_pos (by ext k;fin_cases k <;> simp [q0]),YW] at this
    exact one_ne_zero this
  have va : (z2 (1 : Fin 2) : S2 K)^N≠0:=by
    intro hz
    have:=congrArg (z5 (q0 0 N)) hz
    rw [z2,zM,one_pow,zu,
        if_pos (by ext k;fin_cases k <;> simp [q0]),YW] at this
    exact one_ne_zero this
  have v4 : g≠0:=fun hz=>v7 (by rw [hA,hz,zero_mul])
  have v6 : A≠0:=fun hz=>v7 (by rw [hA,hz,mul_zero])
  have v8 : B≠0:=fun hz=>va (by rw [hB,hz,mul_zero])
  have vd : g.order≠⊤:=Zk.not.mpr v4;have vh : A.order≠⊤:=Zk.not.mpr v6;have vo : B.order≠⊤:=Zk.not.mpr v8;let dg:=g.order.toNat;let dA:=A.order.toNat;let dB:=B.order.toNat;have v3 : g.order=dg:=(Z9 vd).symm;have vn : A.order=dA:=(Z9 vh).symm;have vc : B.order=dB:=(Z9 vo).symm
  have vk : 1≤dg:=by
    have h1 : ((1 : ℕ) : ENat)≤g.order:=by
      rw [← weightedOrder_ge_iff_one,weightedOrder_ge_iff];intro d hd;rw [weight_wVec] at hd;have hd0 : d=0:=by ext k;fin_cases k <;> simp <;> omega
      subst hd0;dsimp only [g];rw [zU];have hz:=coeff_eq_zero_of_mem_m_sq hf (d:=0+z9 1 1) (by simp)
      rw [hz,zero_mul]
    rw [v3] at h1;exact_mod_cast h1
  have v5 : xS 1 1 dg g≠0:=xY v4;have vi : xS 1 1 dA A≠0:=xY v6;have vg : xS 1 1 dB B≠0:=xY v8
  have v1 : xS 1 1 (dg+dA) ((z2 0 : S2 K)^N) =
      xS 1 1 dg g*xS 1 1 dA A:=by
    rw [hA];exact xX le_rfl le_rfl
      ((weightedOrder_ge_iff_one g dg).mpr (by rw [v3]))
      ((weightedOrder_ge_iff_one A dA).mpr (by rw [vn]))
  have v2 : xS 1 1 (dg+dB) ((z2 1 : S2 K)^N) =
      xS 1 1 dg g*xS 1 1 dB B:=by
    rw [hB];exact xX le_rfl le_rfl
      ((weightedOrder_ge_iff_one g dg).mpr (by rw [v3]))
      ((weightedOrder_ge_iff_one B dB).mpr (by rw [vc]))
  have vm : dg+dA=N:=by
    by_contra hne
    have hz : xS 1 1 (dg+dA) ((z2 0 : S2 K)^N)=0:=by
      ext d;rw [xT le_rfl le_rfl,zQ]
      split_ifs with hwt
      . rw [z2,zM,one_pow,zu,if_neg]
        intro h;have h0:=congrArg (fun x=>x 0) h;have h1:=congrArg (fun x=>x 1) h;simp at h0 h1;omega
      . rfl
    rw [hz] at v1;exact mul_ne_zero v5 vi v1.symm
  have vj : dg+dB=N:=by
    by_contra hne
    have hz : xS 1 1 (dg+dB) ((z2 1 : S2 K)^N)=0:=by
      ext d;rw [xT le_rfl le_rfl,zQ]
      split_ifs with hwt
      . rw [z2,zM,one_pow,zu,if_neg]
        intro h;have h0:=congrArg (fun x=>x 0) h;have h1:=congrArg (fun x=>x 1) h;simp at h0 h1;omega
      . rfl
    rw [hz] at v2;exact mul_ne_zero v5 vg v2.symm
  have vf : xS 1 1 N ((z2 0 : S2 K)^N)=z0 0^N:=by
    ext d;rw [xT le_rfl le_rfl,z2,zM,
      z0,zk,one_pow,zu,zj]
    by_cases v0 : d=N • z9 (0 : Fin 2) 1
    . subst v0;simp
    . rw [if_neg v0,if_neg (Ne.symm v0)];split_ifs <;> rfl
  have ve : xS 1 1 N ((z2 1 : S2 K)^N)=z0 1^N:=by
    ext d;rw [xT le_rfl le_rfl,z2,zM,
      z0,zk,one_pow,zu,zj]
    by_cases v0 : d=N • z9 (1 : Fin 2) 1
    . subst v0;simp
    . rw [if_neg v0,if_neg (Ne.symm v0)];split_ifs <;> rfl
  rw [vm,vf] at v1;rw [vj,ve] at v2
  have hu : IsUnit (xS 1 1 dg g) :=
    xi N N ⟨_,v1⟩ ⟨_,v2⟩
  exact xd vk (xV dg g) hu
lemma xZ {K : Type} [Field K] {f : S2 K}
    (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)] :
    za K (1 : Fin 2) f≠0:=by
  let Φ:=U5.swap K;let f':=Φ.toAlgEquiv f;have hf' : f' ∈ (U0 1 : Ideal (S2 K))^2:=(Φ.mem_m_sq_iff f).mpr hf
  haveI : Module.Finite K (U2 f'):=(Φ.module_finite_iff f).mpr inferInstance
  have v0:=pderiv_zero_ne_zero_of_finite_milnor hf';intro h1;apply v0
  ext d
  rw [zU,U5.coeff_swap,YW];have hsw : q0 (((d+z9 (0 : Fin 2) (1 : ℕ)) : Fin 2 →₀ ℕ) 1)
      (((d+z9 (0 : Fin 2) (1 : ℕ)) : Fin 2 →₀ ℕ) 0) =
      q0 (d 1) (d 0)+z9 (1 : Fin 2) (1 : ℕ):=by
    ext k;fin_cases k <;> simp [q0]
  rw [hsw];have hz:=congrArg (z5 (q0 (d 1) (d 0))) h1;rw [zU,YW] at hz
  have v1 : z5 (q0 (d 1) (d 0)+z9 (1 : Fin 2) (1 : ℕ)) f*((d 0 : K)+1)=0:=by
    simpa [q0] using hz
  exact v1
lemma X2 {K : Type} [CommRing K] {a c D : ℕ} {f : S2 K}
    (v0 : (D : ENat)≤zb (wVec a c) f) :
    ((D - a : ℕ) : ENat)≤zb (wVec a c) (za K 0 f):=by
  rw [weightedOrder_ge_iff];intro d hd;rw [weight_wVec] at hd;rw [zU]
  have hz:=(weightedOrder_ge_iff (wVec a c) f D).mp v0 (d+z9 0 1) (by
    rw [weight_wVec];simp only [Zs,ZC,
      ZR (by decide : (1 : Fin 2)≠0),add_zero]
    have : a*(d 0+1)=a*d 0+a:=by ring
    omega)
  rw [hz,zero_mul]
lemma X3 {K : Type} [CommRing K] {a c D : ℕ} {f : S2 K}
    (v0 : (D : ENat)≤zb (wVec a c) f) :
    ((D - c : ℕ) : ENat)≤zb (wVec a c) (za K 1 f):=by
  rw [weightedOrder_ge_iff];intro d hd;rw [weight_wVec] at hd;rw [zU]
  have hz:=(weightedOrder_ge_iff (wVec a c) f D).mp v0 (d+z9 1 1) (by
    rw [weight_wVec];simp only [Zs,ZC,
      ZR (by decide : (0 : Fin 2)≠1),add_zero]
    have : c*(d 1+1)=c*d 1+c:=by ring
    omega)
  rw [hz,zero_mul]
lemma weighted_milnor_bound_of_ord {K : Type} [Field K] {a c D : ℕ} (ha : 1≤a) (hc : 1≤c)
    (haD : a<D) (hcD : c<D) {f : S2 K}
    (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)]
    (v0 : (D : ENat)≤zb (wVec a c) f) :
    (D - a)*(D - c)≤a*c*z8 K (U2 f):=by
  have hdx:=pderiv_zero_ne_zero_of_finite_milnor hf;have hdy:=xZ hf
  have v1 : zb (wVec a c) (za K 0 f)≠⊤ :=
    (yK _).not.mpr hdx
  have v2 : zb (wVec a c) (za K 1 f)≠⊤ :=
    (yK _).not.mpr hdy
  have hgx : D - a≤(zb (wVec a c) (za K 0 f)).toNat:=by
    have h1:=X2 v0;rw [← Z9 v1] at h1;exact_mod_cast h1
  have hgy : D - c≤(zb (wVec a c) (za K 1 f)).toNat:=by
    have h1:=X3 v0;rw [← Z9 v2] at h1;exact_mod_cast h1
  have hb:=Qc a c (by omega) (by omega) hf hdx hdy (by omega) (by omega)
  exact (Zv hgx hgy).trans hb
lemma X4 {K : Type} [Field K] {a c D : ℕ} (ha : 1≤a) (hc : 1≤c)
    (haD : a<D) (hcD : c<D) {f : S2 K}
    (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)]
    (v1 : (D : ENat)≤zb (wVec a c) f)
    (v5 : z7 0 (xS a c D f)=0) :
    (D - a+1)*(D - c)≤a*c*z8 K (U2 f):=by
  have hdx:=pderiv_zero_ne_zero_of_finite_milnor hf;have hdy:=xZ hf
  have v2 : zb (wVec a c) (za K 0 f)≠⊤ :=
    (yK _).not.mpr hdx
  have v4 : zb (wVec a c) (za K 1 f)≠⊤ :=
    (yK _).not.mpr hdy
  have v0 : ((D - a+1 : ℕ) : ENat)≤zb (wVec a c) (za K 0 f):=by
    rw [weightedOrder_ge_iff];intro d hd;rw [weight_wVec] at hd
    by_cases hlt : a*d 0+c*d 1<D - a
    . exact (weightedOrder_ge_iff (wVec a c) _ _).mp (X2 v1) d (by rw [weight_wVec];exact hlt)
    . have heq : a*(d 0+1)+c*d 1=D:=by
        have : a*(d 0+1)=a*d 0+a:=by ring
        omega
      have hz:=congrArg (z4 d) v5;rw [ZG,zQ,xT ha hc] at hz
      have v3 : a*(d+z9 (0 : Fin 2) (1 : ℕ)) 0+c*(d+z9 (0 : Fin 2) (1 : ℕ)) 1=D:=by
        simp only [Zs,ZC,
          ZR (by decide : (1 : Fin 2)≠0),add_zero];exact heq
      rw [if_pos v3] at hz;rw [zU];exact hz
  have hgx : D - a+1≤(zb (wVec a c) (za K 0 f)).toNat:=by
    rw [← Z9 v2] at v0;exact_mod_cast v0
  have hgy : D - c≤(zb (wVec a c) (za K 1 f)).toNat:=by
    have h1:=X3 v1;rw [← Z9 v4] at h1;exact_mod_cast h1
  have hb:=Qc a c (by omega) (by omega) hf hdx hdy (by omega) (by omega)
  exact (Zv hgx hgy).trans hb
lemma X5 {a c D M : ℕ} (ha : 1≤a) (hc : 1≤c) (hS : a+c≤D)
    (hM : (D - a)*(D - c)≤a*c*M) :
    1≤M∧(2 : ℝ) / (1+zy (M : ℝ))≤(a+c : ℝ) / (D : ℝ):=by
  have hM1 : 1≤M:=by
    have h1 : c*a≤(D - a)*(D - c):=Zv (by omega) (by omega)
    have h2 : a*c*1≤a*c*M:=by nlinarith
    exact y8 h2 (Z2 ha hc)
  refine ⟨hM1,?_⟩
  have v0 : (0 : ℝ)<(D : ℝ):=by exact_mod_cast (by omega : 0<D)
  have v2 : (0 : ℝ)<(a : ℝ)*(c : ℝ):=by exact_mod_cast Z2 ha hc
  have v3 : (0 : ℝ)<1+zy (M : ℝ):=by positivity
  rw [div_le_div_iff₀ v3 v0]
  have v1 : (0 : ℝ)≤2*(D : ℝ) - ((a : ℝ)+(c : ℝ)):=by
    have : (a : ℝ)+(c : ℝ)≤(D : ℝ):=by exact_mod_cast hS
    linarith
  suffices hsq : (2*(D : ℝ) - ((a : ℝ)+(c : ℝ)))^2≤((a : ℝ)+(c : ℝ))^2*(M : ℝ) by
    have hsqrt : 2*(D : ℝ) - ((a : ℝ)+(c : ℝ))≤((a : ℝ)+(c : ℝ))*zy (M : ℝ):=by
      have h1 : (2*(D : ℝ) - ((a : ℝ)+(c : ℝ)))^2≤(((a : ℝ)+(c : ℝ))*zy (M : ℝ))^2:=by
        rw [mul_pow,z0u (y6 M)];exact hsq
      have v5 : (0 : ℝ)≤((a : ℝ)+(c : ℝ))*zy (M : ℝ):=by positivity
      nlinarith [v1,v5]
    linarith
  have hMR : ((D : ℝ) - (a : ℝ))*((D : ℝ) - (c : ℝ))≤(a : ℝ)*(c : ℝ)*(M : ℝ):=by
    have h1 : ((D - a : ℕ) : ℝ)=(D : ℝ) - (a : ℝ):=Za (by omega)
    have h2 : ((D - c : ℕ) : ℝ)=(D : ℝ) - (c : ℝ):=Za (by omega)
    rw [← h1,← h2];exact_mod_cast hM
  have hid : ((a : ℝ)+(c : ℝ))^2*(((D : ℝ) - (a : ℝ))*((D : ℝ) - (c : ℝ))) -
      (a : ℝ)*(c : ℝ)*(2*(D : ℝ) - ((a : ℝ)+(c : ℝ)))^2 =
      ((a : ℝ) - (c : ℝ))^2*(D : ℝ)*((D : ℝ) - (a : ℝ) - (c : ℝ)):=by ring
  have hge0 : (0 : ℝ)≤((a : ℝ) - (c : ℝ))^2*(D : ℝ)*((D : ℝ) - (a : ℝ) - (c : ℝ)):=by
    have : (a : ℝ)+(c : ℝ)≤(D : ℝ):=by exact_mod_cast hS
    exact mul_nonneg (mul_nonneg (sq_nonneg _) v0.le) (by linarith)
  have v4 : (a : ℝ)*(c : ℝ)*(2*(D : ℝ) - ((a : ℝ)+(c : ℝ)))^2 ≤
      (a : ℝ)*(c : ℝ)*(((a : ℝ)+(c : ℝ))^2*(M : ℝ)):=by
    have hstep1 : (a : ℝ)*(c : ℝ)*(2*(D : ℝ) - ((a : ℝ)+(c : ℝ)))^2 ≤
        ((a : ℝ)+(c : ℝ))^2*(((D : ℝ) - (a : ℝ))*((D : ℝ) - (c : ℝ))):=by linarith
    have hstep2 : ((a : ℝ)+(c : ℝ))^2*(((D : ℝ) - (a : ℝ))*((D : ℝ) - (c : ℝ))) ≤
        ((a : ℝ)+(c : ℝ))^2*((a : ℝ)*(c : ℝ)*(M : ℝ)) :=
      mul_le_mul_of_nonneg_left hMR (sq_nonneg _)
    linarith
  exact le_of_mul_le_mul_left v4 v2
lemma X6 {K : Type} [Field K] {f : S2 K}
    [Module.Finite K (U2 f)] :
    ∃ d : Fin 2 →₀ ℕ,d 1≤1∧z5 d f≠0:=by
  by_contra v0;push Not at v0
  have v1 : ∀ g ∈ U3 f,∀ k : ℕ,z5 (q0 k 0) g=0:=by
    intro g hg;rw [U3] at hg
    refine Y8 (p:=fun x _=>∀ k : ℕ,z5 (q0 k 0) x=0) ?_ ?_ ?_ ?_ hg
    . rintro _ ⟨i,rfl⟩ k
      rw [zU];have hle : ((q0 k 0+z9 i (1 : ℕ)) : Fin 2 →₀ ℕ) 1≤1:=by fin_cases i <;> simp [q0]
      rw [v0 _ hle,zero_mul]
    . intro k;simp
    . intro x y _ _ hx hy k;rw [map_add,hx k,hy k,add_zero]
    . intro r x _ hx k
      rw [smul_eq_mul,ZJ]
      refine zl fun pq hpq=>?_
      have v5:=HasAntidiagonal.mem_antidiagonal.mp hpq
      have h1 : pq.1 1+pq.2 1=0:=by
        have:=congrArg (fun e=>e 1) v5;simpa using this
      have v2 : pq.2=q0 (pq.2 0) 0:=by
        have v4 : pq.2 1=0:=by omega
        conv_lhs=>rw [q1 pq.2,v4]
      rw [v2,hx (pq.2 0),mul_zero]
  let N:=z8 K (U2 f);have hN : qz K^N≤U3 f:=qJ (I:=U3 f)
  have v3 : (z2 (0 : Fin 2) : S2 K) ∈ qz K :=
    qC.mpr (by simp)
  have hX0 : (z2 (0 : Fin 2) : S2 K)^N ∈ U3 f :=
    hN (YG v3 N)
  have hz:=v1 _ hX0 N
  rw [z2,zM,one_pow,zu,
      if_pos (by ext k;fin_cases k <;> simp [q0])] at hz
  exact one_ne_zero hz
lemma X7 {K : Type} [Field K] {f : S2 K}
    [Module.Finite K (U2 f)] :
    ∃ d : Fin 2 →₀ ℕ,d 0≤1∧z5 d f≠0:=by
  let Φ:=U5.swap K
  haveI : Module.Finite K (U2 (Φ.toAlgEquiv f)):=(Φ.module_finite_iff f).mpr inferInstance
  obtain ⟨d,hd1,hne⟩:=X6 (f:=Φ.toAlgEquiv f);rw [U5.coeff_swap] at hne;exact ⟨q0 (d 1) (d 0),by simpa using hd1,hne⟩
lemma X8 {K : Type} [CommSemiring K] (w : Fin 2→ℕ) {A B : S2 K} {d₁ d₂ : ℕ}
    (hA : (d₁ : ENat)≤zb w A)
    (hB : (d₂ : ENat)≤zb w B) :
    ((d₁+d₂ : ℕ) : ENat)≤zb w (A*B):=by
  rw [weightedOrder_ge_iff];intro d hd;rw [ZJ]
  refine zl fun pq hpq=>?_
  have v0:=HasAntidiagonal.mem_antidiagonal.mp hpq
  have hwt : zP w pq.1+zP w pq.2=zP w d:=by
    rw [← map_add,v0]
  by_cases h1 : zP w pq.1<d₁
  . rw [(weightedOrder_ge_iff w A d₁).mp hA pq.1 h1,zero_mul]
  . have h2 : zP w pq.2<d₂:=by omega
    rw [(weightedOrder_ge_iff w B d₂).mp hB pq.2 h2,mul_zero]
lemma X9 {K : Type} [CommSemiring K] (w : Fin 2→ℕ) {A : S2 K} {d : ℕ}
    (hA : (d : ENat)≤zb w A) (k : ℕ) :
    ((k*d : ℕ) : ENat)≤zb w (A^k):=by
  induction k with
  | zero=>simp
  | succ k ih =>
    rw [pow_succ,yL];exact X8 w ih hA
lemma Xa {K : Type} [Field K] {c D : ℕ} (hc : 1≤c)
    {h : S2 K} (hh0 : zq h=0)
    (v0 : ∀ d : Fin 2 →₀ ℕ,d 1≠0→z5 d h=0)
    (v2 : ∀ d : Fin 2 →₀ ℕ,d 0<c→z5 d h=0)
    {f : S2 K} (v9 : (D : ENat)≤zb (wVec 1 c) f) :
    (D : ENat)≤zb (wVec 1 c) ((U5.shear h hh0 v0).toAlgEquiv f):=by
  rw [weightedOrder_ge_iff];intro d hd;rw [weight_wVec,one_mul] at hd;rw [U5.apply_eq];let a:=(U5.shear h hh0 v0).a;let N:=d.degree+2;have v1:=qu (U5.shear h hh0 v0).ha0 f d N (by simp [N])
  rw [v1,yx];let P:=Zz K (q7 2 N) f;have v5 : P=∑ e ∈ P.support,z6 e (z4 e P):=by ext e;simp
  change z5 d (zC a P)=0;rw [v5,map_sum,map_sum]
  have v7 : ((1 : ℕ) : ENat)≤zb (wVec 1 c) (z2 0 : S2 K):=by
    rw [weightedOrder_ge_iff];intro e he;rw [weight_wVec] at he;rw [z2,zu,if_neg];intro h;have:=congrArg (fun x=>x 0) h;simp at this;omega
  have v4 : (c : ENat)≤zb (wVec 1 c) (z2 1+h):=by
    rw [weightedOrder_ge_iff];intro e he;rw [weight_wVec,one_mul] at he;rw [map_add]
    have h1 : z5 e (z2 (1 : Fin 2) : S2 K)=0:=by
      rw [z2,zu,if_neg];intro h;have:=congrArg (fun x=>x 1) h;simp at this;rw [this,mul_one] at he;omega
    have h2 : z5 e h=0:=by
      by_cases he1 : e 1=0
      . exact v2 e (by omega)
      . exact v0 e he1
    rw [h1,h2,add_zero]
  refine zl fun e he=>?_
  have he_wt : D≤e 0+c*e 1:=by
    by_contra hlt;push Not at hlt
    have hce : z4 e P≠0:=ze.mp he;dsimp only [P] at hce;rw [Z5] at hce
    split_ifs at hce with hlt'
    . exact hce ((weightedOrder_ge_iff (wVec 1 c) f D).mp v9 e (by rw [weight_wVec,one_mul];exact hlt))
    . exact hce rfl
  rw [Zr,Zw _ _ (fun _=>pow_zero _),zL,
      xN,Zo]
  have v3 : a 0=z2 0:=rfl;have v8 : a 1=z2 1+h:=rfl;rw [v3,v8]
  have v6 : ((e 0+c*e 1 : ℕ) : ENat) ≤
      zb (wVec 1 c) ((z2 0 : S2 K)^e 0*(z2 1+h)^e 1):=by
    have h1:=X9 (wVec 1 c) v7 (e 0);have h2:=X9 (wVec 1 c) v4 (e 1);have h3:=X8 (wVec 1 c) h1 h2;rwa [mul_one,mul_comm (e 1) c] at h3
  have hz:=(weightedOrder_ge_iff (wVec 1 c) _ _).mp v6 d (by rw [weight_wVec,one_mul];omega)
  rw [hz,mul_zero]
lemma Xb {K : Type} [Field K] {c D : ℕ} (hc : 1≤c)
    {h : S2 K} (hh0 : zq h=0)
    (v0 : ∀ d : Fin 2 →₀ ℕ,d 1≠0→z5 d h=0)
    (vi : ∀ d : Fin 2 →₀ ℕ,d 0<c→z5 d h=0)
    {f : S2 K} (vj : (D : ENat)≤zb (wVec 1 c) f) :
    xS 1 c D ((U5.shear h hh0 v0).toAlgEquiv f) =
      zC ![z0 0,z0 1+z1 (z5 (q0 c 0) h)*z0 0^c]
        (xS 1 c D f):=by
  let η:=z5 (q0 c 0) h
  let σ : P2 K →ₐ[K] P2 K :=
    zC ![z0 0,z0 1+z1 η*z0 0^c]
  have vq : ((1 : ℕ) : ENat)≤zb (wVec 1 c) (z2 0 : S2 K):=by
    rw [weightedOrder_ge_iff];intro e he;rw [weight_wVec] at he;rw [z2,zu,if_neg];intro h';have:=congrArg (fun x=>x 0) h';simp at this;omega
  have v4 : (c : ENat)≤zb (wVec 1 c) (z2 1+h):=by
    rw [weightedOrder_ge_iff];intro e he;rw [weight_wVec,one_mul] at he;rw [map_add]
    have h1 : z5 e (z2 (1 : Fin 2) : S2 K)=0:=by
      rw [z2,zu,if_neg];intro h';have:=congrArg (fun x=>x 1) h';simp at this;rw [this,mul_one] at he;omega
    have h2 : z5 e h=0:=by
      by_cases he1 : e 1=0
      . exact vi e (by omega)
      . exact v0 e he1
    rw [h1,h2,add_zero]
  have va : ZO (wVec 1 c) c (z2 1+h) =
      ((z0 1+z1 η*z0 0^c : P2 K) : S2 K):=by
    ext e
    rw [yj,weight_wVec,one_mul,zw];rw [map_add,y1,Zl]
    have hX1 : z5 e (z2 (1 : Fin 2) : S2 K) =
        z4 e (z0 (1 : Fin 2) : P2 K):=by
      rw [z2,z0,zu,zj]
      by_cases he : e=z9 (1 : Fin 2) 1
      . subst he;simp
      . rw [if_neg he,if_neg (Ne.symm he)]
    have vd : z4 e (z0 (0 : Fin 2)^c : P2 K) =
        if e=q0 c 0 then 1 else 0:=by
      rw [z0,zk,one_pow,zj]
      by_cases h2 : e=q0 c 0
      . subst h2;rw [if_pos (by ext k;fin_cases k <;> simp [q0]),if_pos rfl]
      . rw [if_neg h2,if_neg];intro h1;apply h2;rw [← h1];ext k;fin_cases k <;> simp [q0]
    rw [hX1,vd]
    by_cases hwt : e 0+c*e 1=c
    . rw [if_pos hwt]
      by_cases heq : e=q0 c 0
      . subst heq;simp [η,yZ]
      . rw [if_neg heq,mul_zero,add_zero]
        have vm : e 1=0∨e 1=1:=by
          have : e 1<2:=by nlinarith
          omega
        rcases vm with he1 | he1
        . exfalso;rw [he1,mul_zero,add_zero] at hwt
          exact heq (by rw [q1 e,he1,hwt])
        . rw [v0 e (by omega),add_zero]
    . rw [if_neg hwt]
      by_cases heq : e=q0 c 0
      . exfalso;apply hwt;rw [heq];simp
      . rw [if_neg heq,mul_zero,add_zero]
        symm;rw [yZ,if_neg]
        intro h';apply hwt;rw [← h'];simp
  have hσ_wh : ∀ (P : P2 K),Qy 1 c D P→Qy 1 c D (σ P):=by
    intro P hP;have v3 : P=∑ e ∈ P.support,z6 e (z4 e P):=by ext e;simp
    rw [v3,map_sum]
    have vk : ∀ s : Finset (Fin 2 →₀ ℕ),(∀ e ∈ s,1*e 0+c*e 1=D) →
        Qy 1 c D (∑ e ∈ s,σ (z6 e (z4 e P))):=by
      intro s hs
      induction s using ZZ with
      | empty=>simpa using Qz 1 c D
      | insert e s he ih =>
        rw [y9 he]
        refine QA ?_ (ih fun e' he'=>hs e' (Finset.mem_insert_of_mem he'))
        have hwt:=hs e (Finset.mem_insert_self e s)
        rw [Zr,Zw _ _ (fun _=>pow_zero _),zL,
            Zc]
        simp only [zn,zs]
        have h1 : Qy 1 c (e 0) (z0 0^e 0 : P2 K):=by
          simpa using QG (QE (K:=K) 1 c) (e 0)
        have vn : Qy 1 c c (z0 1+z1 η*z0 0^c : P2 K):=by
          refine QA (QF 1 c) ?_
          simpa using QC (QD 1 c η) (QG (QE (K:=K) 1 c) c)
        have h2 : Qy 1 c (c*e 1) ((z0 1+z1 η*z0 0^c : P2 K)^e 1):=by
          have:=QG vn (e 1);rwa [mul_comm (e 1) c] at this
        have h3:=QC (QD 1 c (z4 e P)) (QC h1 h2);have vo : 0+(e 0+c*e 1)=D:=by omega
        rwa [vo] at h3
    exact vk P.support (fun e he=>hP e (ze.mp he))
  ext d
  rw [xT le_rfl hc]
  by_cases hwt : 1*d 0+c*d 1=D
  . rw [if_pos hwt,U5.apply_eq]
    let N:=d.degree+D+2;have vh:=qu (U5.shear h hh0 v0).ha0 f d N (by simp [N];omega)
    rw [vh,yx];let P:=Zz K (q7 2 N) f;have v3 : P=∑ e ∈ P.support,z6 e (z4 e P):=by ext e;simp
    change z5 d (zC (U5.shear h hh0 v0).a P)=_;rw [v3,map_sum,map_sum]
    have vg : xS 1 c D f =
        ∑ e ∈ P.support.filter (fun e=>e 0+c*e 1=D),z6 e (z4 e P):=by
      ext e
      rw [xT le_rfl hc,Z0];simp_rw [zj]
      have v7 : ∀ e' : Fin 2 →₀ ℕ,e' 0+c*e' 1=D→e'<q7 2 N:=fun e' he' =>
        q8 fun i=>by
          fin_cases i
          . change e' 0<q7 2 N 0;simp only [constExp_apply,N];omega
          . change e' 1<q7 2 N 1;simp only [constExp_apply,N]
            have : e' 1≤c*e' 1:=YV _ hc;omega
      by_cases v2 : 1*e 0+c*e 1=D
      . rw [if_pos v2]
        have vf : e<q7 2 N:=v7 e (by omega)
        have hcP : z4 e P=z5 e f:=by
          dsimp only [P];rw [Z5,if_pos vf]
        by_cases v1 : e ∈ P.support
        . rw [zz e]
          . rw [if_pos rfl,hcP]
          . intro e' _ hne;rw [if_neg hne]
          . intro vr;exact absurd (zc.mpr ⟨v1,by omega⟩) vr
        . rw [← hcP,Zp.mp v1]
          symm;refine zl fun e' he'=>?_
          rw [if_neg (fun (h : e'=e)=>v1 (h ▸ (zc.mp he').1))]
      . rw [if_neg v2]
        symm;refine zl fun e' he'=>?_
        rw [if_neg];intro h;apply v2;rw [← h];have:=(zc.mp he').2;omega
    rw [vg,map_sum,Z0];rw [← z1M P.support (fun e=>e 0+c*e 1=D)]
    have vc : ∑ e ∈ P.support.filter (fun e=>¬ e 0+c*e 1=D),
        z5 d (zC (U5.shear h hh0 v0).a
          (z6 e (z4 e P)))=0:=by
      refine zl fun e he=>?_
      have ⟨v1,hne⟩:=zc.mp he
      have hge : D≤e 0+c*e 1:=by
        by_contra hlt;push Not at hlt
        have hce : z4 e P≠0:=ze.mp v1;dsimp only [P] at hce;rw [Z5] at hce
        split_ifs at hce with hlt'
        . exact hce ((weightedOrder_ge_iff (wVec 1 c) f D).mp vj e (by rw [weight_wVec,one_mul];exact hlt))
        . exact hce rfl
      have hgt : D<e 0+c*e 1:=lt_of_le_of_ne hge (Ne.symm hne)
      rw [Zr,Zw _ _ (fun _=>pow_zero _),zL,
          xN,Zo]
      have v6 : (U5.shear h hh0 v0).a 0=z2 0:=rfl;have ve : (U5.shear h hh0 v0).a 1=z2 1+h:=rfl;rw [v6,ve]
      have vp : ((e 0+c*e 1 : ℕ) : ENat) ≤
          zb (wVec 1 c) ((z2 0 : S2 K)^e 0*(z2 1+h)^e 1):=by
        have h1:=X9 (wVec 1 c) vq (e 0);have h2:=X9 (wVec 1 c) v4 (e 1);have h3:=X8 (wVec 1 c) h1 h2;rwa [mul_one,mul_comm (e 1) c] at h3
      rw [(weightedOrder_ge_iff (wVec 1 c) _ _).mp vp d (by rw [weight_wVec,one_mul];omega),mul_zero]
    rw [vc,add_zero]
    refine zp rfl fun e he=>?_
    have v2 : e 0+c*e 1=D:=(zc.mp he).2
    rw [Zr,Zw _ _ (fun _=>pow_zero _),zL,
        xN,Zo]
    rw [Zr,Zw _ _ (fun _=>pow_zero _),zL,
        Zc,Zl]
    congr 1
    simp only [U5.shear,zn,zs]
    have vl : (z2 (0 : Fin 2) : S2 K)^e 0=ZE (q0 (e 0) 0) 1:=by
      simpa using xR (K:=K) (e 0) 0
    have v8 : (z0 (0 : Fin 2) : P2 K)^e 0=z6 (q0 (e 0) 0) 1:=by
      rw [z0,zk,one_pow];apply congrArg (fun x=>z6 x (1 : K));ext k;fin_cases k <;> simp [q0]
    rw [vl,v8,xQ,zZ]
    split_ifs with hle
    . rw [one_mul]
      have vb : zP (wVec 1 c) (d - q0 (e 0) 0)=e 1*c:=by
        have h0 : (d - q0 (e 0) 0) 0=d 0 - e 0:=by simp [q0]
        have h1 : (d - q0 (e 0) 0) 1=d 1:=by simp [q0]
        have v9 : e 0≤d 0:=by have:=hle 0;simpa using this
        have v5 : d 0 - e 0+e 0=d 0:=zi v9;rw [weight_wVec,h0,h1];nlinarith only [hwt,v2,v5]
      rw [qo (wVec 1 c) v4 (e 1) _ vb,va,
          ← yh,zw]
    . rfl
  . rw [if_neg hwt]
    symm
    by_contra hne
    exact hwt (hσ_wh (xS 1 c D f) (xU le_rfl hc f) d hne)
lemma Xc {K : Type} [Field K] [IsAlgClosed K] {a c D : ℕ}
    (ha : 1≤a) (hc : 1≤c) (vb : ZX a c)
    {g : P2 K} (vl : g≠0) (v9 : Qy a c D g) :
    ∃ (κ : K) (α β r : ℕ) (η : Fin r→K) (d : Fin r→ℕ),
      κ≠0∧(∀ i,η i≠0)∧Zj η∧(∀ i,1≤d i) ∧
      D=a*α+c*β+a*c*∑ i : Fin r,d i ∧
      g=z1 κ*z0 0^α*z0 1^β *
        ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i:=by
  classical
  have v6 : g.support.Nonempty:=Zm.mpr vl;let α : ℕ:=(g.support.image fun e=>e 0).min' (v6.image _);let β : ℕ:=(g.support.image fun e=>e 1).min' (v6.image _)
  have hα_le : ∀ e ∈ g.support,α≤e 0:=fun e he =>
    Y6 _ _ (ZY _ he)
  have hβ_le : ∀ e ∈ g.support,β≤e 1:=fun e he =>
    Y6 _ _ (ZY _ he)
  obtain ⟨e_α,he_α_mem,he_α_eq⟩:=yb.mp (Yu _ (v6.image (fun e=>e 0)));obtain ⟨e_β,he_β_mem,he_β_eq⟩:=yb.mp (Yu _ (v6.image (fun e=>e 1)));let g₀ : P2 K:=∑ e ∈ g.support,z6 (q0 (e 0 - α) (e 1 - β)) (z4 e g)
  have vc : g=z0 0^α*z0 1^β*g₀:=by
    ext d
    have hX : (z0 (0 : Fin 2)^α*z0 1^β : P2 K)=z6 (q0 α β) 1:=by
      rw [z0,z0,zk,zk,
          zK,one_pow,one_pow,one_mul]
      apply congrArg (fun x=>z6 x (1 : K));ext k;fin_cases k <;> simp [q0]
    rw [hX,zZ]
    split_ifs with hle
    . rw [one_mul];dsimp only [g₀];rw [Z0]
      simp_rw [zj];have hle0 : α≤d 0:=by have:=hle 0;simpa using this
      have hle1 : β≤d 1:=by have:=hle 1;simpa using this
      by_cases v2 : d ∈ g.support
      . rw [zz d]
        . rw [if_pos (by ext k;fin_cases k <;> simp [q0])]
        . intro e he hne;rw [if_neg];intro h;apply hne
          have h0:=congrArg (fun f=>f 0) h;have h1:=congrArg (fun f=>f 1) h;simp only [mkExp_zero,mkExp_one,yo] at h0 h1;have hαe:=hα_le e he;have hβe:=hβ_le e he;rw [q1 e,q1 d];congr 1 <;> omega
        . intro h;exact absurd v2 h
      . rw [Zp.mp v2]
        symm;refine zl fun e he=>?_
        rw [if_neg];intro h;apply v2;have h0:=congrArg (fun f=>f 0) h;have h1:=congrArg (fun f=>f 1) h;simp only [mkExp_zero,mkExp_one,yo] at h0 h1;have hαe:=hα_le e he;have hβe:=hβ_le e he;have heq : e=d:=by rw [q1 e,q1 d];congr 1 <;> omega
        rwa [← heq]
    . by_contra hne
      have v2 : d ∈ g.support:=ze.mpr hne;apply hle;intro k;fin_cases k <;> simp [q0,hα_le d v2,hβ_le d v2]
  have v7₀ : ∀ e : Fin 2 →₀ ℕ,z4 e g₀=z4 (q0 (e 0+α) (e 1+β)) g:=by
    intro e;have h1:=congrArg (z4 (q0 (e 0+α) (e 1+β))) vc
    have hX : (z0 (0 : Fin 2)^α*z0 1^β : P2 K)=z6 (q0 α β) 1:=by
      rw [z0,z0,zk,zk,
          zK,one_pow,one_pow,one_mul]
      apply congrArg (fun x=>z6 x (1 : K));ext k;fin_cases k <;> simp [q0]
    have vx : q0 α β≤q0 (e 0+α) (e 1+β):=fun k=>by fin_cases k <;> simp [q0]
    rw [hX,zZ,if_pos vx,one_mul] at h1
    have vr : q0 (e 0+α) (e 1+β) - q0 α β=e:=by
      ext k;fin_cases k <;> simp [q0]
    rw [vr] at h1;exact h1.symm
  have vsα:=v9 e_α (ze.mp he_α_mem);have vsβ:=v9 e_β (ze.mp he_β_mem)
  have hαβ_le : a*α+c*β≤D:=by
    have h1 : α≤e_β 0:=hα_le e_β he_β_mem;have h2 : e_β 1=β:=he_β_eq;nlinarith
  let D₀:=D - (a*α+c*β)
  have hg₀_hom : Qy a c D₀ g₀:=by
    intro e he;rw [v7₀] at he;have hwt:=v9 _ he;simp only [mkExp_zero,mkExp_one] at hwt;have va : a*(e 0+α)+c*(e 1+β)=(a*e 0+c*e 1)+(a*α+c*β):=by ring
    dsimp only [D₀];omega
  have vn : z4 (q0 0 (e_α 1 - β)) g₀≠0:=by
    rw [v7₀];have hβle:=hβ_le e_α he_α_mem;have hα_eq : e_α 0=α:=he_α_eq
    have heq : q0 (0+α) (e_α 1 - β+β)=e_α:=by
      rw [zero_add,zi hβle,← hα_eq,← q1 e_α]
    rw [mkExp_zero,mkExp_one,heq];exact ze.mp he_α_mem
  have vj : z4 (q0 (e_β 0 - α) 0) g₀≠0:=by
    rw [v7₀];have hαle:=hα_le e_β he_β_mem;have hβ_eq : e_β 1=β:=he_β_eq
    have heq : q0 (e_β 0 - α+α) (0+β)=e_β:=by
      rw [zero_add,zi hαle,← hβ_eq,← q1 e_β]
    rw [mkExp_zero,mkExp_one,heq];exact ze.mp he_β_mem
  have hD₀_c : c*(e_α 1 - β)=D₀:=by
    have:=hg₀_hom _ vn;simpa using this
  have hD₀_a : a*(e_β 0 - α)=D₀:=by
    have:=hg₀_hom _ vj;simpa using this
  have vB : a*c ∣ D₀:=vb.mul_dvd_of_dvd_of_dvd ⟨e_β 0 - α,hD₀_a.symm⟩ ⟨e_α 1 - β,hD₀_c.symm⟩;obtain ⟨M,hD₀_eq⟩:=vB
  have heα_val : e_α 1 - β=a*M:=by
    apply mul_left_cancel₀ (by omega : c≠0)
    rw [hD₀_c,hD₀_eq];ring
  have heβ_val : e_β 0 - α=c*M:=by
    apply mul_left_cancel₀ (by omega : a≠0)
    rw [hD₀_a,hD₀_eq];ring
  let v0 : ℕ→K:=fun k=>z4 (q0 (c*(M - k)) (a*k)) g₀;let q : Polynomial K:=∑ k ∈ zT (M+1),Zb (v0 k)*zv^k
  have v5 : ∀ k : ℕ,q.coeff k=if k≤M then v0 k else 0:=fun k=>by
    dsimp only [q];rw [z1d];simp_rw [z0e,z1e]
    by_cases hk : k≤M
    . rw [if_pos hk,zz k]
      . simp
      . intro j _ hne;rw [if_neg (Ne.symm hne),mul_zero]
      . intro v4;exact absurd (zV.mpr (by omega)) v4
    . rw [if_neg hk]
      refine zl fun j hj=>?_
      have hjM : j≤M:=by have:=zV.mp hj;omega
      rw [if_neg (by omega),mul_zero]
  have v8 : v0 M≠0:=by
    dsimp only [v0];rwa [Nat.sub_self,mul_zero,← heα_val]
  have vm : v0 0≠0:=by
    dsimp only [v0];rwa [Yc,mul_zero,← heβ_val]
  have vg : q.natDegree=M:=by
    apply le_antisymm
    . rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk;rw [v5,if_neg (by omega)]
    . exact Polynomial.le_natDegree_of_ne_zero (by rw [v5,if_pos le_rfl];exact v8)
  have vf : q.leadingCoeff=v0 M:=by
    rw [z1A,vg,v5,if_pos le_rfl]
  have vt : q.eval 0=v0 0:=by
    rw [← Polynomial.coeff_zero_eq_eval_zero,v5,if_pos (Z4 M)]
  have vh:=Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits q)).symm
  rw [vf] at vh;let v1 : Finset K:=q.roots.toFinset;let r:=v1.card;let v3 : Fin r ≃ v1:=(Finset.equivFin v1).symm;let η : Fin r→K:=fun i=>(v3 i).val;let d : Fin r→ℕ:=fun i=>q.roots.count (η i);have hη_inj : Zj η:=fun i j hij=>v3.injective (Subtype.ext hij)
  have hη_ne : ∀ i : Fin r,η i≠0:=fun i h0=>by
    have v2 : (0 : K) ∈ q.roots:=h0 ▸ YO.mp (v3 i).prop;have ve:=(z0o (fun hz=>v8 (by rw [← vf,hz,Polynomial.leadingCoeff_zero]))).mp v2
    rw [Polynomial.IsRoot.def,vt] at ve;exact vm ve
  have vq : ∀ i : Fin r,1≤d i:=fun i =>
    Multiset.count_pos.mpr (YO.mp (v3 i).prop)
  have vd : ∑ i : Fin r,d i=M:=by
    have h1 : ∑ i : Fin r,d i=∑ x ∈ v1,q.roots.count x:=by
      dsimp only [d,η];rw [← Finset.sum_coe_sort v1 (fun x=>q.roots.count x)];exact Fintype.sum_equiv v3 _ _ (fun _=>rfl)
    rw [h1,Multiset.toFinset_sum_count_eq,← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits q),vg]
  have vA : q=Zb (v0 M)*∏ i : Fin r,(zv - Zb (η i))^d i:=by
    rw [← vh]
    congr 1
    have vo : (q.roots.map fun a=>zv - Zb a).prod =
        ∏ x ∈ v1,(zv - Zb x)^q.roots.count x:=by
      have h1 : q.roots=v1.val.bind (fun x=>Multiset.replicate (q.roots.count x) x):=by
        ext x
        rw [Multiset.count_bind];simp only [Multiset.count_replicate];change q.roots.count x=∑ y ∈ v1,if y=x then q.roots.count y else 0
        by_cases hx : x ∈ v1
        . rw [zz x]
          . simp
          . intro y _ hne;exact if_neg hne
          . intro v4;exact absurd hx v4
        . rw [Multiset.count_eq_zero.mpr (by simpa [v1] using hx)]
          symm;refine zl fun y hy=>if_neg (fun (h : y=x)=>hx (h ▸ hy))
      conv_lhs=>rw [h1,Multiset.map_bind,Multiset.prod_bind]
      simp [Multiset.map_replicate,Multiset.prod_replicate]
    rw [vo];dsimp only [d,η];rw [← Finset.prod_coe_sort v1 (fun x=>(zv - Zb x)^q.roots.count x)];exact (Fintype.prod_equiv v3 _ _ (fun _=>rfl)).symm
  have hg₀_eq_sum : g₀=∑ k ∈ zT (M+1),
      z1 (v0 k)*(z0 0^c)^(M - k)*(z0 1^a)^k:=by
    ext e
    have vw : ∀ k ∈ zT (M+1),
        z4 e (z1 (v0 k)*(z0 0^c)^(M - k)*(z0 1^a)^k) =
          if e=q0 (c*(M - k)) (a*k) then v0 k else 0:=fun k _=>by
      have vz : (z1 (v0 k)*(z0 (0 : Fin 2)^c)^(M - k)*(z0 1^a)^k : P2 K) =
          z6 (q0 (c*(M - k)) (a*k)) (v0 k):=by
        rw [← pow_mul,← pow_mul,z0,z0,zk,
            zk,mul_assoc,zK,Zd,
            one_pow,one_pow,mul_one,mul_one]
        apply congrArg (fun x=>z6 x (v0 k))
        ext s;fin_cases s <;> simp [q0]
      rw [vz,zj]
      by_cases h2 : e=q0 (c*(M - k)) (a*k)
      . subst h2;rfl
      . rw [if_neg (Ne.symm h2),if_neg h2]
    conv_rhs=>rw [Z0,zp rfl vw]
    by_cases hce : z4 e g₀=0
    . rw [hce];symm;refine zl fun k _=>?_
      split_ifs with heq
      . subst heq;exact hce
      . rfl
    . have hwt:=hg₀_hom e hce
      rw [hD₀_eq] at hwt;have hwt' : a*e 0+c*e 1=a*(c*M):=by rw [← mul_assoc];exact hwt
      have vp : a ∣ e 1:=by
        have h1 : a ∣ c*e 1:=⟨c*M - e 0,by
          have : a*e 0≤a*(c*M):=by omega
          have : a*(c*M - e 0)=a*(c*M) - a*e 0:=Z6 a (c*M) (e 0)
          omega⟩
        exact vb.dvd_of_dvd_mul_left h1
      obtain ⟨k,hk⟩:=vp
      have hkM : k≤M:=by
        have : a*c*k≤a*c*M:=by nlinarith only [hwt,hk]
        exact y8 this (Z2 ha hc)
      have he0 : e 0=c*(M - k):=by
        have h1 : a*e 0=a*(c*(M - k)):=by
          rw [Z6,Z6];have h3 : a*(c*k)=c*e 1:=by rw [hk];ring
          omega
        exact z00 ha h1
      have vi : e=q0 (c*(M - k)) (a*k):=by rw [q1 e,he0,hk]
      rw [zz k]
      . rw [if_pos vi];dsimp only [v0];rw [← vi]
      . intro j _ hne;rw [if_neg];intro h
        have h1:=congrArg (fun x=>x 1) h;simp at h1;rw [hk] at h1;exact hne (z00 ha h1).symm
      . intro v4;exact absurd (zV.mpr (by omega)) v4
  have hg₀_prod : g₀=z1 (v0 M) *
      ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i:=by
    let F:=FractionRing (P2 K);let ι : P2 K →+* F:=algebraMap (P2 K) F;have hι_inj : Zj ι:=IsFractionRing.injective (P2 K) F;apply hι_inj;let A : P2 K:=z0 1^a;let B : P2 K:=z0 0^c;have vv : B≠0:=pow_ne_zero c (zH (0 : Fin 2));have hιB : ι B≠0:=fun h0=>vv (hι_inj (by rw [h0,map_zero]))
    let t : F:=ι A / ι B;have vC:=congrArg (YQ (ι.comp z1) t) vA;have va:=congrArg (fun x=>x*ι B^M) vC
    have vk : YQ (ι.comp z1) t q*ι B^M=ι g₀:=by
      rw [hg₀_eq_sum,map_sum];dsimp only [q];rw [Polynomial.eval₂_finsetSum,z0n]
      refine zp rfl fun k hk=>?_
      have hkM : k≤M:=by have:=zV.mp hk;omega
      rw [z1N,YR,z1C,Yj,
          map_mul,map_mul]
      dsimp only [t,A,B];rw [div_pow]
      have hBM : ι (z0 0^c)^M=ι (z0 0^c)^(M - k)*ι (z0 0^c)^k:=by
        rw [← pow_add,zi hkM]
      rw [hBM];have vy : ι (z0 0^c)^k≠0:=pow_ne_zero k hιB
      calc ι (z1 (v0 k))*(ι (z0 1^a)^k / ι (z0 0^c)^k) *
            (ι (z0 0^c)^(M - k)*ι (z0 0^c)^k)
          = ι (z1 (v0 k))*ι (z0 0^c)^(M - k) *
            ((ι (z0 1^a)^k / ι (z0 0^c)^k)*ι (z0 0^c)^k):=by ring
        _=ι (z1 (v0 k))*ι ((z0 0^c)^(M - k))*ι ((z0 1^a)^k):=by
            rw [div_mul_cancel₀ _ vy,← map_pow,← map_pow]
    have vu : YQ (ι.comp z1) t
          (Zb (v0 M)*∏ i : Fin r,(zv - Zb (η i))^d i)*ι B^M =
        ι (z1 (v0 M)*∏ i : Fin r,(A - z1 (η i)*B)^d i):=by
      rw [z1N,YR,z1D,Yj,
          map_mul,map_prod,mul_assoc]
      congr 1
      have hBM : ι B^M=∏ i : Fin r,ι B^d i:=by rw [← vd,Finset.prod_pow_eq_pow_sum]
      rw [hBM,← Yk]
      refine zX rfl fun i _=>?_
      rw [Polynomial.eval₂_pow,z1B,z1E,YR,
          Yj,← mul_pow,map_pow ι (A - z1 (η i)*B) (d i)]
      congr 1
      dsimp only [t];rw [sub_mul,div_mul_cancel₀ _ hιB,map_sub,map_mul]
    rw [vk,vu] at va;exact va
  refine ⟨v0 M,α,β,r,η,d,v8,hη_ne,hη_inj,vq,?_,?_⟩
  . rw [vd,← hD₀_eq];omega
  . rw [vc,hg₀_prod];ring
lemma Xd {K : Type} [Field K] {f : S2 K}
    (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)] :
    ∃ (v0 : Finset (ℕ × ℕ)) (p_bot p_top : ℕ × ℕ),
      (∀ ij ∈ v0,z5 (q0 ij.1 ij.2) f≠0∧2≤ ij.1+ij.2) ∧
      p_bot ∈ v0∧p_bot.2≤1 ∧
      p_top ∈ v0∧p_top.1≤1 ∧
      (∀ a c : ℕ,1≤a→1≤c→∀ d : Fin 2 →₀ ℕ,z5 d f≠0 →
        ∃ ij ∈ v0,a*ij.1+c*ij.2≤a*d 0+c*d 1 ∧
          ((d 0,d 1) ∉ v0→a*ij.1+c*ij.2<a*d 0+c*d 1)):=by
  classical
  have v5 : ∃ j : ℕ,∃ i : ℕ,z5 (q0 i j) f≠0:=by
    obtain ⟨d,_,hc⟩:=X6 (f:=f);exact ⟨d 1,d 0,by rwa [← q1 d]⟩
  let v1:=yM v5
  have vi : v1≤1:=by
    obtain ⟨d,hd1,hc⟩:=X6 (f:=f);exact (Ym v5 ⟨d 0,by rwa [← q1 d]⟩).trans hd1
  have v9 : ∃ i : ℕ,z5 (q0 i v1) f≠0:=yv v5;let v3:=yM v9;have vd : z5 (q0 v3 v1) f≠0:=yv v9
  have vb : ∀ d : Fin 2 →₀ ℕ,z5 d f≠0→v1≤d 1:=fun d hc =>
    Ym v5 ⟨d 0,by rwa [← q1 d]⟩
  have v6 : ∃ i : ℕ,∃ j : ℕ,z5 (q0 i j) f≠0:=by
    obtain ⟨d,_,hc⟩:=X7 (f:=f);exact ⟨d 0,d 1,by rwa [← q1 d]⟩
  let v2:=yM v6
  have vh : v2≤1:=by
    obtain ⟨d,hd0,hc⟩:=X7 (f:=f);exact (Ym v6 ⟨d 1,by rwa [← q1 d]⟩).trans hd0
  have v8 : ∃ j : ℕ,z5 (q0 v2 j) f≠0:=yv v6;let v4:=yM v8;have vg : z5 (q0 v2 v4) f≠0:=yv v8
  have vc : ∀ d : Fin 2 →₀ ℕ,z5 d f≠0→v2≤d 0:=fun d hc =>
    Ym v6 ⟨d 1,by rwa [← q1 d]⟩
  let v0 : Finset (ℕ × ℕ) :=
    (zT (v3+1) ×ˢ zT (v4+1)).filter
      (fun ij=>z5 (q0 ij.1 ij.2) f≠0)
  have va : (v3,v1) ∈ v0:=by
    rw [zc,ZS,zV,zV]
    have hj_le_top : v1≤v4:=by
      have:=vb (q0 v2 v4) vg;simpa using this
    exact ⟨⟨by omega,by omega⟩,vd⟩
  have vf : (v2,v4) ∈ v0:=by
    rw [zc,ZS,zV,zV]
    have hi_le_bot : v2≤v3:=by
      have:=vc (q0 v3 v1) vd;simpa using this
    exact ⟨⟨by omega,by omega⟩,vg⟩
  refine ⟨v0,(v3,v1),(v2,v4),?_,va,vi,vf,vh,?_⟩
  . intro ij hij
    have hc:=(zc.mp hij).2
    refine ⟨hc,?_⟩
    by_contra hlt;push Not at hlt
    exact hc (coeff_eq_zero_of_mem_m_sq hf (d:=q0 ij.1 ij.2) (by simp;omega))
  . intro a c ha hc d hcd
    by_cases v7 : (d 0,d 1) ∈ v0
    . exact ⟨(d 0,d 1),v7,le_rfl,fun hn=>absurd v7 hn⟩
    . have ve : ¬ (d 0<v3+1∧d 1<v4+1):=by
        intro ⟨h0,h1⟩;apply v7;rw [zc,ZS,zV,zV];exact ⟨⟨h0,h1⟩,by rwa [← q1 d]⟩
      rw [not_and_or] at ve
      rcases ve with h0 | h1
      . push Not at h0
        have hj:=vb d hcd
        refine ⟨(v3,v1),va,by nlinarith,fun _=>by nlinarith⟩
      . push Not at h1
        have hi:=vc d hcd
        refine ⟨(v2,v4),vf,by nlinarith,fun _=>by nlinarith⟩
set_option maxHeartbeats 800000 in
theorem Xe {K : Type} [Field K] {f : S2 K}
    (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)] :
    (∃ (a c t : ℕ) (κ : K),1≤a∧1≤c∧1≤t∧κ≠0 ∧
      (((a+c)*t : ℕ) : ENat)≤zb (wVec a c) f ∧
      xS a c ((a+c)*t) f=z1 κ*(z0 0*z0 1)^t) ∨
    (∃ (a c D i₁ j₁ i₂ j₂ : ℕ),1≤a∧1≤c∧ZX a c∧a+c≤D ∧
      (D : ENat)≤zb (wVec a c) f ∧
      j₁< i₁∧i₂<j₂∧a*i₁+c*j₁=D∧a*i₂+c*j₂=D ∧
      z5 (q0 i₁ j₁) f≠0∧z5 (q0 i₂ j₂) f≠0):=by
  classical
  obtain ⟨S_box,p_bot,p_top,v2,ve,hbot_y,vd,htop_x,vI⟩ :=
    Xd hf
  let vx : ℕ × ℕ→ℚ:=fun ij=>(ij.1 : ℚ)
  let v1 : (ℕ × ℕ) × (ℕ × ℕ)→ℚ:=fun pq =>
    (((pq.1.1 : ℚ)*(pq.2.2 : ℚ) - (pq.1.2 : ℚ)*(pq.2.1 : ℚ)) /
     (((pq.1.1 : ℚ) - (pq.1.2 : ℚ))+((pq.2.2 : ℚ) - (pq.2.1 : ℚ))))
  let vo:=S_box.filter (fun ij=>ij.1=ij.2);let v3:=S_box.filter (fun ij=>ij.2< ij.1);let v5:=S_box.filter (fun ij=>ij.1< ij.2);let V3:=v3 ×ˢ v5;let vk : Finset ℚ:=vo.image vx ∪ V3.image v1
  have V8 : vk.Nonempty:=by
    by_cases h1 : p_bot.1=p_bot.2
    . exact ⟨vx p_bot,z0v _ (ZY _ (zc.mpr ⟨ve,h1⟩))⟩
    . by_cases h2 : p_top.1=p_top.2
      . exact ⟨vx p_top,z0v _ (ZY _ (zc.mpr ⟨vd,h2⟩))⟩
      . have vD:=(v2 p_bot ve).2
        have vJ:=(v2 p_top vd).2;have hb : p_bot ∈ v3:=zc.mpr ⟨ve,by omega⟩
        have ht : p_top ∈ v5:=zc.mpr ⟨vd,by omega⟩
        exact ⟨v1 (p_bot,p_top),
          z1O _ (ZY _ (ZS.mpr ⟨hb,ht⟩))⟩
  let δ : ℚ:=vk.min' V8
  have hδ_le_diag : ∀ ij ∈ vo,(ij.1 : ℚ) ≥ δ:=fun ij hij =>
    Y6 vk _ (z0v _ (ZY _ hij))
  have hδ_le_pair : ∀ p ∈ v3,∀ q ∈ v5,v1 (p,q) ≥ δ:=fun p hp q hq =>
    Y6 vk _ (z1O _ (ZY _ (ZS.mpr ⟨hp,hq⟩)))
  have Vt : ∀ p ∈ v3,∀ q ∈ v5,(1 : ℚ)≤v1 (p,q):=by
    intro p hp q hq;have Vx:=(v2 p (zc.mp hp).1).2;have Vp:=(v2 q (zc.mp hq).1).2;have va : p.2<p.1:=(zc.mp hp).2;have vc : q.1<q.2:=(zc.mp hq).2;dsimp only [v1]
    have vi : (0 : ℚ)<((p.1 : ℚ) - (p.2 : ℚ))+((q.2 : ℚ) - (q.1 : ℚ)):=by
      have h1 : (p.2 : ℚ)<(p.1 : ℚ):=by exact_mod_cast va
      have h2 : (q.1 : ℚ)<(q.2 : ℚ):=by exact_mod_cast vc
      linarith
    rw [le_div_iff₀ vi];have h1 : (2 : ℚ)≤(p.1 : ℚ)+(p.2 : ℚ):=by exact_mod_cast Vx
    have h2 : (2 : ℚ)≤(q.1 : ℚ)+(q.2 : ℚ):=by exact_mod_cast Vp
    have h3 : (p.2 : ℚ)<(p.1 : ℚ):=by exact_mod_cast va
    have h4 : (q.1 : ℚ)<(q.2 : ℚ):=by exact_mod_cast vc
    nlinarith
  have Vz : ∀ p ∈ v3,∀ q ∈ v5,
      p.1≤q.1→(p.1 : ℚ)≤v1 (p,q):=by
    intro p hp q hq hle;have va : (p.2 : ℚ)<(p.1 : ℚ):=by exact_mod_cast (zc.mp hp).2
    have vc : (q.1 : ℚ)<(q.2 : ℚ):=by exact_mod_cast (zc.mp hq).2
    have vj : (p.1 : ℚ)≤(q.1 : ℚ):=by exact_mod_cast hle
    dsimp only [v1];rw [le_div_iff₀ (by linarith)]
    nlinarith
  have V5 : ∀ p ∈ v3,∀ q ∈ v5,
      q.1<p.1→v1 (p,q)<(p.1 : ℚ):=by
    intro p hp q hq hlt;have va : (p.2 : ℚ)<(p.1 : ℚ):=by exact_mod_cast (zc.mp hp).2
    have vc : (q.1 : ℚ)<(q.2 : ℚ):=by exact_mod_cast (zc.mp hq).2
    have vY : (q.1 : ℚ)<(p.1 : ℚ):=by exact_mod_cast hlt
    dsimp only [v1];rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have Vs : ∀ p ∈ v3,∀ q ∈ v5,
      q.2≤p.2→(q.2 : ℚ)≤v1 (p,q):=by
    intro p hp q hq hle;have va : (p.2 : ℚ)<(p.1 : ℚ):=by exact_mod_cast (zc.mp hp).2
    have vc : (q.1 : ℚ)<(q.2 : ℚ):=by exact_mod_cast (zc.mp hq).2
    have vj : (q.2 : ℚ)≤(p.2 : ℚ):=by exact_mod_cast hle
    dsimp only [v1];rw [le_div_iff₀ (by linarith)]
    nlinarith
  have V7 : ∀ p ∈ v3,∀ q ∈ v5,
      p.2<q.2→v1 (p,q)<(q.2 : ℚ):=by
    intro p hp q hq hlt;have va : (p.2 : ℚ)<(p.1 : ℚ):=by exact_mod_cast (zc.mp hp).2
    have vc : (q.1 : ℚ)<(q.2 : ℚ):=by exact_mod_cast (zc.mp hq).2
    have vY : (p.2 : ℚ)<(q.2 : ℚ):=by exact_mod_cast hlt
    dsimp only [v1];rw [div_lt_iff₀ (by linarith)]
    nlinarith
  by_cases vC : ∃ pq ∈ V3,v1 pq=δ
  ·
    right
    obtain ⟨⟨p,q⟩,Vd,vq⟩:=vC;obtain ⟨v9,v8⟩:=ZS.mp Vd;have va : p.2<p.1:=(zc.mp v9).2;have vc : q.1<q.2:=(zc.mp v8).2;have hp_deg:=(v2 p (zc.mp v9).1).2;have hq_deg:=(v2 q (zc.mp v8).1).2
    have hq1_lt_p1 : q.1<p.1:=by
      by_contra hle;push Not at hle
      have hδ_ge : (p.1 : ℚ)≤δ:=vq ▸ Vz p v9 q v8 hle;have hp1_ge2 : 2≤p.1:=by omega
      have vJ:=(v2 p_top vd).2
      by_cases vH : p_top.1=p_top.2
      . have vA:=hδ_le_diag p_top (zc.mpr ⟨vd,vH⟩)
        have : (p_top.1 : ℚ)<(p.1 : ℚ):=by exact_mod_cast (by omega : p_top.1<p.1)
        linarith
      . have vn : p_top ∈ v5:=zc.mpr ⟨vd,by omega⟩
        have hlt:=V5 p v9 p_top vn (by omega)
        have hge:=hδ_le_pair p v9 p_top vn;linarith
    have hp2_lt_q2 : p.2<q.2:=by
      by_contra hle;push Not at hle
      have hδ_ge : (q.2 : ℚ)≤δ:=vq ▸ Vs p v9 q v8 hle;have hq2_ge2 : 2≤q.2:=by omega
      have vD:=(v2 p_bot ve).2
      by_cases vM : p_bot.1=p_bot.2
      . have vA:=hδ_le_diag p_bot (zc.mpr ⟨ve,vM⟩)
        have : (p_bot.1 : ℚ)<(q.2 : ℚ):=by exact_mod_cast (by omega : p_bot.1<q.2)
        linarith
      . have vm : p_bot ∈ v3:=zc.mpr ⟨ve,by omega⟩
        have hlt:=V7 p_bot vm q v8 (by omega)
        have hge:=hδ_le_pair p_bot vm q v8;linarith
    let v7:=q.2 - p.2;let v6:=p.1 - q.1;let v0:=Nat.gcd v7 v6;have vN : 0<v0:=Nat.gcd_pos_of_pos_left v6 (by omega : 0<v7)
    let a:=v7 / v0;let c:=v6 / v0;have vv : v7=v0*a:=(ZF (Nat.gcd_dvd_left v7 v6)).symm;have vs : v6=v0*c:=(ZF (Nat.gcd_dvd_right v7 v6)).symm;have ha_raw_pos : 0<v7:=by dsimp only [v7];omega
    have hc_raw_pos : 0<v6:=by dsimp only [v6];omega
    have vh : 1≤a:=by
      by_contra h0
      have ha0 : a=0:=YX.mp (z0w h0);rw [ha0,mul_zero] at vv;omega
    have vg : 1≤c:=by
      by_contra h0
      have hc0 : c=0:=YX.mp (z0w h0);rw [hc0,mul_zero] at vs;omega
    have Vh : ZX a c:=Nat.coprime_div_gcd_div_gcd vN;let D:=a*p.1+c*p.2
    have V0 : a*q.1+c*q.2=D:=by
      apply mul_left_cancel₀ vN.ne'
      have h1 : v0*(a*q.1+c*q.2)=v7*q.1+v6*q.2:=by
        rw [vv,vs];ring
      have h2 : v0*D=v7*p.1+v6*p.2:=by
        dsimp only [D];rw [vv,vs];ring
      rw [h1,h2]
      have hQ : ((v7*q.1+v6*q.2 : ℕ) : ℚ)=((v7*p.1+v6*p.2 : ℕ) : ℚ):=by
        dsimp only [v7,v6];push_cast [Za (by omega : p.2≤q.2),Za (by omega : q.1≤p.1)]
        ring
      exact_mod_cast hQ
    have hδ_eq : (D : ℚ) / ((a : ℚ)+(c : ℚ))=δ:=by
      rw [← vq];dsimp only [v1];have Vi : (0 : ℚ)<(a : ℚ)+(c : ℚ):=by positivity
      have Vg : (0 : ℚ)<((p.1 : ℚ) - (p.2 : ℚ))+((q.2 : ℚ) - (q.1 : ℚ)):=by
        have h1 : (p.2 : ℚ)<(p.1 : ℚ):=by exact_mod_cast va
        have h2 : (q.1 : ℚ)<(q.2 : ℚ):=by exact_mod_cast vc
        linarith
      rw [div_eq_div_iff Vi.ne' Vg.ne'];have hgQ : (v0 : ℚ)≠0:=by exact_mod_cast vN.ne'
      apply mul_left_cancel₀ hgQ
      have haQ : (v0 : ℚ)*(a : ℚ)=(q.2 : ℚ) - (p.2 : ℚ):=by
        have : ((v0*a : ℕ) : ℚ)=((q.2 - p.2 : ℕ) : ℚ):=by exact_mod_cast vv.symm
        rw [Za (by omega : p.2≤q.2)] at this;push_cast at this;exact this
      have hcQ : (v0 : ℚ)*(c : ℚ)=(p.1 : ℚ) - (q.1 : ℚ):=by
        have : ((v0*c : ℕ) : ℚ)=((p.1 - q.1 : ℕ) : ℚ):=by exact_mod_cast vs.symm
        rw [Za (by omega : q.1≤p.1)] at this;push_cast at this;exact this
      have hDQ : (v0 : ℚ)*(D : ℚ)=((q.2 : ℚ) - (p.2 : ℚ))*(p.1 : ℚ)+((p.1 : ℚ) - (q.1 : ℚ))*(p.2 : ℚ):=by
        dsimp only [D];push_cast
        calc (v0 : ℚ)*((a : ℚ)*(p.1 : ℚ)+(c : ℚ)*(p.2 : ℚ))
            = ((v0 : ℚ)*(a : ℚ))*(p.1 : ℚ)+((v0 : ℚ)*(c : ℚ))*(p.2 : ℚ):=by ring
          _=((q.2 : ℚ) - (p.2 : ℚ))*(p.1 : ℚ)+((p.1 : ℚ) - (q.1 : ℚ))*(p.2 : ℚ):=by rw [haQ,hcQ]
      calc (v0 : ℚ)*((D : ℚ)*(((p.1 : ℚ) - (p.2 : ℚ))+((q.2 : ℚ) - (q.1 : ℚ))))
          = ((v0 : ℚ)*(D : ℚ))*(((p.1 : ℚ) - (p.2 : ℚ))+((q.2 : ℚ) - (q.1 : ℚ))):=by ring
        _=(((q.2 : ℚ) - (p.2 : ℚ))*(p.1 : ℚ)+((p.1 : ℚ) - (q.1 : ℚ))*(p.2 : ℚ)) *
            (((p.1 : ℚ) - (p.2 : ℚ))+((q.2 : ℚ) - (q.1 : ℚ))):=by rw [hDQ]
        _=((p.1 : ℚ)*(q.2 : ℚ) - (p.2 : ℚ)*(q.1 : ℚ)) *
            (((q.2 : ℚ) - (p.2 : ℚ))+((p.1 : ℚ) - (q.1 : ℚ))):=by ring
        _=((p.1 : ℚ)*(q.2 : ℚ) - (p.2 : ℚ)*(q.1 : ℚ)) *
            ((v0 : ℚ)*(a : ℚ)+(v0 : ℚ)*(c : ℚ)):=by rw [← haQ,← hcQ]
        _=(v0 : ℚ)*(((p.1 : ℚ)*(q.2 : ℚ) - (p.2 : ℚ)*(q.1 : ℚ))*((a : ℚ)+(c : ℚ))):=by ring
    have Vu : a+c≤D:=by
      have h1 : (1 : ℚ)≤(D : ℚ) / ((a : ℚ)+(c : ℚ)):=by
        rw [hδ_eq,← vq];exact Vt p v9 q v8
      have h2 : ((a+c : ℕ) : ℚ)≤(D : ℚ):=by
        push_cast;exact (one_le_div (by positivity : (0 : ℚ)<(a : ℚ)+(c : ℚ))).mp h1
      exact_mod_cast h2
    have Vn : ∀ ij ∈ S_box,D≤a*ij.1+c*ij.2:=by
      intro ij hij
      by_contra hlt;push Not at hlt
      have vY : (a : ℚ)*(ij.1 : ℚ)+(c : ℚ)*(ij.2 : ℚ)<(D : ℚ):=by exact_mod_cast hlt
      have vQ : (0 : ℚ)<(a : ℚ)+(c : ℚ):=by positivity
      rcases lt_trichotomy ij.1 ij.2 with vy | vr | vz
      . have vB : ij ∈ v5:=zc.mpr ⟨hij,vy⟩
        have hge : δ≤v1 (p,ij):=hδ_le_pair p v9 ij vB;rw [← hδ_eq] at hge;have h1 : (p.2 : ℚ)<(p.1 : ℚ):=by exact_mod_cast va
        have h2 : (ij.1 : ℚ)<(ij.2 : ℚ):=by exact_mod_cast vy
        have vi : (0 : ℚ)<((p.1 : ℚ) - (p.2 : ℚ))+((ij.2 : ℚ) - (ij.1 : ℚ)):=by linarith
        dsimp only [v1] at hge;rw [div_le_div_iff₀ vQ vi] at hge;have hD_p : (D : ℚ)=(a : ℚ)*(p.1 : ℚ)+(c : ℚ)*(p.2 : ℚ):=by dsimp only [D];push_cast;rfl
        have Vl : ((a : ℚ)+(c : ℚ))*((p.1 : ℚ)*(ij.2 : ℚ) - (p.2 : ℚ)*(ij.1 : ℚ)) =
            ((ij.2 : ℚ) - (ij.1 : ℚ))*((a : ℚ)*(p.1 : ℚ)+(c : ℚ)*(p.2 : ℚ)) +
            ((p.1 : ℚ) - (p.2 : ℚ))*((a : ℚ)*(ij.1 : ℚ)+(c : ℚ)*(ij.2 : ℚ)):=by ring
        nlinarith
      . have Vo : ij ∈ vo:=zc.mpr ⟨hij,vr⟩
        have hge : δ≤(ij.1 : ℚ):=hδ_le_diag ij Vo;rw [← hδ_eq,div_le_iff₀ vQ] at hge;have h_eqQ : (ij.1 : ℚ)=(ij.2 : ℚ):=by exact_mod_cast vr
        nlinarith
      . have vu : ij ∈ v3:=zc.mpr ⟨hij,vz⟩
        have hge : δ≤v1 (ij,q):=hδ_le_pair ij vu q v8;rw [← hδ_eq] at hge;have h1 : (ij.2 : ℚ)<(ij.1 : ℚ):=by exact_mod_cast vz
        have h2 : (q.1 : ℚ)<(q.2 : ℚ):=by exact_mod_cast vc
        have vi : (0 : ℚ)<((ij.1 : ℚ) - (ij.2 : ℚ))+((q.2 : ℚ) - (q.1 : ℚ)):=by linarith
        dsimp only [v1] at hge;rw [div_le_div_iff₀ vQ vi] at hge
        have hD_q : (D : ℚ)=(a : ℚ)*(q.1 : ℚ)+(c : ℚ)*(q.2 : ℚ):=by
          rw [← V0];push_cast;rfl
        have Vl : ((a : ℚ)+(c : ℚ))*((ij.1 : ℚ)*(q.2 : ℚ) - (ij.2 : ℚ)*(q.1 : ℚ)) =
            ((q.2 : ℚ) - (q.1 : ℚ))*((a : ℚ)*(ij.1 : ℚ)+(c : ℚ)*(ij.2 : ℚ)) +
            ((ij.1 : ℚ) - (ij.2 : ℚ))*((a : ℚ)*(q.1 : ℚ)+(c : ℚ)*(q.2 : ℚ)):=by ring
        nlinarith
    have vT : (D : ENat)≤zb (wVec a c) f:=by
      rw [weightedOrder_ge_iff];intro d hd;rw [weight_wVec] at hd
      by_contra hne
      obtain ⟨ij,hij,hle,_⟩:=vI a c vh vg d hne
      have:=Vn ij hij
      omega
    exact ⟨a,c,D,p.1,p.2,q.1,q.2,vh,vg,Vh,Vu,vT,
      va,vc,rfl,V0,
      (v2 p (zc.mp v9).1).1,
      (v2 q (zc.mp v8).1).1⟩
  ·
    left
    have hδ_in_diag : δ ∈ vo.image vx:=by
      have vt:=Yu vk V8
      rcases Finset.mem_union.mp vt with h1 | h2
      . exact h1
      . obtain ⟨pq,hpq,heq⟩:=yb.mp h2
        exact absurd ⟨pq,hpq,heq⟩ vC
    obtain ⟨pt,V2,vl⟩:=yb.mp hδ_in_diag;have vX : pt ∈ S_box:=(zc.mp V2).1;have Vf : pt.1=pt.2:=(zc.mp V2).2;let t:=pt.1;have Vv : 1≤t:=by have:=(v2 pt vX).2;omega
    have Vr : z5 (q0 t t) f≠0:=by
      have:=(v2 pt vX).1
      rwa [show pt.2=t from Vf.symm] at this
    have vO : ∀ p ∈ v3,∀ q ∈ v5,(t : ℚ)<v1 (p,q):=by
      intro p hp q hq;have hle:=hδ_le_pair p hp q hq;rw [← vl] at hle
      refine lt_of_le_of_ne hle fun heq=>vC ⟨(p,q),ZS.mpr ⟨hp,hq⟩,?_⟩
      exact heq.symm.trans vl
    let vP:=S_box.filter (fun ij=>ij.1<t∧t< ij.2);let vU:=S_box.filter (fun ij=>t< ij.1∧ij.2<t);let vb : ℕ × ℕ→ℚ:=fun ij=>((t : ℚ) - (ij.1 : ℚ)) / ((ij.2 : ℚ) - (t : ℚ));let vf : ℕ × ℕ→ℚ:=fun ij=>((ij.1 : ℚ) - (t : ℚ)) / ((t : ℚ) - (ij.2 : ℚ));let vw:=vP.image vb;let vR:=vU.image vf;let L : ℚ:=if h : vP.Nonempty then vw.max' (h.image vb) else 0;let U : ℚ:=if h : vU.Nonempty then vR.min' (h.image vf) else L+2
    have hL_nn : 0≤L:=by
      dsimp only [L];split_ifs with h
      . obtain ⟨ij,hij⟩:=h
        have V4:=zc.mp hij;have h1Q : (ij.1 : ℚ)<(t : ℚ):=by exact_mod_cast V4.2.1
        have h2Q : (t : ℚ)<(ij.2 : ℚ):=by exact_mod_cast V4.2.2
        have VE : (0 : ℚ)≤vb ij:=div_nonneg (by linarith only [h1Q]) (by linarith only [h2Q])
        exact VE.trans (Finset.le_max' vw (vb ij) (ZY vb hij))
      . exact le_rfl
    have hLU : L<U:=by
      dsimp only [U];split_ifs with hh
      . obtain ⟨p,v9,Vc⟩:=yb.mp (Yu vR (hh.image vf))
        rw [← Vc];have hp':=zc.mp v9;have VA : p ∈ v3:=zc.mpr ⟨hp'.1,by omega⟩
        have vG : (t : ℚ)<(p.1 : ℚ):=by exact_mod_cast hp'.2.1
        have vp : (p.2 : ℚ)<(t : ℚ):=by exact_mod_cast hp'.2.2
        dsimp only [L];split_ifs with hl
        . obtain ⟨q,v8,Vj⟩:=yb.mp (Finset.max'_mem vw (hl.image vb))
          rw [← Vj];have hq':=zc.mp v8;have VB : q ∈ v5:=zc.mpr ⟨hq'.1,by omega⟩
          have vZ : (q.1 : ℚ)<(t : ℚ):=by exact_mod_cast hq'.2.1
          have vS : (t : ℚ)<(q.2 : ℚ):=by exact_mod_cast hq'.2.2
          have hst:=vO p VA q VB;dsimp only [v1,vb,vf] at hst ⊢;have vi : (0 : ℚ)<((p.1 : ℚ) - (p.2 : ℚ))+((q.2 : ℚ) - (q.1 : ℚ)):=by linarith only [vG,vp,vZ,vS]
          rw [lt_div_iff₀ vi] at hst;rw [div_lt_div_iff₀ (by linarith only [vS]) (by linarith only [vp])]
          nlinarith only [vG,vp,vZ,vS,hst]
        . exact div_pos (by linarith only [vG]) (by linarith only [vp])
      . linarith only []
    let v4 : ℚ:=(L+U) / 2;have V6 : 0<v4:=by dsimp only [v4];linarith
    have Vk : L<v4:=by dsimp only [v4];linarith
    have Vq : v4<U:=by dsimp only [v4];linarith
    let a : ℕ:=v4.den;let c : ℕ:=v4.num.toNat;have vh : 1≤a:=v4.pos
    have vg : 1≤c:=by
      have vW : 0<v4.num:=Rat.num_pos.mpr V6;omega
    have V1 : (c : ℚ) / (a : ℚ)=v4:=by
      have vW : 0≤v4.num:=(Rat.num_pos.mpr V6).le;have Vm : (c : ℤ)=v4.num:=Int.toNat_of_nonneg vW;have Vb : (c : ℚ)=(v4.num : ℚ):=by exact_mod_cast Vm
      dsimp only [a];rw [Vb,Rat.num_div_den]
    have vL : ∀ ij ∈ S_box,ij≠(t,t)→(a+c)*t<a*ij.1+c*ij.2:=by
      intro ij hij hne;have hbox_ij:=v2 ij hij
      by_cases hge1 : t≤ ij.1∧t≤ ij.2
      . have vE : t< ij.1∨t< ij.2:=by
          by_contra Vw;push Not at Vw
          apply hne;exact Zh (by omega) (by omega)
        rcases vE with h1 | h2 <;> nlinarith
      . by_cases vA : ij.1≤t∧ij.2≤t
        . exfalso
          rcases lt_trichotomy ij.1 ij.2 with vy | vr | vz
          . have vB : ij ∈ v5:=zc.mpr ⟨hij,vy⟩
            by_cases vM : p_bot.1=p_bot.2
            . have h1:=hδ_le_diag p_bot (zc.mpr ⟨ve,vM⟩)
              rw [← vl] at h1;have vD:=(v2 p_bot ve).2;have hpt_le1 : p_bot.1≤1:=by omega
              have ht1 : t=1:=by
                have : (t : ℚ)≤(p_bot.1 : ℚ):=h1;have : t≤p_bot.1:=by exact_mod_cast this
                omega
              omega
            . have vD:=(v2 p_bot ve).2
              have vm : p_bot ∈ v3:=zc.mpr ⟨ve,by omega⟩
              have hst:=vO p_bot vm ij vB;have hlt:=V7 p_bot vm ij vB (by omega)
              have vj : (ij.2 : ℚ)≤(t : ℚ):=by exact_mod_cast vA.2
              linarith only [hst,hlt,vj]
          . have h1:=hδ_le_diag ij (zc.mpr ⟨hij,vr⟩)
            rw [← vl] at h1;have h1' : (t : ℚ)≤(ij.1 : ℚ):=h1;have : t≤ ij.1:=Yf.mp h1';apply hne;exact Zh (by omega) (by omega)
          . have vu : ij ∈ v3:=zc.mpr ⟨hij,vz⟩
            by_cases vH : p_top.1=p_top.2
            . have h1:=hδ_le_diag p_top (zc.mpr ⟨vd,vH⟩)
              rw [← vl] at h1;have vJ:=(v2 p_top vd).2;have h1' : (t : ℚ)≤(p_top.1 : ℚ):=h1;have ht_le : t≤p_top.1:=Yf.mp h1';omega
            . have vJ:=(v2 p_top vd).2
              have vn : p_top ∈ v5:=zc.mpr ⟨vd,by omega⟩
              have hst:=vO ij vu p_top vn;have hlt:=V5 ij vu p_top vn (by omega)
              have vj : (ij.1 : ℚ)≤(t : ℚ):=by exact_mod_cast vA.1
              linarith only [hst,hlt,vj]
        . rcases lt_or_ge ij.1 t with h1 | h1
          . have h2 : t< ij.2:=by omega
            have V9 : ij ∈ vP:=zc.mpr ⟨hij,h1,h2⟩
            have Va : vb ij≤L:=by
              dsimp only [L];rw [dif_pos ⟨ij,V9⟩];exact Finset.le_max' vw (vb ij) (ZY vb V9)
            have hlt : ((t : ℚ) - (ij.1 : ℚ)) / ((ij.2 : ℚ) - (t : ℚ))<(c : ℚ) / (a : ℚ):=by
              rw [V1];exact lt_of_le_of_lt Va Vk
            have h1Q : (ij.1 : ℚ)<(t : ℚ):=by exact_mod_cast h1
            have h2Q : (t : ℚ)<(ij.2 : ℚ):=by exact_mod_cast h2
            rw [div_lt_div_iff₀ (by linarith only [h2Q]) (by positivity : (0 : ℚ)<(a : ℚ))] at hlt
            have vK : (((a+c)*t : ℕ) : ℚ)<((a*ij.1+c*ij.2 : ℕ) : ℚ):=by
              push_cast;nlinarith only [hlt]
            exact_mod_cast vK
          . have h2 : ij.2<t:=by omega
            have h1' : t< ij.1:=by omega
            have vV : ij ∈ vU:=zc.mpr ⟨hij,h1',h2⟩
            have Ve : U≤vf ij:=by
              dsimp only [U];rw [dif_pos ⟨ij,vV⟩];exact Y6 vR (vf ij) (ZY vf vV)
            have hlt : (c : ℚ) / (a : ℚ)<((ij.1 : ℚ) - (t : ℚ)) / ((t : ℚ) - (ij.2 : ℚ)):=by
              rw [V1];exact lt_of_lt_of_le Vq Ve
            have h1Q : (t : ℚ)<(ij.1 : ℚ):=by exact_mod_cast h1'
            have h2Q : (ij.2 : ℚ)<(t : ℚ):=by exact_mod_cast h2
            rw [div_lt_div_iff₀ (by positivity : (0 : ℚ)<(a : ℚ)) (by linarith only [h2Q])] at hlt
            have vK : (((a+c)*t : ℕ) : ℚ)<((a*ij.1+c*ij.2 : ℕ) : ℚ):=by
              push_cast;nlinarith only [hlt]
            exact_mod_cast vK
    have vT : (((a+c)*t : ℕ) : ENat)≤zb (wVec a c) f:=by
      rw [weightedOrder_ge_iff];intro d hd;rw [weight_wVec] at hd
      by_contra hne
      obtain ⟨ij,hij,hle,_⟩:=vI a c vh vg d hne
      by_cases heq : ij=(t,t)
      . rw [heq] at hle;dsimp only at hle
        have VC : a*t+c*t=(a+c)*t:=by ring
        omega
      . have:=vL ij hij heq;omega
    refine ⟨a,c,t,z5 (q0 t t) f,vh,vg,Vv,Vr,vT,?_⟩
    ext d
    rw [xT vh vg]
    have VD : (z1 (z5 (q0 t t) f) *
        (z0 (0 : Fin 2)*z0 1)^t : P2 K) =
        z6 (q0 t t) (z5 (q0 t t) f):=by
      rw [mul_pow,z0,z0,zk,zk,
          zK,Zd,one_pow,mul_one,mul_one]
      apply congrArg (fun x=>z6 x (z5 (q0 t t) f))
      ext k;fin_cases k <;> simp [q0]
    rw [VD,zj]
    by_cases vF : d=q0 t t
    . subst vF;rw [if_pos (by simp;ring),if_pos rfl]
    . rw [if_neg (Ne.symm vF)]
      split_ifs with hwt
      . by_contra hne
        obtain ⟨ij,hij,hle,Vy⟩:=vI a c vh vg d hne
        by_cases vt : (d 0,d 1) ∈ S_box
        . have vE : (d 0,d 1)≠(t,t):=fun h=>by
            have h0 : d 0=t:=(Prod.mk.inj h).1;have h1 : d 1=t:=(Prod.mk.inj h).2;exact vF (by rw [q1 d,h0,h1])
          have hgt:=vL (d 0,d 1) vt vE;dsimp only at hgt;omega
        . have hlt:=Vy vt
          by_cases heq : ij=(t,t)
          . rw [heq] at hlt;dsimp only at hlt
            have VC : a*t+c*t=(a+c)*t:=by ring
            omega
          . have:=vL ij hij heq;omega
      . rfl
lemma Xf {K : Type} [Field K] [IsAlgClosed K]
    {c D : ℕ} (hc : 1≤c) (hS : 1+c≤D)
    {f : S2 K} (v2 : (D : ENat)≤zb (wVec 1 c) f)
    {κ : K} {α β r : ℕ} {η : Fin r→K} {d : Fin r→ℕ}
    (hκ : κ≠0) (hη_ne : ∀ i,η i≠0) (hη_inj : Zj η)
    (hd_pos : ∀ i,1≤d i)
    (hD_eq : D=1*α+c*β+1*c*∑ i : Fin r,d i)
    (va : xS 1 c D f=z1 κ*z0 0^α*z0 1^β *
      ∏ i : Fin r,(z0 1^1 - z1 (η i)*z0 0^c)^d i)
    {i₀ : Fin r} (hbad : D<d i₀*(1+c)) :
    let v0 : S2 K:=z3 (η i₀)*z2 0^c
    have hh0 : zq v0=0:=by
      simp [v0,zero_pow (by omega : c≠0)]
    have v1 : ∀ e : Fin 2 →₀ ℕ,e 1≠0→z5 e v0=0:=by
      intro e he1;simp only [v0,Zo,z2,zM,
        one_pow,zu]
      split_ifs with h
      . exfalso;apply he1;rw [h];simp
      . ring
    let f':=(U5.shear v0 hh0 v1).toAlgEquiv f
    (D : ENat)≤zb (wVec 1 c) f' ∧
    2≤d i₀ ∧
    2*c≤D ∧
    z5 (q0 (D - c*d i₀) (d i₀)) f'≠0 ∧
    (∀ e : Fin 2 →₀ ℕ,e 1<d i₀→z5 e f'≠0→D<e 0+c*e 1):=by
  intro v0 hh0 v1 f'
  have v3 : ∀ e : Fin 2 →₀ ℕ,e 0<c→z5 e v0=0:=by
    intro e he0;simp only [v0,Zo,z2,zM,
      one_pow,zu]
    split_ifs with h
    . exfalso;have:=congrArg (fun x=>x 0) h;simp at this;omega
    . ring
  have v4 : (D : ENat)≤zb (wVec 1 c) f' :=
    Xa hc hh0 v1 v3 v2
  have vd : 2≤d i₀:=by nlinarith
  have vf : 2*c≤D:=by
    have hle : d i₀≤∑ i : Fin r,d i:=ZH (fun _ _=>Z4 _) (zo i₀);nlinarith
  have vg : z5 (q0 c 0) v0=η i₀:=by
    simp only [v0,Zo,z2,zM,
      one_pow,zu]
    rw [if_pos (by ext k;fin_cases k <;> simp [q0]),mul_one]
  have v5:=Xb hc hh0 v1 v3 v2;rw [vg,va] at v5
  let σ : P2 K →ₐ[K] P2 K :=
    zC ![z0 0,z0 1+z1 (η i₀)*z0 0^c]
  let Q : P2 K:=z1 κ*z0 0^α *
      (z0 1+z1 (η i₀)*z0 0^c)^β *
      ∏ i ∈ Finset.univ.erase i₀,
        (z0 1+z1 (η i₀ - η i)*z0 0^c)^d i
  have hσg_eq : xS 1 c D f'=z0 1^d i₀*Q:=by
    rw [v5];change σ _=_
    simp only [map_mul,map_pow,map_prod,map_sub,pow_one,σ,ZW,
      ZV,Zc,zn,zs]
    rw [← ZU Finset.univ _ (zo i₀)]
    have ve : z0 (1 : Fin 2)+z1 (η i₀)*z0 0^c -
        z1 (η i₀)*z0 0^c=z0 1:=by ring
    rw [ve]
    have v8 : ∏ i ∈ Finset.univ.erase i₀,
        (z0 (1 : Fin 2)+z1 (η i₀)*z0 0^c -
          z1 (η i)*z0 0^c)^d i =
        ∏ i ∈ Finset.univ.erase i₀,
          (z0 1+z1 (η i₀ - η i)*z0 0^c)^d i:=by
      refine zX rfl fun i _=>?_
      rw [map_sub];ring
    rw [v8];dsimp only [Q];ring
  have v6 : Qy 1 c (D - c*d i₀) Q:=by
    intro e he
    have vi : z4 (e+q0 0 (d i₀)) (xS 1 c D f')≠0:=by
      rw [hσg_eq]
      have hX1 : (z0 (1 : Fin 2)^d i₀ : P2 K)=z6 (q0 0 (d i₀)) 1:=by
        rw [z0,zk,one_pow];apply congrArg (fun x=>z6 x (1 : K))
        ext k;fin_cases k <;> simp [q0]
      rw [hX1,zZ,if_pos le_add_self,add_tsub_cancel_right,one_mul];exact he
    have hwt:=xU le_rfl hc f' _ vi;simp only [Zs,mkExp_zero,mkExp_one,add_zero,one_mul] at hwt;have : c*(e 1+d i₀)=c*e 1+c*d i₀:=by ring
    omega
  have v7 : zg ![1,0] Q≠0:=by
    dsimp only [Q]
    simp only [map_mul,map_pow,map_prod,map_add,ZD,Z1,
      zn,zs,one_pow,mul_one,zero_add]
    refine mul_ne_zero (mul_ne_zero hκ (pow_ne_zero β (hη_ne i₀))) ?_
    rw [Y1];intro i hi;have hne : i≠i₀:=(y3.mp hi).1;exact pow_ne_zero _ (sub_ne_zero.mpr fun h=>hne (hη_inj h.symm))
  have v9 : z4 (q0 (D - c*d i₀) 0) Q≠0:=by
    intro hc0;apply v7;rw [YJ]
    refine zl fun e he=>?_
    have hwt:=v6 e (ze.mp he)
    by_cases he1 : e 1=0
    . exfalso
      rw [he1,mul_zero,add_zero,one_mul] at hwt;have heq : e=q0 (D - c*d i₀) 0:=by rw [q1 e,he1,hwt]
      exact ze.mp he (heq ▸ hc0)
    . simp [zL,zero_pow he1]
  have vb : z5 (q0 (D - c*d i₀) (d i₀)) f'≠0:=by
    have h1 : z4 (q0 (D - c*d i₀) (d i₀)) (xS 1 c D f')≠0:=by
      rw [hσg_eq]
      have hX1 : (z0 (1 : Fin 2)^d i₀ : P2 K)=z6 (q0 0 (d i₀)) 1:=by
        rw [z0,zk,one_pow];apply congrArg (fun x=>z6 x (1 : K))
        ext k;fin_cases k <;> simp [q0]
      have vh : q0 0 (d i₀)≤q0 (D - c*d i₀) (d i₀):=fun k=>by
        fin_cases k <;> simp [q0]
      rw [hX1,zZ,if_pos vh,one_mul]
      have vc : q0 (D - c*d i₀) (d i₀) - q0 0 (d i₀)=q0 (D - c*d i₀) 0:=by
        ext k;fin_cases k <;> simp [q0]
      rw [vc];exact v9
    rw [xT le_rfl hc] at h1
    split_ifs at h1 with hwt
    . exact h1
    . exact absurd rfl h1
  refine ⟨v4,vd,vf,vb,fun e he1 hce=>?_⟩
  have hge : D≤e 0+c*e 1:=by
    by_contra hlt;push Not at hlt
    exact hce ((weightedOrder_ge_iff (wVec 1 c) f' D).mp v4 e (by rw [weight_wVec,one_mul];exact hlt))
  refine lt_of_le_of_ne hge fun heq=>?_
  have hne : z4 e (xS 1 c D f')≠0:=by
    rw [xT le_rfl hc,if_pos (by omega)];exact hce
  rw [hσg_eq] at hne
  have hX1 : (z0 (1 : Fin 2)^d i₀ : P2 K)=z6 (q0 0 (d i₀)) 1:=by
    rw [z0,zk,one_pow];apply congrArg (fun x=>z6 x (1 : K))
    ext k;fin_cases k <;> simp [q0]
  rw [hX1,zZ,if_neg] at hne
  . exact hne rfl
  . intro hle;have:=hle 1;simp at this;omega
set_option maxHeartbeats 800000 in
theorem Xg {K : Type} [Field K] [IsAlgClosed K] {f : S2 K}
    (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)] :
    ∃ Φ : U5 K 2,
      let F:=Φ.toAlgEquiv f
      (∃ (a c t : ℕ) (κ : K),1≤a∧1≤c∧1≤t∧κ≠0 ∧
        (((a+c)*t : ℕ) : ENat)≤zb (wVec a c) F ∧
        xS a c ((a+c)*t) F=z1 κ*(z0 0*z0 1)^t) ∨
      (∃ (a c D α β r : ℕ) (κ : K) (η : Fin r→K) (d : Fin r→ℕ),
        1≤a∧a≤c∧ZX a c∧a+c≤D∧1≤r ∧
        κ≠0∧(∀ i,η i≠0)∧Zj η∧(∀ i,1≤d i) ∧
        D=a*α+c*β+a*c*∑ i : Fin r,d i ∧
        α*(a+c)≤D∧β*(a+c)≤D∧(∀ i,d i*(a+c)≤D) ∧
        (D : ENat)≤zb (wVec a c) F ∧
        xS a c D F=z1 κ*z0 0^α*z0 1^β *
          ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i):=by
  classical
  let vS : S2 K→Prop:=fun F =>
    (∃ (a c t : ℕ) (κ : K),1≤a∧1≤c∧1≤t∧κ≠0 ∧
      (((a+c)*t : ℕ) : ENat)≤zb (wVec a c) F ∧
      xS a c ((a+c)*t) F=z1 κ*(z0 0*z0 1)^t) ∨
    (∃ (a c D α β r : ℕ) (κ : K) (η : Fin r→K) (d : Fin r→ℕ),
      1≤a∧a≤c∧ZX a c∧a+c≤D∧1≤r ∧
      κ≠0∧(∀ i,η i≠0)∧Zj η∧(∀ i,1≤d i) ∧
      D=a*α+c*β+a*c*∑ i : Fin r,d i ∧
      α*(a+c)≤D∧β*(a+c)≤D∧(∀ i,d i*(a+c)≤D) ∧
      (D : ENat)≤zb (wVec a c) F ∧
      xS a c D F=z1 κ*z0 0^α*z0 1^β *
        ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i)
  have vo : ∀ (F : S2 K) (a c D i₁ j₁ i₂ j₂ : ℕ),
      1≤a→a≤c→ZX a c→a+c≤D →
      (D : ENat)≤zb (wVec a c) F →
      j₁< i₁→i₂<j₂→a*i₁+c*j₁=D→a*i₂+c*j₂=D →
      z5 (q0 i₁ j₁) F≠0→z5 (q0 i₂ j₂) F≠0 →
      vS F ∨
      (a=1∧∃ (η₀ : K) (d₀ : ℕ),η₀≠0∧2≤d₀∧c*d₀≤D∧D<d₀*(1+c) ∧
        let v1 : S2 K:=z3 η₀*z2 0^c
        ∀ (hh0 : zq v1=0)
          (v2 : ∀ e : Fin 2 →₀ ℕ,e 1≠0→z5 e v1=0),
          let F':=(U5.shear v1 hh0 v2).toAlgEquiv F
          (D : ENat)≤zb (wVec 1 c) F' ∧
          z5 (q0 (D - c*d₀) d₀) F'≠0 ∧
          (∀ e : Fin 2 →₀ ℕ,e 1<d₀→z5 e F'≠0→D<e 0+c*e 1)):=by
    intro F a c D i₁ j₁ i₂ j₂ ha hac v9 hS v7 vf vk v5 vg hc1 hc2;have v6 : 1≤c:=ha.trans hac
    have vF : xS a c D F≠0:=by
      intro h0
      have:=congrArg (z4 (q0 i₁ j₁)) h0
      rw [xT ha v6,zQ,if_pos (by simp [v5])] at this
      exact hc1 this
    obtain ⟨κ,α,β,r,η,d,hκ,hη_ne,hη_inj,vy,vv,vd⟩ :=
      Xc ha v6 v9 vF (xU ha v6 F)
    have Vd : 1≤r:=by
      by_contra h0;push Not at h0
      have hr0 : r=0:=by omega
      subst hr0;simp only [z0x,YS,mul_one] at vd
      have vE : (z1 κ*z0 (0 : Fin 2)^α*z0 1^β : P2 K) =
          z6 (q0 α β) κ:=by
        rw [z0,z0,zk,zk,
            mul_assoc,zK,Zd,one_pow,one_pow,mul_one,mul_one]
        apply congrArg (fun x=>z6 x κ);ext k;fin_cases k <;> simp [q0]
      have h1:=congrArg (z4 (q0 i₁ j₁)) vd;have h2:=congrArg (z4 (q0 i₂ j₂)) vd;rw [xT ha v6,if_pos (by simp [v5]),vE,zj] at h1
      rw [xT ha v6,if_pos (by simp [vg]),vE,zj] at h2
      split_ifs at h1 with Vi
      . split_ifs at h2 with vU
        . have heq:=Vi.symm.trans vU
          have hi : i₁=i₂:=by have:=congrArg (fun e=>e 0) heq;simpa using this
          have hj : j₁=j₂:=by have:=congrArg (fun e=>e 1) heq;simpa using this
          omega
        . exact hc2 h2
      . exact hc1 h1
    have hα_le : α≤ i₂:=by
      have hne : z4 (q0 i₂ j₂) (xS a c D F)≠0:=by
        rw [xT ha v6,if_pos (by simp [vg])];exact hc2
      rw [vd] at hne
      have hX0 : (z0 (0 : Fin 2)^α : P2 K)=z6 (q0 α 0) 1:=by
        rw [z0,zk,one_pow];apply congrArg (fun x=>z6 x (1 : K))
        ext k;fin_cases k <;> simp [q0]
      have vt : (z1 κ*z0 (0 : Fin 2)^α*z0 1^β *
          ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i : P2 K) =
          z0 0^α*(z1 κ*z0 1^β *
          ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i):=by ring
      rw [vt,hX0,zZ] at hne
      split_ifs at hne with hle
      . have:=hle 0;simpa using this
      . exact absurd rfl hne
    have hβ_le : β≤j₁:=by
      have hne : z4 (q0 i₁ j₁) (xS a c D F)≠0:=by
        rw [xT ha v6,if_pos (by simp [v5])];exact hc1
      rw [vd] at hne
      have hX1 : (z0 (1 : Fin 2)^β : P2 K)=z6 (q0 0 β) 1:=by
        rw [z0,zk,one_pow];apply congrArg (fun x=>z6 x (1 : K))
        ext k;fin_cases k <;> simp [q0]
      have vt : (z1 κ*z0 (0 : Fin 2)^α*z0 1^β *
          ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i : P2 K) =
          z0 1^β*(z1 κ*z0 0^α *
          ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i):=by ring
      rw [vt,hX1,zZ] at hne
      split_ifs at hne with hle
      . have:=hle 1;simpa using this
      . exact absurd rfl hne
    have hα_bd : α*(a+c)≤D:=by nlinarith
    have hβ_bd : β*(a+c)≤D:=by nlinarith
    by_cases vp : ∀ i : Fin r,d i*(a+c)≤D
    . left;right
      exact ⟨a,c,D,α,β,r,κ,η,d,ha,hac,v9,hS,Vd,hκ,hη_ne,hη_inj,vy,
        vv,hα_bd,hβ_bd,vp,v7,vd⟩
    . push Not at vp
      obtain ⟨i₀,hi₀⟩:=vp
      have ha1 : a=1:=by
        by_contra hne
        have ha2 : 2≤a:=by omega
        have Vh : d i₀≤∑ i : Fin r,d i:=ZH (fun _ _=>Z4 _) (zo i₀);have : a+c≤a*c:=by nlinarith
        nlinarith
      subst ha1
      right
      refine ⟨rfl,η i₀,d i₀,hη_ne i₀,by nlinarith,?_,hi₀,?_⟩
      . have Vh : d i₀≤∑ i : Fin r,d i:=ZH (fun _ _=>Z4 _) (zo i₀)
        nlinarith
      . dsimp only
        intro hh0 v2;have hst:=Xf v6 hS v7 hκ hη_ne hη_inj vy vv vd hi₀;exact ⟨hst.1,hst.2.2.2.1,hst.2.2.2.2⟩
  by_contra vi
  have Vf : ∃ (Φ₀ : U5 K 2) (c₀ D₀ d₀ : ℕ) (η₀ : K),
      1≤c₀∧η₀≠0∧2≤d₀∧c₀*d₀≤D₀∧D₀<d₀*(1+c₀) ∧
      let f₀:=Φ₀.toAlgEquiv f;let h₀ : S2 K:=z3 η₀*z2 0^c₀
      ∀ (hh0 : zq h₀=0)
        (v2 : ∀ e : Fin 2 →₀ ℕ,e 1≠0→z5 e h₀=0),
        let f₁:=(U5.shear h₀ hh0 v2).toAlgEquiv f₀
        (D₀ : ENat)≤zb (wVec 1 c₀) f₁ ∧
        z5 (q0 (D₀ - c₀*d₀) d₀) f₁≠0 ∧
        (∀ e : Fin 2 →₀ ℕ,e 1<d₀→z5 e f₁≠0→D₀<e 0+c₀*e 1):=by
    rcases Xe hf with h1 | ⟨a,c,D,i₁,j₁,i₂,j₂,ha,hc,v9,hS,v7,vf,vk,v5,vg,hc1,hc2⟩
    . exact absurd ⟨U5.linear 1 0 0 1 (by simp),Or.inl (by
        have hid : (U5.linear (K:=K) 1 0 0 1 (by simp)).toAlgEquiv f=f:=by
          rw [U5.apply_eq]
          have h1' : (U5.linear (K:=K) 1 0 0 1 (by simp)).a=z2:=by
            ext i;fin_cases i <;> simp [U5.linear]
          rw [h1',ZQ];rfl
        rwa [hid])⟩ vi
    . by_cases hac : a≤c
      . rcases vo f a c D i₁ j₁ i₂ j₂ ha hac v9 hS v7 vf vk v5 vg hc1 hc2 with had | ⟨rfl,η₀,d₀,hη₀,hd₀,hD2,vb,hsh⟩
        . exact absurd ⟨U5.linear 1 0 0 1 (by simp),by
            have hid : (U5.linear (K:=K) 1 0 0 1 (by simp)).toAlgEquiv f=f:=by
              rw [U5.apply_eq]
              have h1' : (U5.linear (K:=K) 1 0 0 1 (by simp)).a=z2:=by
                ext i;fin_cases i <;> simp [U5.linear]
              rw [h1',ZQ];rfl
            rwa [hid]⟩ vi
        . exact ⟨U5.linear 1 0 0 1 (by simp),c,D,d₀,η₀,hc,hη₀,hd₀,hD2,vb,by
            have hid : (U5.linear (K:=K) 1 0 0 1 (by simp)).toAlgEquiv f=f:=by
              rw [U5.apply_eq]
              have h1' : (U5.linear (K:=K) 1 0 0 1 (by simp)).a=z2:=by
                ext i;fin_cases i <;> simp [U5.linear]
              rw [h1',ZQ];rfl
            simpa [hid] using hsh⟩
      ·
        let Φsw:=U5.swap K;let fsw:=Φsw.toAlgEquiv f
        have vZ : (D : ENat)≤zb (wVec c a) fsw:=by
          rw [weightedOrder_ge_iff];intro d hd;rw [weight_wVec] at hd;rw [U5.coeff_swap];exact (weightedOrder_ge_iff (wVec a c) f D).mp v7 (q0 (d 1) (d 0)) (by rw [weight_wVec];simp;omega)
        have Vb : z5 (q0 j₂ i₂) fsw≠0:=by
          rw [U5.coeff_swap];simpa using hc2
        have vL : z5 (q0 j₁ i₁) fsw≠0:=by
          rw [U5.coeff_swap];simpa using hc1
        rcases vo fsw c a D j₂ i₂ j₁ i₁ hc (by omega) v9.symm (by omega) vZ vk vf
            (by omega) (by omega) Vb vL with had | ⟨rfl,η₀,d₀,hη₀,hd₀,hD2,vb,hsh⟩
        . exact absurd ⟨Φsw,had⟩ vi
        . exact ⟨Φsw,a,D,d₀,η₀,ha,hη₀,hd₀,hD2,vb,hsh⟩
  obtain ⟨Φ₀,c₀,D₀,d₀,η₀,hc₀,hη₀,hd₀,hD₀2,vb₀,hsh₀⟩:=Vf;let f₀:=Φ₀.toAlgEquiv f
  let vn:={ s : S2 K × ℕ × ℕ × ℕ × K //
    zq s.1=0 ∧
    (∀ e : Fin 2 →₀ ℕ,e 1≠0→z5 e s.1=0) ∧
    (∀ e : Fin 2 →₀ ℕ,s.2.1<e 0→z5 e s.1=0) ∧
    1≤ s.2.1∧s.2.2.2.2≠0∧2≤ s.2.2.2.1∧s.2.1*s.2.2.2.1≤ s.2.2.1∧s.2.2.1< s.2.2.2.1*(1+s.2.1) ∧
    ∀ (hh0 : zq s.1=0)
      (v2 : ∀ e : Fin 2 →₀ ℕ,e 1≠0→z5 e s.1=0),
      let F:=(U5.shear s.1 hh0 v2).toAlgEquiv f₀
      (s.2.2.1 : ENat)≤zb (wVec 1 s.2.1) F ∧
      z5 (q0 (s.2.2.1 - s.2.1*s.2.2.2.1) s.2.2.2.1) F≠0 ∧
      (∀ e : Fin 2 →₀ ℕ,e 1< s.2.2.2.1→z5 e F≠0→s.2.2.1<e 0+s.2.1*e 1) }
  have V6 : ∀ st : vn,∃ st' : vn,
      st.val.2.1< st'.val.2.1 ∧
      st'.val.1=st.val.1+z3 st'.val.2.2.2.2*z2 0^st'.val.2.1:=by
    rintro ⟨⟨va,c_cur,D_cur,d_cur,η_cur⟩,hh0,v2,vX,V4,hη_cur,hd_cur,vP,vN,Vm⟩;let Φ_cur:=(U5.shear va hh0 v2).comp Φ₀;let v8:=(U5.shear va hh0 v2).toAlgEquiv f₀;have vl : v8=Φ_cur.toAlgEquiv f:=(U5.comp_apply _ _ f).symm;have vM : v8 ∈ (U0 1 : Ideal (S2 K))^2:=vl ▸ (Φ_cur.mem_m_sq_iff f).mpr hf
    haveI : Module.Finite K (U2 v8):=vl ▸ (Φ_cur.module_finite_iff f).mpr inferInstance
    have ⟨hord_cur,vQ,Vl⟩:=Vm hh0 v2
    rcases Xe vM with h1 | ⟨a₁,c₁,D₁,i₁,j₁,i₂,j₂,ha₁,hc₁,v9₁,hS₁,v7₁,vf,vk,v5,vg,hc1,hc2⟩
    . exact absurd ⟨Φ_cur,vl ▸ Or.inl h1⟩ vi
    ·
      have Vc : D₁≤a₁*(D_cur - c_cur*d_cur)+c₁*d_cur:=by
        by_contra hlt;push Not at hlt
        exact vQ ((weightedOrder_ge_iff (wVec a₁ c₁) v8 D₁).mp v7₁
          (q0 (D_cur - c_cur*d_cur) d_cur) (by rw [weight_wVec];simp;exact hlt))
      have vw : D_cur - c_cur*d_cur+c_cur*d_cur=D_cur:=zi vP;have V0 : D_cur - c_cur*d_cur<d_cur:=by nlinarith only [vw,vN]
      have vx : j₁<d_cur:=by
        by_contra hge;push Not at hge
        have : a₁*(D_cur - c_cur*d_cur)+c₁*d_cur<a₁*i₁+c₁*j₁:=by
          nlinarith only [ha₁,hc₁,V0,vf,hge]
        omega
      have vO : D_cur< i₁+c_cur*j₁:=by
        have:=Vl (q0 i₁ j₁) (by simpa using vx) hc1
        simpa using this
      have vT : a₁*c_cur<c₁:=by
        nlinarith only [ha₁,Vc,v5,vx,vO,vw]
      have hac₁ : a₁≤c₁:=by nlinarith only [V4,vT]
      rcases vo v8 a₁ c₁ D₁ i₁ j₁ i₂ j₂ ha₁ hac₁ v9₁ hS₁ v7₁ vf vk v5 vg hc1 hc2 with had | ⟨rfl,η₁,d₁,hη₁,hd₁,hD₁2,vb₁,hsh₁⟩
      . exact absurd ⟨Φ_cur,vl ▸ had⟩ vi
      . let v1 : S2 K:=z3 η₁*z2 0^c₁
        have vD : c_cur<c₁:=by linarith
        have hs0 : zq v1=0:=by simp [v1,zero_pow (by omega : c₁≠0)]
        have vm : ∀ e : Fin 2 →₀ ℕ,e 1≠0→z5 e v1=0:=by
          intro e he1;simp only [v1,Zo,z2,zM,
            one_pow,zu]
          split_ifs with h
          . exfalso;apply he1;rw [h];simp
          . ring
        have vV : zq (va+v1)=0:=by simp [hh0,hs0]
        have Vg : ∀ e : Fin 2 →₀ ℕ,e 1≠0→z5 e (va+v1)=0:=by
          intro e he1;rw [map_add,v2 e he1,vm e he1,add_zero]
        have vI : ∀ e : Fin 2 →₀ ℕ,c₁<e 0→z5 e (va+v1)=0:=by
          intro e he0;rw [map_add,vX e (lt_trans vD he0),zero_add]
          simp only [v1,Zo,z2,zM,
            one_pow,zu]
          split_ifs with h
          . exfalso
            have h0:=congrArg (fun x=>x 0) h;simp only [yz,ZC,smul_eq_mul,mul_one] at h0;omega
          . ring
        refine ⟨⟨⟨va+v1,c₁,D₁,d₁,η₁⟩,vV,Vg,vI,hc₁,hη₁,hd₁,hD₁2,vb₁,?_⟩,vD,rfl⟩
        intro Vo Ve
        have Vk : (U5.shear (va+v1) Vo Ve).toAlgEquiv f₀ =
            (U5.shear v1 hs0 vm).toAlgEquiv v8:=by
          dsimp only [v8];rw [U5.shear_comp_shear hh0 v2 hs0 vm f₀]
        rw [Vk];exact hsh₁ hs0 vm
  let vc : S2 K:=z3 η₀*z2 0^c₀;have Va : zq vc=0:=by simp [vc,zero_pow (by omega : c₀≠0)]
  have V9 : ∀ e : Fin 2 →₀ ℕ,e 1≠0→z5 e vc=0:=by
    intro e he1;simp only [vc,Zo,z2,zM,
      one_pow,zu]
    split_ifs with h
    . exfalso;apply he1;rw [h];simp
    . ring
  have Vj : ∀ e : Fin 2 →₀ ℕ,c₀<e 0→z5 e vc=0:=by
    intro e he0;simp only [vc,Zo,z2,zM,
      one_pow,zu]
    split_ifs with h
    . exfalso;have:=congrArg (fun x=>x 0) h;simp at this;omega
    . ring
  let st₀ : vn:=⟨⟨vc,c₀,D₀,d₀,η₀⟩,Va,V9,Vj,hc₀,hη₀,hd₀,hD₀2,vb₀,hsh₀⟩
  choose stepFn V7 V5 using V6
  let seq : ℕ→vn:=fun n=>Nat.rec st₀ (fun _ st=>stepFn st) n;let v0 : ℕ→ℕ:=fun n=>(seq n).val.2.1;let vj : ℕ→ℕ:=fun n=>(seq n).val.2.2.1;let v3 : ℕ→S2 K:=fun n=>(seq n).val.1;let ηSeq : ℕ→K:=fun n=>(seq n).val.2.2.2.2;have vB : ∀ n : ℕ,v0 n<v0 (n+1):=fun n=>V7 (seq n);have vR : StrictMono v0:=strictMono_nat_of_lt_succ vB
  have vA : ∀ n : ℕ,n+1≤v0 n:=fun n=>by
    induction n with
    | zero=>exact (seq 0).prop.2.2.2.1
    | succ n ih=>have:=vB n;omega
  have Vn : ∀ n : ℕ,v3 (n+1)=v3 n+z3 (ηSeq (n+1))*z2 0^v0 (n+1) :=
    fun n=>V5 (seq n)
  let ve : S2 K:=fun e =>
    if e 1=0 then z5 e (v3 (e 0)) else 0
  have vC : ∀ (n m : ℕ) (e : Fin 2 →₀ ℕ),n≤ m→e 0≤v0 n →
      z5 e (v3 m)=z5 e (v3 n):=by
    intro n m e hnm he0
    induction hnm with
    | refl=>rfl
    | @step k hk ih =>
      rw [Vn k,map_add,ih]
      simp only [Zo,z2,zM,
        one_pow,zu]
      split_ifs with h
      . exfalso
        have h0:=congrArg (fun x=>x 0) h;simp only [yz,ZC,smul_eq_mul,mul_one] at h0;have hlt : v0 n<v0 (k+1):=vR (Nat.lt_succ_of_le hk);omega
      . rw [mul_zero,add_zero]
  have vz : ∀ (n : ℕ) (e : Fin 2 →₀ ℕ),e 0≤v0 n →
      z5 e ve=z5 e (v3 n):=by
    intro n e he0;change (if e 1=0 then z5 e (v3 (e 0)) else 0)=_
    split_ifs with he1
    . rcases le_total n (e 0) with h1 | h2
      . exact vC n (e 0) e h1 he0
      . exact (vC (e 0) n e h2 (by have:=vA (e 0);omega)).symm
    . exact ((seq n).prop.2.1 e he1).symm
  have vr : zq ve=0:=by
    rw [← Y5,vz 0 0 (Z4 _)];rw [Y5];exact (seq 0).prop.1
  have vs : ∀ e : Fin 2 →₀ ℕ,e 1≠0→z5 e ve=0:=fun e he1=>by
    change (if e 1=0 then z5 e (v3 (e 0)) else 0)=0;rw [if_neg he1]
  let Φ_inf:=(U5.shear ve vr vs).comp Φ₀;let vh:=Φ_inf.toAlgEquiv f
  haveI : Module.Finite K (U2 vh):=(Φ_inf.module_finite_iff f).mpr inferInstance
  obtain ⟨e,he1,hce⟩:=X6 (f:=vh);let n:=e 0+1;let v4 : S2 K:=ve - v3 n
  have vu : zq v4=0:=by
    dsimp only [v4];rw [map_sub,vr,(seq n).prop.1,sub_self]
  have vq : ∀ d : Fin 2 →₀ ℕ,d 1≠0→z5 d v4=0:=fun d hd1=>by
    dsimp only [v4];rw [map_sub,vs d hd1,(seq n).prop.2.1 d hd1,sub_self]
  have V2 : ∀ d : Fin 2 →₀ ℕ,d 0<v0 n→z5 d v4=0:=fun d hd0=>by
    simp only [v4,map_sub,vz n d hd0.le,sub_self]
  have vJ : vh=(U5.shear v4 vu vq).toAlgEquiv
      ((U5.shear (v3 n) (seq n).prop.1 (seq n).prop.2.1).toAlgEquiv f₀):=by
    have vW : (seq n).val.1+v4=ve:=add_sub_cancel _ _;dsimp only [vh,Φ_inf];rw [U5.comp_apply,U5.shear_comp_shear (seq n).prop.1 (seq n).prop.2.1 vu vq f₀]
    change (U5.shear ve vr vs).toAlgEquiv f₀ =
      (U5.shear ((seq n).val.1+v4) _ _).toAlgEquiv f₀
    simp only [U5.apply_eq,U5.shear,vW]
  have vG : (vj n : ENat)≤zb (wVec 1 (v0 n)) vh:=by
    rw [vJ];exact Xa (seq n).prop.2.2.2.1 vu vq V2
      ((seq n).prop.2.2.2.2.2.2.2.2 (seq n).prop.1 (seq n).prop.2.1).1
  have vK : vj n≤e 0+v0 n*e 1:=by
    by_contra hlt;push Not at hlt
    exact hce ((weightedOrder_ge_iff (wVec 1 (v0 n)) vh (vj n)).mp vG e (by rw [weight_wVec,one_mul];exact hlt))
  have V8 : 2≤(seq n).val.2.2.2.1:=(seq n).prop.2.2.2.2.2.1;have V3 : v0 n*(seq n).val.2.2.2.1≤vj n:=(seq n).prop.2.2.2.2.2.2.1;have V1 : 2*v0 n≤vj n:=by nlinarith only [V8,V3]
  have vY : n+1≤v0 n:=vA n;have vH : n=e 0+1:=rfl;nlinarith only [he1,vK,V1,vY,vH]
lemma Xh {K : Type} [Field K] {p : ℕ} (hp : p.Prime)
    {κ : K} (hκ : κ≠0) {i j : ℕ} (hij : 1≤ max i j) :
    (1 : ℝ) / (max i j : ℝ) ≤
      U1 p ((z1 κ*z0 (0 : Fin 2)^i*z0 1^j : P2 K) : S2 K):=by
  let m:=max i j;have v1 : 1≤ m:=hij;have v6 : (0 : ℝ)<(m : ℝ):=by exact_mod_cast v1
  apply qm hp;intro e he;let q:=p^e;have hq_pos : 1≤q:=Zt e p hp.pos;let N:=(q - 1) / m;have v2 : N≤q - 1:=Nat.div_le_self (q - 1) m
  have v0 : N*m<q:=by
    have h1 : N*m≤q - 1:=by rw [mul_comm];exact Nat.mul_div_le (q - 1) m
    omega
  have va : N*i<q:=(zF N (le_max_left i j)).trans_lt v0;have vb : N*j<q:=(zF N (le_max_right i j)).trans_lt v0;let g : P2 K:=z1 κ*z0 (0 : Fin 2)^i*z0 1^j
  have v9 : ((g : S2 K)^N) ∉ U0 q:=by
    intro v5
    have hz:=coeff_eq_zero_of_mem_variablePowerIdeal v5 (q0 (N*i) (N*j)) (fun k=>by
      fin_cases k <;> simp [va,vb])
    rw [← yh,zw] at hz
    have v8 : g^N=z6 (q0 (N*i) (N*j)) (κ^N):=by
      dsimp only [g]
      rw [mul_pow,mul_pow,← map_pow,← pow_mul,← pow_mul,z0,z0,
          zk,zk,mul_assoc,zK,
          Zd,one_pow,one_pow,mul_one,mul_one]
      apply congrArg (fun x=>z6 x (κ^N))
      ext k;fin_cases k <;> simp [q0,mul_comm]
    rw [v8,zj,if_pos rfl] at hz;exact pow_ne_zero N hκ hz
  have hle_nu : N≤nu p (g : S2 K) e:=le_nu v2 v9
  have v3 : q≤(N+1)*m:=by
    have hmod : (q - 1) % m< m:=zW (q - 1) v1;have hdiv:=Zq (q - 1) m;have hmul : (N+1)*m=m*((q - 1) / m)+m:=by dsimp only [N];ring
    omega
  have v7 : (0 : ℝ)<(p : ℝ)^e:=pow_pos (by exact_mod_cast hp.pos) e
  rw [← z0m];change (1 : ℝ) / (m : ℝ)≤_;rw [div_le_div_iff₀ v6 v7,one_mul];have h1 : (q : ℝ)≤((N+1 : ℕ) : ℝ)*(m : ℝ):=by exact_mod_cast v3
  have h2 : ((N+1 : ℕ) : ℝ)≤(nu p (g : S2 K) e : ℝ)+1:=by
    have : N+1≤nu p (g : S2 K) e+1:=by omega
    exact_mod_cast this
  have v4 : (q : ℝ)=(p : ℝ)^e:=by dsimp only [q];push_cast;rfl
  rw [← v4];nlinarith
lemma Xi {K : Type} [Field K] {p : ℕ} (hp : p.Prime)
    {m M : ℕ} (hm : 1≤ m) (hM : 1≤M) {P : P2 K} (v8 : P≠0) (v1 : P.IsHomogeneous m)
    (v5 : ∀ d ∈ P.support,d 0≤M∧d 1≤M) :
    (1 : ℝ) / (M : ℝ)≤U1 p (P : S2 K):=by
  classical
  have hne : P.support.Nonempty:=Zm.mpr v8;let i₀:=(P.support.image fun d=>d 0).min' (hne.image _);obtain ⟨d₀,hd₀_mem,hd₀_eq⟩:=yb.mp (Yu _ (hne.image (fun d=>d 0)))
  have hd₀_wt : d₀ 0+d₀ 1=m:=by
    rw [← Qe];exact v1 (ze.mp hd₀_mem)
  have hd₀_min : ∀ d ∈ P.support,d₀ 0≤d 0:=fun d hd=>by
    rw [hd₀_eq];exact Y6 _ _ (ZY _ hd)
  let D:=m+d₀ 0
  have vb : (D : ENat)≤zb (wVec 2 1) (P : S2 K):=by
    rw [weightedOrder_ge_iff];intro d hd;rw [weight_wVec,one_mul] at hd;rw [zw]
    by_contra v0
    have v3 : d ∈ P.support:=ze.mpr v0;have v7 : d 0+d 1=m:=by rw [← Qe];exact v1 v0
    have:=hd₀_min d v3
    omega
  have v6 : ZO (wVec 2 1) D (P : S2 K) =
      ((z1 (z4 d₀ P)*z0 (0 : Fin 2)^(d₀ 0)*z0 1^(d₀ 1) : P2 K) : S2 K):=by
    ext d
    rw [yj,weight_wVec,one_mul,zw,zw]
    have va : (z1 (z4 d₀ P)*z0 (0 : Fin 2)^(d₀ 0)*z0 1^(d₀ 1) : P2 K) =
        z6 d₀ (z4 d₀ P):=by
      rw [z0,z0,zk,zk,
          mul_assoc,zK,Zd,one_pow,one_pow,mul_one,mul_one]
      apply congrArg (fun x=>z6 x (z4 d₀ P));rw [q1 d₀];ext k;fin_cases k <;> simp [q0]
    rw [va,zj]
    by_cases v2 : d=d₀
    . subst v2;rw [if_pos (by dsimp only [D];omega),if_pos rfl]
    . rw [if_neg (Ne.symm v2)]
      split_ifs with hwt
      . by_contra v0
        have v3 : d ∈ P.support:=ze.mpr v0;have v7 : d 0+d 1=m:=by rw [← Qe];exact v1 v0
        have hmin:=hd₀_min d v3;apply v2;rw [q1 d,q1 d₀];congr 1 <;> omega
      . rfl
  have h1:=qq hp.two_le (wVec 2 1) vb;rw [v6] at h1;have v9 : max (d₀ 0) (d₀ 1)≤M:=max_le (v5 d₀ hd₀_mem).1 (v5 d₀ hd₀_mem).2;have v4 : 1≤ max (d₀ 0) (d₀ 1):=by omega
  have h2:=Xh hp (ze.mp hd₀_mem) v4
  have h3 : (1 : ℝ) / (M : ℝ)≤(1 : ℝ) / (max (d₀ 0) (d₀ 1) : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast v4) (by exact_mod_cast v9)
  exact h3.trans (h2.trans h1)
lemma Xj {K : Type} [Field K] {p : ℕ} (hp : p.Prime)
    {f : S2 K} {m : ℕ} (hm : 1≤ m)
    (v1 : (m : ENat)≤f.order) (v0 : xS 1 1 m f≠0) :
    (1 : ℝ) / (m : ℝ)≤U1 p f:=by
  have h1:=qq hp.two_le (wVec 1 1) ((weightedOrder_ge_iff_one f m).mpr v1);rw [← xW le_rfl le_rfl] at h1
  have h2:=Xi hp hm hm v0 (xV m f) (fun d hd=>by
    have hdeg : d 0+d 1=m:=by
      rw [← Qe];exact xV m f (ze.mp hd)
    omega)
  exact h2.trans h1
lemma Xk {K : Type} [Field K] {α β γ δ : K} (v2 : α*δ - β*γ≠0)
    {f : S2 K} {m : ℕ} (ve : (m : ENat)≤f.order) :
    (m : ENat)≤((U5.linear α β γ δ v2).toAlgEquiv f).order ∧
    xS 1 1 m ((U5.linear α β γ δ v2).toAlgEquiv f) =
      zC ![z1 α*z0 0+z1 β*z0 1,
                           z1 γ*z0 0+z1 δ*z0 1]
        (xS 1 1 m f):=by
  let Φ:=U5.linear α β γ δ v2
  let σ : P2 K →ₐ[K] P2 K :=
    zC ![z1 α*z0 0+z1 β*z0 1,
                         z1 γ*z0 0+z1 δ*z0 1]
  have hL0 : (z1 α*z0 (0 : Fin 2)+z1 β*z0 1 : P2 K).IsHomogeneous 1:=by
    have h0 : (z1 α*z0 (0 : Fin 2) : P2 K).IsHomogeneous 1:=by
      simpa using (ye (Fin 2) α).mul (zx K 0)
    have h1 : (z1 β*z0 (1 : Fin 2) : P2 K).IsHomogeneous 1:=by
      simpa using (ye (Fin 2) β).mul (zx K 1)
    exact h0.add h1
  have hL1 : (z1 γ*z0 (0 : Fin 2)+z1 δ*z0 1 : P2 K).IsHomogeneous 1:=by
    have h0 : (z1 γ*z0 (0 : Fin 2) : P2 K).IsHomogeneous 1:=by
      simpa using (ye (Fin 2) γ).mul (zx K 0)
    have h1 : (z1 δ*z0 (1 : Fin 2) : P2 K).IsHomogeneous 1:=by
      simpa using (ye (Fin 2) δ).mul (zx K 1)
    exact h0.add h1
  have vb : ∀ i : Fin 2,Φ.a i=((σ (z0 i) : P2 K) : S2 K):=fun i=>by
    fin_cases i <;> simp [Φ,U5.linear,σ]
  have v5 : ∀ (P : P2 K),zC Φ.a P=((σ P : P2 K) : S2 K):=by
    intro P
    have va : (zC Φ.a : P2 K →ₐ[K] S2 K) =
        (MvPolynomial.coeToMvPowerSeries.algHom (R:=K) (σ:=Fin 2) K).comp σ:=by
      apply YK;intro i;simp [vb i]
    exact AlgHom.congr_fun va P
  have hσ_hom : ∀ (k : ℕ) (P : P2 K),P.IsHomogeneous k→(σ P).IsHomogeneous k:=by
    intro k P hP;have v0 : P=∑ e ∈ P.support,z6 e (z4 e P):=by ext e;simp
    rw [v0,map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he=>?_
    have v7 : e 0+e 1=k:=by rw [← Qe];exact hP (ze.mp he)
    rw [Zr,Zw _ _ (fun _=>pow_zero _),zL,
        Zc]
    have h0 : (σ (z0 0)^e 0).IsHomogeneous (e 0):=by simpa [σ] using hL0.pow (e 0)
    have h1 : (σ (z0 1)^e 1).IsHomogeneous (e 1):=by simpa [σ] using hL1.pow (e 1)
    have h2:=(ye (Fin 2) (z4 e P)).mul (h0.mul h1);simpa [σ,v7] using h2
  have v9 : (m : ENat)≤(Φ.toAlgEquiv f).order:=by
    rw [← weightedOrder_ge_iff_one,weightedOrder_ge_iff];intro d hd;rw [weight_wVec,one_mul,one_mul] at hd;rw [U5.apply_eq];let N:=d.degree+2;have v1:=qu Φ.ha0 f d N (by simp [N])
    rw [v1,yx];change z5 d (zC Φ.a _)=0;rw [v5,zw];let P:=Zz K (q7 2 N) f;have v0 : P=∑ e ∈ P.support,z6 e (z4 e P):=by ext e;simp
    change z4 d (σ P)=0;rw [v0,map_sum,Z0]
    refine zl fun e he=>?_
    have he_deg : m≤e 0+e 1:=by
      by_contra hlt;push Not at hlt
      have hce : z4 e P≠0:=ze.mp he;dsimp only [P] at hce;rw [Z5] at hce
      split_ifs at hce with hlt'
      . exact hce ((weightedOrder_ge_iff (wVec 1 1) f m).mp ((weightedOrder_ge_iff_one f m).mpr ve) e (by rw [weight_wVec];omega))
      . exact hce rfl
    have v4 : (z6 e (z4 e P) : P2 K).IsHomogeneous (e 0+e 1):=by
      intro e' he';rw [zj] at he'
      split_ifs at he' with h
      . rw [← h,Qe]
      . exact absurd rfl he'
    exact (hσ_hom _ _ v4).coeff_eq_zero (by rw [q5];omega)
  refine ⟨v9,?_⟩
  ext d
  rw [xT le_rfl le_rfl]
  by_cases hwt : 1*d 0+1*d 1=m
  . rw [if_pos hwt,U5.apply_eq]
    let N:=d.degree+m+2;have v1:=qu Φ.ha0 f d N (by dsimp only [N];omega)
    rw [v1,yx];change z5 d (zC Φ.a _)=_;rw [v5,zw];let P:=Zz K (q7 2 N) f;have v0 : P=∑ e ∈ P.support,z6 e (z4 e P):=by ext e;simp
    have v8 : xS 1 1 m f =
        ∑ e ∈ P.support.filter (fun e=>e 0+e 1=m),z6 e (z4 e P):=by
      ext e;rw [xT le_rfl le_rfl,Z0]
      simp_rw [zj]
      by_cases he : 1*e 0+1*e 1=m
      . rw [if_pos he]
        have v6 : e<q7 2 N:=q8 fun i=>by
          fin_cases i
          . change e 0<q7 2 N 0;simp only [constExp_apply,N];omega
          . change e 1<q7 2 N 1;simp only [constExp_apply,N];omega
        have hcP : z4 e P=z5 e f:=by
          dsimp only [P];rw [Z5,if_pos v6]
        by_cases v3 : e ∈ P.support
        . rw [zz e]
          . rw [if_pos rfl,hcP]
          . intro e' _ hne;rw [if_neg hne]
          . intro vc;exact absurd (zc.mpr ⟨v3,by omega⟩) vc
        . rw [← hcP,Zp.mp v3]
          symm;refine zl fun e' he'=>?_
          rw [if_neg (fun (h : e'=e)=>v3 (h ▸ (zc.mp he').1))]
      . rw [if_neg he]
        symm;refine zl fun e' he'=>?_
        rw [if_neg];intro h;apply he;rw [← h];have:=(zc.mp he').2;omega
    change z4 d (σ P)=z4 d (σ (xS 1 1 m f));rw [v0,v8,map_sum,map_sum,Z0,Z0];rw [← z1M P.support (fun e=>e 0+e 1=m)]
    have vd : ∑ e ∈ P.support.filter (fun e=>¬ e 0+e 1=m),
        z4 d (σ (z6 e (z4 e P)))=0:=by
      refine zl fun e he=>?_
      have hne:=(zc.mp he).2
      have v4 : (z6 e (z4 e P) : P2 K).IsHomogeneous (e 0+e 1):=by
        intro e' he';rw [zj] at he'
        split_ifs at he' with h
        . rw [← h,Qe]
        . exact absurd rfl he'
      exact (hσ_hom _ _ v4).coeff_eq_zero (by rw [q5];omega)
    rw [vd,add_zero]
  . rw [if_neg hwt]
    exact ((hσ_hom m _ (xV m f)).coeff_eq_zero (by rw [q5];omega)).symm
theorem Xl {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {f : S2 K} {m : ℕ} (hm : 2≤ m)
    (v5 : (m : ENat)≤f.order) (v8 : xS 1 1 m f≠0)
    (va : ∀ (κ a b : K),κ≠0→(a≠0∨b≠0) →
      xS 1 1 m f≠z1 κ*(z1 a*z0 0+z1 b*z0 1)^m) :
    (1 : ℝ) / ((m - 1 : ℕ) : ℝ)≤U1 p f:=by
  obtain ⟨κ,α,β,r,η,d,hκ,hη_ne,hη_inj,v9,v4,v1⟩ :=
    Xc le_rfl le_rfl (Nat.coprime_one_left 1) v8 (xU le_rfl le_rfl f)
  have vh : ∃ Φ : U5 K 2,
      (m : ENat)≤(Φ.toAlgEquiv f).order ∧
      xS 1 1 m (Φ.toAlgEquiv f)≠0 ∧
      z0 (0 : Fin 2)*z0 1 ∣ xS 1 1 m (Φ.toAlgEquiv f):=by
    by_cases hα : 1≤α
    . by_cases hβ : 1≤β
      . refine ⟨U5.linear 1 0 0 1 (by simp),?_,?_,?_⟩
        . exact (Xk (by simp : (1 : K)*1 - 0*0≠0) v5).1
        . have h1:=(Xk (by simp : (1 : K)*1 - 0*0≠0) v5).2
          have hid : zC ![z1 (1 : K)*z0 (0 : Fin 2)+z1 (0 : K)*z0 1,
              z1 (0 : K)*z0 (0 : Fin 2)+z1 (1 : K)*z0 1]=AlgHom.id K (P2 K):=by
            apply YK;intro i;fin_cases i <;> simp
          rw [h1,hid];exact v8
        . have h1:=(Xk (by simp : (1 : K)*1 - 0*0≠0) v5).2
          have hid : zC ![z1 (1 : K)*z0 (0 : Fin 2)+z1 (0 : K)*z0 1,
              z1 (0 : K)*z0 (0 : Fin 2)+z1 (1 : K)*z0 1]=AlgHom.id K (P2 K):=by
            apply YK;intro i;fin_cases i <;> simp
          rw [h1,hid];change z0 0*z0 1 ∣ xS 1 1 m f;rw [v1]
          refine ⟨z1 κ*z0 0^(α - 1)*z0 1^(β - 1) *
            ∏ i : Fin r,(z0 1^1 - z1 (η i)*z0 0^1)^d i,?_⟩
          have h1' : (z0 (0 : Fin 2) : P2 K)^α=z0 0*z0 0^(α - 1):=by
            rw [← pow_succ',zi hα]
          have h2' : (z0 (1 : Fin 2) : P2 K)^β=z0 1*z0 1^(β - 1):=by
            rw [← pow_succ',zi hβ]
          rw [h1',h2'];ring
      . have hβ0 : β=0:=by omega
        have vb : 1≤r:=by
          by_contra hr0;push Not at hr0
          have hr' : r=0:=by omega
          subst hr'
          simp only [z0x,Finset.sum_empty,YS,mul_one,mul_zero,
            add_zero,one_mul,hβ0,pow_zero] at v4 v1
          exact va κ 1 0 hκ (Or.inl one_ne_zero) (by rw [v1,v4];simp)
        let i₀ : Fin r:=⟨0,vb⟩;let Φ:=U5.linear 1 0 (η i₀) 1 (by simp)
        have v0:=Xk (by simp : (1 : K)*1 - 0*η i₀≠0) v5
        refine ⟨Φ,v0.1,?_,?_⟩
        . intro h0
          have v3:=(Xk (by simp : (1 : K)*1 - 0*(-η i₀)≠0) v0.1).2
          have v6 : (U5.linear 1 0 (-η i₀) 1 (by simp)).toAlgEquiv (Φ.toAlgEquiv f)=f:=by
            rw [← U5.comp_apply,U5.apply_eq]
            have ha : ((U5.linear (K:=K) 1 0 (-η i₀) 1 (by simp)).comp Φ).a=z2:=by
              funext i
              have hs:=zt (U5.linear (K:=K) 1 0 (-η i₀) 1 (by simp)).ha0
              fin_cases i
              . change zh _ (z3 (1 : K)*z2 0+z3 0*z2 1)=z2 0
                rw [← zr (R:=K) hs]
                simp only [map_add,map_mul,zr,y7,
                  zY hs,map_one,one_mul,map_zero,zero_mul,add_zero]
                simp [U5.linear]
              . change zh _ (z3 (η i₀)*z2 0+z3 1*z2 1)=z2 1
                rw [← zr (R:=K) hs]
                simp only [map_add,map_mul,zr,y7,
                  zY hs,map_one,one_mul]
                simp only [U5.linear,zn,zs,map_one,one_mul,map_zero,zero_mul,add_zero,map_neg];ring
            rw [ha,ZQ];rfl
          rw [v6,h0,map_zero] at v3;exact v8 v3
        . rw [v0.2,v1]
          simp only [map_mul,map_pow,map_prod,map_sub,pow_one,ZW,ZV,
            Zc,zn,zs,map_one,one_mul,map_zero,zero_mul,add_zero]
          rw [← ZU Finset.univ _ (zo i₀)]
          have vc : z1 (η i₀)*z0 (0 : Fin 2)+z0 1 - z1 (η i₀)*z0 0 =
              z0 1:=by ring
          rw [vc];exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _)
            (dvd_mul_of_dvd_left (dvd_pow_self _ (by have:=v9 i₀;omega)) _)
    . have hα0 : α=0:=by omega
      by_cases hβ : 1≤β
      . have vb : 1≤r:=by
          by_contra hr0;push Not at hr0
          have hr' : r=0:=by omega
          subst hr'
          simp only [z0x,Finset.sum_empty,YS,mul_one,mul_zero,
            add_zero,zero_add,one_mul,hα0,pow_zero] at v4 v1
          exact va κ 0 1 hκ (Or.inr one_ne_zero) (by rw [v1,v4];simp)
        let i₀ : Fin r:=⟨0,vb⟩;have v7 : (-(η i₀)⁻¹ : K)*1 - (η i₀)⁻¹*0≠0:=by simp [hη_ne i₀]
        let Φ:=U5.linear (-(η i₀)⁻¹) (η i₀)⁻¹ 0 1 v7;have v0:=Xk v7 v5
        refine ⟨Φ,v0.1,?_,?_⟩
        . intro h0
          have v2 : (-(η i₀) : K)*1 - 1*0≠0:=by simp [hη_ne i₀]
          have v3:=(Xk v2 v0.1).2
          have v6 : (U5.linear (-(η i₀)) 1 0 1 v2).toAlgEquiv (Φ.toAlgEquiv f)=f:=by
            rw [← U5.comp_apply,U5.apply_eq]
            have ha : ((U5.linear (-(η i₀)) 1 0 1 v2).comp Φ).a=z2:=by
              funext i
              have hs:=zt (U5.linear (-(η i₀)) 1 0 1 v2).ha0
              fin_cases i
              . change zh _ (z3 (-(η i₀)⁻¹)*z2 0+z3 (η i₀)⁻¹*z2 1)=z2 0
                rw [← zr (R:=K) hs]
                simp only [map_add,map_mul,zr,y7,
                  zY hs]
                simp only [U5.linear,zn,zs,map_zero,zero_mul,zero_add,map_one,one_mul]
                have hc1 : z3 (-(η i₀)⁻¹)*z3 (-(η i₀))=(1 : S2 K):=by
                  rw [← map_mul];simp [inv_mul_cancel₀ (hη_ne i₀)]
                have hc2 : z3 (-(η i₀)⁻¹)*z3 (1 : K)+z3 (η i₀)⁻¹=(0 : S2 K):=by
                  rw [map_one,mul_one,← map_add,neg_add_cancel,map_zero]
                calc (z3 (-(η i₀)⁻¹) : S2 K)*(z3 (-(η i₀))*z2 0+z2 1)+z3 (η i₀)⁻¹*z2 1
                    = (z3 (-(η i₀)⁻¹)*z3 (-(η i₀)))*z2 0 +
                      (z3 (-(η i₀)⁻¹)*z3 1+z3 (η i₀)⁻¹)*z2 1:=by rw [map_one];ring
                  _=z2 0:=by rw [hc1,hc2];ring
              . change zh _ (z3 (0 : K)*z2 0+z3 1*z2 1)=z2 1
                rw [← zr (R:=K) hs]
                simp only [map_add,map_mul,zr,y7,
                  zY hs,map_zero,zero_mul,zero_add,map_one,one_mul]
                simp [U5.linear]
            rw [ha,ZQ];rfl
          rw [v6,h0,map_zero] at v3;exact v8 v3
        . rw [v0.2,v1]
          simp only [map_mul,map_pow,map_prod,map_sub,pow_one,ZW,ZV,
            Zc,zn,zs,map_one,one_mul,map_zero,zero_mul,zero_add]
          rw [← ZU Finset.univ _ (zo i₀)]
          have vc : z0 (1 : Fin 2) - z1 (η i₀) *
              (z1 (-(η i₀)⁻¹)*z0 0+z1 (η i₀)⁻¹*z0 1) =
              z0 0:=by
            have hc1 : z1 (η i₀)*z1 (-(η i₀)⁻¹)=(-1 : P2 K):=by
              rw [← map_mul,mul_neg,mul_inv_cancel₀ (hη_ne i₀),map_neg,map_one]
            have hc2 : z1 (η i₀)*z1 (η i₀)⁻¹=(1 : P2 K):=by
              rw [← map_mul,mul_inv_cancel₀ (hη_ne i₀),map_one]
            calc (z0 (1 : Fin 2) : P2 K) - z1 (η i₀)*(z1 (-(η i₀)⁻¹)*z0 0+z1 (η i₀)⁻¹*z0 1)
                = -(z1 (η i₀)*z1 (-(η i₀)⁻¹))*z0 0 +
                  (1 - z1 (η i₀)*z1 (η i₀)⁻¹)*z0 1:=by ring
              _=z0 0:=by rw [hc1,hc2];ring
          rw [vc,mul_comm (z0 (0 : Fin 2))];exact mul_dvd_mul (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
            (dvd_mul_of_dvd_left (dvd_pow_self _ (by have:=v9 i₀;omega)) _)
      . have hβ0 : β=0:=by omega
        have hr2 : 2≤r:=by
          by_contra hlt;push Not at hlt
          by_cases hr0 : r=0
          . subst hr0;simp [hα0,hβ0] at v4;omega
          . have hr1 : r=1:=by omega
            subst hr1;simp only [Fin.sum_univ_one,Yv,hα0,hβ0,pow_zero,mul_zero,add_zero,zero_add,one_mul,mul_one,pow_one] at v4 v1
            exact va κ (-η 0) 1 hκ (Or.inr one_ne_zero) (by
              rw [v1,v4,map_neg,map_one,one_mul];ring)
        let i₀ : Fin r:=⟨0,by omega⟩
        let i₁ : Fin r:=⟨1,by omega⟩
        have hη_ne' : η i₁ - η i₀≠0:=sub_ne_zero.mpr fun h=>by
          have:=hη_inj h;exact absurd (congrArg Fin.val this) (by simp [i₀,i₁])
        let Δ:=η i₁ - η i₀
        have v7 : Δ⁻¹*(-η i₀*Δ⁻¹) - (-Δ⁻¹)*(η i₁*Δ⁻¹)≠0:=by
          have h1 : Δ⁻¹*(-η i₀*Δ⁻¹) - (-Δ⁻¹)*(η i₁*Δ⁻¹)=Δ⁻¹:=by
            calc Δ⁻¹*(-η i₀*Δ⁻¹) - (-Δ⁻¹)*(η i₁*Δ⁻¹)
                = ((η i₁ - η i₀)*Δ⁻¹)*Δ⁻¹:=by ring
              _=(Δ*Δ⁻¹)*Δ⁻¹:=rfl
              _=Δ⁻¹:=by rw [mul_inv_cancel₀ hη_ne',one_mul]
          rw [h1];exact inv_ne_zero hη_ne'
        let Φ:=U5.linear Δ⁻¹ (-Δ⁻¹) (η i₁*Δ⁻¹) (-η i₀*Δ⁻¹) v7;have v0:=Xk v7 v5
        refine ⟨Φ,v0.1,?_,?_⟩
        . intro h0
          have v2 : (-η i₀)*1 - 1*(-η i₁)≠0:=by
            have : (-η i₀)*1 - 1*(-η i₁)=Δ:=by dsimp only [Δ];ring
            rw [this];exact hη_ne'
          have v3:=(Xk v2 v0.1).2
          have v6 : (U5.linear (-η i₀) 1 (-η i₁) 1 v2).toAlgEquiv (Φ.toAlgEquiv f)=f:=by
            rw [← U5.comp_apply,U5.apply_eq]
            have ha : ((U5.linear (-η i₀) 1 (-η i₁) 1 v2).comp Φ).a=z2:=by
              funext i
              have hs:=zt (U5.linear (-η i₀) 1 (-η i₁) 1 v2).ha0
              fin_cases i
              . change zh _ (z3 Δ⁻¹*z2 0+z3 (-Δ⁻¹)*z2 1)=z2 0
                rw [← zr (R:=K) hs]
                simp only [map_add,map_mul,zr,y7,
                  zY hs]
                simp only [U5.linear,zn,zs,map_one,one_mul]
                have hc1 : z3 Δ⁻¹*z3 (-η i₀)+z3 (-Δ⁻¹)*z3 (-η i₁)=(1 : S2 K):=by
                  rw [← map_mul,← map_mul,← map_add,← map_one z3];congr 1
                  calc Δ⁻¹*(-η i₀)+(-Δ⁻¹)*(-η i₁)=(η i₁ - η i₀)*Δ⁻¹:=by ring
                    _=Δ*Δ⁻¹:=rfl
                    _=1:=mul_inv_cancel₀ hη_ne'
                have hc2 : z3 Δ⁻¹+z3 (-Δ⁻¹)=(0 : S2 K):=by
                  rw [← map_add,add_neg_cancel,map_zero]
                calc (z3 Δ⁻¹ : S2 K)*(z3 (-η i₀)*z2 0+z2 1) +
                      z3 (-Δ⁻¹)*(z3 (-η i₁)*z2 0+z2 1)
                    = (z3 Δ⁻¹*z3 (-η i₀)+z3 (-Δ⁻¹)*z3 (-η i₁))*z2 0 +
                      (z3 Δ⁻¹+z3 (-Δ⁻¹))*z2 1:=by ring
                  _=z2 0:=by rw [hc1,hc2];ring
              . change zh _ (z3 (η i₁*Δ⁻¹)*z2 0+z3 (-η i₀*Δ⁻¹)*z2 1)=z2 1
                rw [← zr (R:=K) hs]
                simp only [map_add,map_mul,zr,y7,
                  zY hs]
                simp only [U5.linear,zn,zs,map_one,one_mul]
                have hc1 : z3 (η i₁*Δ⁻¹)*z3 (-η i₀)+z3 (-η i₀*Δ⁻¹)*z3 (-η i₁)=(0 : S2 K):=by
                  rw [← map_mul,← map_mul,← map_add,← map_zero z3];congr 1;ring
                have hc2 : z3 (η i₁*Δ⁻¹)+z3 (-η i₀*Δ⁻¹)=(1 : S2 K):=by
                  rw [← map_add,← map_one z3];congr 1
                  calc η i₁*Δ⁻¹+(-η i₀*Δ⁻¹)=(η i₁ - η i₀)*Δ⁻¹:=by ring
                    _=Δ*Δ⁻¹:=rfl
                    _=1:=mul_inv_cancel₀ hη_ne'
                rw [← map_mul z3 (η i₁) Δ⁻¹,← map_mul z3 (-η i₀) Δ⁻¹]
                calc (z3 (η i₁*Δ⁻¹) : S2 K)*(z3 (-η i₀)*z2 0+z2 1) +
                      z3 (-η i₀*Δ⁻¹)*(z3 (-η i₁)*z2 0+z2 1)
                    = (z3 (η i₁*Δ⁻¹)*z3 (-η i₀)+z3 (-η i₀*Δ⁻¹)*z3 (-η i₁))*z2 0 +
                      (z3 (η i₁*Δ⁻¹)+z3 (-η i₀*Δ⁻¹))*z2 1:=by ring
                  _=z2 1:=by rw [hc1,hc2];ring
            rw [ha,ZQ];rfl
          rw [v6,h0,map_zero] at v3;exact v8 v3
        . rw [v0.2,v1]
          simp only [map_mul,map_pow,map_prod,map_sub,pow_one,
            ZW,ZV,Zc,
            zn,zs]
          simp only [← z1R];have ve : i₁ ∈ Finset.univ.erase i₀:=y3.mpr ⟨by intro h;exact absurd (congrArg Fin.val h) (by simp [i₀,i₁]),zo i₁⟩
          rw [← ZU Finset.univ _ (zo i₀),
              ← ZU (Finset.univ.erase i₀) _ ve]
          have hf0 : (z1 (η i₁*Δ⁻¹)*z0 (0 : Fin 2)+z1 (-η i₀*Δ⁻¹)*z0 1) -
              z1 (η i₀)*(z1 Δ⁻¹*z0 0+z1 (-Δ⁻¹)*z0 1) =
              z0 0:=by
            have hc1 : z1 (η i₁*Δ⁻¹) - z1 (η i₀)*z1 Δ⁻¹=(1 : P2 K):=by
              rw [← map_mul,← map_sub,← map_one z1];congr 1
              calc η i₁*Δ⁻¹ - η i₀*Δ⁻¹=(η i₁ - η i₀)*Δ⁻¹:=by ring
                _=Δ*Δ⁻¹:=rfl
                _=1:=mul_inv_cancel₀ hη_ne'
            have hc2 : z1 (-η i₀*Δ⁻¹) - z1 (η i₀)*z1 (-Δ⁻¹)=(0 : P2 K):=by
              rw [← map_mul,← map_sub,← map_zero z1];congr 1;ring
            calc ((z1 (η i₁*Δ⁻¹) : P2 K)*z0 0+z1 (-η i₀*Δ⁻¹)*z0 1) -
                  z1 (η i₀)*(z1 Δ⁻¹*z0 0+z1 (-Δ⁻¹)*z0 1)
                = (z1 (η i₁*Δ⁻¹) - z1 (η i₀)*z1 Δ⁻¹)*z0 0 +
                  (z1 (-η i₀*Δ⁻¹) - z1 (η i₀)*z1 (-Δ⁻¹))*z0 1:=by ring
              _=z0 0:=by rw [hc1,hc2];ring
          have hf1 : (z1 (η i₁*Δ⁻¹)*z0 (0 : Fin 2)+z1 (-η i₀*Δ⁻¹)*z0 1) -
              z1 (η i₁)*(z1 Δ⁻¹*z0 0+z1 (-Δ⁻¹)*z0 1) =
              z0 1:=by
            have hc1 : z1 (η i₁*Δ⁻¹) - z1 (η i₁)*z1 Δ⁻¹=(0 : P2 K):=by
              rw [← map_mul,← map_sub,← map_zero z1];congr 1;ring
            have hc2 : z1 (-η i₀*Δ⁻¹) - z1 (η i₁)*z1 (-Δ⁻¹)=(1 : P2 K):=by
              rw [← map_mul,← map_sub,← map_one z1];congr 1
              calc -η i₀*Δ⁻¹ - η i₁*(-Δ⁻¹)=(η i₁ - η i₀)*Δ⁻¹:=by ring
                _=Δ*Δ⁻¹:=rfl
                _=1:=mul_inv_cancel₀ hη_ne'
            calc ((z1 (η i₁*Δ⁻¹) : P2 K)*z0 0+z1 (-η i₀*Δ⁻¹)*z0 1) -
                  z1 (η i₁)*(z1 Δ⁻¹*z0 0+z1 (-Δ⁻¹)*z0 1)
                = (z1 (η i₁*Δ⁻¹) - z1 (η i₁)*z1 Δ⁻¹)*z0 0 +
                  (z1 (-η i₀*Δ⁻¹) - z1 (η i₁)*z1 (-Δ⁻¹))*z0 1:=by ring
              _=z0 1:=by rw [hc1,hc2];ring
          rw [hf0,hf1]
          exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_pow_self _ (by have:=v9 i₀;omega))
            (dvd_mul_of_dvd_left (dvd_pow_self _ (by have:=v9 i₁;omega)) _)) _
  obtain ⟨Φ,vg,vd,vf⟩:=vh;rw [← Φ.fPureThreshold_eq hp f];have h1:=qq hp.two_le (wVec 1 1) ((weightedOrder_ge_iff_one _ m).mpr vg);rw [← xW le_rfl le_rfl] at h1
  refine (Xi hp (by omega) (by omega : 1≤ m - 1) vd (xV m _) ?_).trans h1
  intro e he
  have hdeg : e 0+e 1=m:=by
    rw [← Qe];exact xV m _ (ze.mp he)
  obtain ⟨Q,hQ⟩:=vf
  have vi : (z0 (0 : Fin 2)*z0 1 : P2 K)=z6 (q0 1 1) 1:=by
    rw [z0,z0,zK,one_mul];apply congrArg (fun x=>z6 x (1 : K));ext k;fin_cases k <;> simp [q0]
  have hce : z4 e (xS 1 1 m (Φ.toAlgEquiv f))≠0:=ze.mp he;rw [hQ,vi,zZ] at hce
  split_ifs at hce with hle
  . have h0:=hle 0;have h1':=hle 1;simp at h0 h1';omega
  . exact absurd rfl hce
lemma Xm {K : Type} [Field K] [CharP K 3] {κ : K} (hκ : κ≠0) :
    (2 : ℝ) / 3≤U1 3 ((z0 (1 : Fin 2)^2 - z1 κ*z0 0^3 : P2 K) : S2 K):=by
  have hp3 : Nat.Prime 3:=by decide
  haveI : Fact (Nat.Prime 3):=⟨hp3⟩
  haveI : CharP (P2 K) 3:=charP_of_injective_ringHom (yf (Fin 2) K) 3
  let g : P2 K:=z0 (1 : Fin 2)^2 - z1 κ*z0 0^3;apply qm hp3;intro e he;let m:=3^(e - 1);have hm_pos : 1≤ m:=Zt (e - 1) 3 (by decide)
  have h3m : 3*m=3^e:=by dsimp only [m];rw [← pow_succ',zi he]
  let N:=2*m - 1;have v3 : N≤3^e - 1:=by omega
  have vb : ((g : S2 K)^N) ∉ U0 (3^e):=by
    intro v6
    have hz:=coeff_eq_zero_of_mem_variablePowerIdeal v6 (q0 (3*(m - 1)) (2*m)) (fun k=>by
      fin_cases k <;> simp <;> omega)
    rw [← yh,zw] at hz
    have va : g^N=g^m*g^(m - 1):=by
      rw [← pow_add];congr 1;omega
    have hgm : g^m=z0 (1 : Fin 2)^(2*m) - z1 (κ^m)*z0 0^(3*m):=by
      have v5 : ∀ (A B : P2 K) (t : ℕ),(A - B)^3^t=A^3^t - B^3^t:=fun A B t=>by
        induction t with
        | zero=>simp
        | succ t ih=>rw [pow_succ,pow_mul,ih,sub_pow_char,← pow_mul,← pow_mul]
      dsimp only [g,m];rw [v5,mul_pow,← pow_mul,← pow_mul,← map_pow]
    rw [va,hgm,sub_mul,yJ] at hz;have v8 : z4 (q0 (3*(m - 1)) (2*m))
        (z1 (κ^m)*z0 (0 : Fin 2)^(3*m)*g^(m - 1))=0:=by
      rw [mul_assoc,Zl]
      have hX0 : (z0 (0 : Fin 2)^(3*m) : P2 K)=z6 (q0 (3*m) 0) 1:=by
        rw [z0,zk,one_pow];apply congrArg (fun x=>z6 x (1 : K));ext k;fin_cases k <;> simp [q0]
      rw [hX0,zZ,if_neg,mul_zero];intro hle;have:=hle 0;simp at this;omega
    rw [v8,sub_zero] at hz
    have hX1 : (z0 (1 : Fin 2)^(2*m) : P2 K)=z6 (q0 0 (2*m)) 1:=by
      rw [z0,zk,one_pow];apply congrArg (fun x=>z6 x (1 : K));ext k;fin_cases k <;> simp [q0]
    have v7 : q0 0 (2*m)≤q0 (3*(m - 1)) (2*m):=fun k=>by fin_cases k <;> simp [q0]
    rw [hX1,zZ,if_pos v7,one_mul] at hz
    have v2 : q0 (3*(m - 1)) (2*m) - q0 0 (2*m)=q0 (3*(m - 1)) 0:=by
      ext k;fin_cases k <;> simp [q0]
    rw [v2] at hz
    have v1 : Qy 2 3 (6*(m - 1)) (g^(m - 1)):=by
      have hg1 : Qy 2 3 6 g:=by
        dsimp only [g]
        refine QB (by simpa using QG (QF (K:=K) 2 3) 2) ?_
        simpa using QC (QD 2 3 κ) (QG (QE (K:=K) 2 3) 3)
      have:=QG hg1 (m - 1);rwa [mul_comm (m - 1) 6] at this
    have hev : zg ![1,0] (g^(m - 1))=(-κ)^(m - 1):=by
      simp [g]
    have v9 : zg ![1,0] (g^(m - 1))=z4 (q0 (3*(m - 1)) 0) (g^(m - 1)):=by
      rw [YJ]
      by_cases v0 : q0 (3*(m - 1)) 0 ∈ (g^(m - 1)).support
      . rw [zz (q0 (3*(m - 1)) 0)]
        . simp [zL]
        . intro d hd hne
          have hwt:=v1 d (ze.mp hd)
          have hd1 : d 1≠0:=by
            intro h0;apply hne;rw [q1 d,h0];congr 1;omega
          simp [zL,zero_pow hd1]
        . intro h;exact absurd v0 h
      . rw [Zp.mp v0]
        refine zl fun d hd=>?_
        have hwt:=v1 d (ze.mp hd)
        have hd1 : d 1≠0:=by
          intro h0;apply v0;have : d=q0 (3*(m - 1)) 0:=by rw [q1 d,h0];congr 1;omega
          rwa [← this]
        simp [zL,zero_pow hd1]
    rw [← v9,hev] at hz;exact pow_ne_zero (m - 1) (neg_ne_zero.mpr hκ) hz
  have hle_nu : N≤nu 3 (g : S2 K) e:=le_nu v3 vb;have v4 : (0 : ℝ)<(3 : ℝ)^e:=pow_pos (by norm_num) e
  rw [Nat.cast_ofNat,div_le_div_iff₀ (by norm_num : (0 : ℝ)<3) v4]
  have h1 : (2*m : ℝ)≤(nu 3 (g : S2 K) e : ℝ)+1:=by
    have : 2*m≤nu 3 (g : S2 K) e+1:=by omega
    exact_mod_cast this
  have h3m_R : (3 : ℝ)*(m : ℝ)=(3 : ℝ)^e:=by exact_mod_cast h3m
  nlinarith
noncomputable def lambdaVal (M : ℕ) : ℝ:=2 / (1+zy (M : ℝ))
noncomputable def Bp (p M : ℕ) : ℝ:=((p+1 : ℝ)*lambdaVal M - 1) / (p : ℝ)
lemma Xn {p M₁ M₂ : ℕ} (hp : 1≤p) (hM : M₁≤M₂) :
    Bp p M₂≤Bp p M₁:=by
  unfold Bp lambdaVal;have v1 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp
  have hsqrt : zy (M₁ : ℝ)≤zy (M₂ : ℝ):=yP (by exact_mod_cast hM)
  have hlam : 2 / (1+zy (M₂ : ℝ))≤2 / (1+zy (M₁ : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have v0 : (p+1 : ℝ)*(2 / (1+zy (M₂ : ℝ))) - 1 ≤
      (p+1 : ℝ)*(2 / (1+zy (M₁ : ℝ))) - 1:=by nlinarith
  exact div_le_div_of_nonneg_right v0 v1.le
lemma Xo {p M : ℕ} (hp : 1≤p) (hM : 1≤M) :
    Bp p M≤lambdaVal M:=by
  unfold Bp lambdaVal;have v0 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp
  have hM1 : (1 : ℝ)≤zy (M : ℝ):=by
    rw [← z0y];exact yP (by exact_mod_cast hM)
  have hlam1 : 2 / (1+zy (M : ℝ))≤1:=by
    rw [div_le_one (by positivity)];linarith
  rw [div_le_iff₀ v0];nlinarith
lemma Xp {p M : ℕ} {S : ℝ} (hp : 1≤p) (h : lambdaVal M≤S) :
    Bp p M≤((p+1 : ℝ)*S - 1) / (p : ℝ):=by
  unfold Bp;have v0 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp
  exact div_le_div_of_nonneg_right (by nlinarith) v0.le
lemma Xq {p M : ℕ} {y : ℝ} (hp : 1≤p) (hy : 0<y)
    (v2 : 0<2*(p : ℝ)+1 - (p : ℝ)*y) :
    Bp p M≤y ↔ (2*(p : ℝ)+1 - (p : ℝ)*y)^2≤(M : ℝ)*(1+(p : ℝ)*y)^2:=by
  unfold Bp lambdaVal;have v3 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp
  have h1 : 0<1+(p : ℝ)*y:=by nlinarith
  have v1 : 0<1+zy (M : ℝ):=by positivity
  rw [div_le_iff₀ v3];have heq : (p+1 : ℝ)*(2 / (1+zy (M : ℝ))) - 1≤y*(p : ℝ) ↔
      2*(p : ℝ)+1 - (p : ℝ)*y≤(1+(p : ℝ)*y)*zy (M : ℝ):=by
    have v0 : (p+1 : ℝ)*(2 / (1+zy (M : ℝ)))≤1+y*(p : ℝ) ↔
        2*((p : ℝ)+1)≤(1+y*(p : ℝ))*(1+zy (M : ℝ)):=by
      rw [← mul_div_assoc,div_le_iff₀ v1];ring_nf
    constructor
    . intro h;have:=v0.mp (by linarith);nlinarith
    . intro h;have:=v0.mpr (by nlinarith);linarith
  rw [heq]
  constructor
  . intro h
    have hsq : (2*(p : ℝ)+1 - (p : ℝ)*y)^2≤((1+(p : ℝ)*y)*zy (M : ℝ))^2 :=
      pow_le_pow_left₀ v2.le h 2
    rw [mul_pow,z0u (y6 M)] at hsq;linarith
  . intro h
    have hsq : (2*(p : ℝ)+1 - (p : ℝ)*y)^2≤((1+(p : ℝ)*y)*zy (M : ℝ))^2:=by
      rw [mul_pow,z0u (y6 M)];linarith
    have hrhs_nn : 0≤(1+(p : ℝ)*y)*zy (M : ℝ):=mul_nonneg h1.le (Real.sqrt_nonneg _);nlinarith
lemma Xr {p u : ℕ} (hp : 5≤p) (hu : 2≤u) (hup : u≤p) :
    Bp p ((u - 1)*(2*p - 1))≤1 / (u : ℝ):=by
  have v0 : (0 : ℝ)<(u : ℝ):=by exact_mod_cast (by omega : 0<u)
  have hp_R : (5 : ℝ)≤(p : ℝ):=by exact_mod_cast hp
  have hu_R : (2 : ℝ)≤(u : ℝ):=by exact_mod_cast hu
  have hup_R : (u : ℝ)≤(p : ℝ):=by exact_mod_cast hup
  rw [Xq (by omega) (by positivity) (by
    have : (p : ℝ)*(1 / (u : ℝ))≤(p : ℝ):=by
      rw [mul_one_div,div_le_iff₀ v0];nlinarith
    linarith)]
  have v6 : (((u - 1)*(2*p - 1) : ℕ) : ℝ)=((u : ℝ) - 1)*(2*(p : ℝ) - 1):=by
    rw [Ys,Za (by omega),Za (by omega)];push_cast;rfl
  rw [v6];have v2 : (0 : ℝ)<(u : ℝ)^2:=sq_pos_of_pos v0
  suffices h : (u : ℝ)^2*((2*(p : ℝ)+1 - (p : ℝ)*(1 / (u : ℝ)))^2) ≤
      (u : ℝ)^2*((((u : ℝ) - 1)*(2*(p : ℝ) - 1))*(1+(p : ℝ)*(1 / (u : ℝ)))^2) by
    exact le_of_mul_le_mul_left h v2
  have h1 : (u : ℝ)^2*(2*(p : ℝ)+1 - (p : ℝ)*(1 / (u : ℝ)))^2 =
      ((2*(p : ℝ)+1)*(u : ℝ) - (p : ℝ))^2:=by field_simp [v0.ne']
  have h2 : (u : ℝ)^2*((((u : ℝ) - 1)*(2*(p : ℝ) - 1))*(1+(p : ℝ)*(1 / (u : ℝ)))^2) =
      ((u : ℝ) - 1)*(2*(p : ℝ) - 1)*((u : ℝ)+(p : ℝ))^2:=by field_simp [v0.ne']
  rw [h1,h2]
  by_cases hu2 : u=2
  . subst hu2
    have v1 : ((2 : ℝ) - 1)*(2*(p : ℝ) - 1)*((2 : ℝ)+(p : ℝ))^2 -
        ((2*(p : ℝ)+1)*(2 : ℝ) - (p : ℝ))^2 =
        2*((p : ℝ)^3 - (p : ℝ)^2 - 4*(p : ℝ) - 4):=by ring
    have hpos : (0 : ℝ)≤(p : ℝ)^3 - (p : ℝ)^2 - 4*(p : ℝ) - 4:=by
      have : (p : ℝ)^3 - (p : ℝ)^2 - 4*(p : ℝ) - 4 =
          ((p : ℝ) - 5)^3+14*((p : ℝ) - 5)^2+61*((p : ℝ) - 5)+76:=by ring
      have h5 : (0 : ℝ)≤(p : ℝ) - 5:=by linarith
      nlinarith [pow_nonneg h5 3,sq_nonneg ((p : ℝ) - 5)]
    push_cast;linarith
  . have hu3 : (3 : ℝ)≤(u : ℝ):=by exact_mod_cast (by omega : 3≤u)
    let t : ℝ:=(p : ℝ) - (u : ℝ);have ht : 0≤t:=by dsimp only [t];linarith
    have v5 : (p : ℝ)=(u : ℝ)+t:=by dsimp only [t];ring
    rw [v5]
    have v1 : ((u : ℝ) - 1)*(2*((u : ℝ)+t) - 1)*((u : ℝ)+((u : ℝ)+t))^2 -
        ((2*((u : ℝ)+t)+1)*(u : ℝ) - ((u : ℝ)+t))^2 =
        4*(u : ℝ)^2*((u : ℝ)^2 - 3*(u : ℝ)+1) +
        4*(u : ℝ)*t*(2*(u : ℝ)^2 - 4*(u : ℝ)+1) +
        (u : ℝ)*(6*(u : ℝ) - 7)*t^2+2*((u : ℝ) - 1)*t^3:=by ring
    have v3 : 0≤(u : ℝ)^2 - 3*(u : ℝ)+1:=by nlinarith only [hu3]
    have v4 : 0≤2*(u : ℝ)^2 - 4*(u : ℝ)+1:=by nlinarith only [hu3]
    have ht1 : 0≤4*(u : ℝ)^2*((u : ℝ)^2 - 3*(u : ℝ)+1):=mul_nonneg (by positivity) v3
    have ht2 : 0≤4*(u : ℝ)*t*(2*(u : ℝ)^2 - 4*(u : ℝ)+1):=mul_nonneg (by positivity) v4
    have ht3 : 0≤(u : ℝ)*(6*(u : ℝ) - 7)*t^2:=mul_nonneg (mul_nonneg (by linarith only [hu3]) (by linarith only [hu3])) (sq_nonneg t)
    have ht4 : 0≤2*((u : ℝ) - 1)*t^3:=mul_nonneg (by linarith only [hu3]) (pow_nonneg ht 3)
    linarith only [v1,ht1,ht2,ht3,ht4]
lemma Xs {p u : ℕ} (hp : 5≤p) (hu : 2≤u) (h2u : 2*u≤p) :
    Bp p (u*(p - 1)+1)≤1 / (u : ℝ):=by
  have v0 : (0 : ℝ)<(u : ℝ):=by exact_mod_cast (by omega : 0<u)
  have hu_R : (2 : ℝ)≤(u : ℝ):=by exact_mod_cast hu
  have h2u_R : 2*(u : ℝ)≤(p : ℝ):=by exact_mod_cast h2u
  rw [Xq (by omega) (by positivity) (by
    have : (p : ℝ)*(1 / (u : ℝ))≤(p : ℝ):=by
      rw [mul_one_div,div_le_iff₀ v0];nlinarith
    linarith)]
  have v3 : ((u*(p - 1)+1 : ℕ) : ℝ)=(u : ℝ)*((p : ℝ) - 1)+1:=by
    rw [yC,Ys,Za (by omega)];push_cast;rfl
  rw [v3];have v1 : (0 : ℝ)<(u : ℝ)^2:=sq_pos_of_pos v0
  suffices h : (u : ℝ)^2*((2*(p : ℝ)+1 - (p : ℝ)*(1 / (u : ℝ)))^2) ≤
      (u : ℝ)^2*(((u : ℝ)*((p : ℝ) - 1)+1)*(1+(p : ℝ)*(1 / (u : ℝ)))^2) by
    exact le_of_mul_le_mul_left h v1
  have h1 : (u : ℝ)^2*(2*(p : ℝ)+1 - (p : ℝ)*(1 / (u : ℝ)))^2 =
      ((2*(p : ℝ)+1)*(u : ℝ) - (p : ℝ))^2:=by field_simp [v0.ne']
  have h2 : (u : ℝ)^2*(((u : ℝ)*((p : ℝ) - 1)+1)*(1+(p : ℝ)*(1 / (u : ℝ)))^2) =
      ((u : ℝ)*((p : ℝ) - 1)+1)*((u : ℝ)+(p : ℝ))^2:=by field_simp [v0.ne']
  rw [h1,h2];let t : ℝ:=(p : ℝ) - 2*(u : ℝ);have ht : 0≤t:=by dsimp only [t];linarith
  have v2 : (p : ℝ)=2*(u : ℝ)+t:=by dsimp only [t];ring
  rw [v2]
  have hdiff : ((u : ℝ)*(2*(u : ℝ)+t - 1)+1)*((u : ℝ)+(2*(u : ℝ)+t))^2 -
      ((2*(2*(u : ℝ)+t)+1)*(u : ℝ) - (2*(u : ℝ)+t))^2 =
      (u : ℝ)*(2*(u : ℝ)^3 - (u : ℝ)^2+8*(u : ℝ) +
        5*(u : ℝ)^2*t+6*(u : ℝ)*t+4*(u : ℝ)*t^2 +
        t^3+3*t^2+4*t):=by ring
  have hpos : 0≤2*(u : ℝ)^3 - (u : ℝ)^2+8*(u : ℝ) +
      5*(u : ℝ)^2*t+6*(u : ℝ)*t+4*(u : ℝ)*t^2 +
      t^3+3*t^2+4*t:=by
    have : 0≤(u : ℝ)^2*(2*(u : ℝ) - 1):=by nlinarith
    have : 0≤t^3:=pow_nonneg ht 3;nlinarith [sq_nonneg t]
  nlinarith
lemma Xt {p u κ s : ℕ} (hp : 5≤p) (hu : 2≤u) (hup : u<p)
    (hs1 : 1≤ s) (hsu : s≤u - 1) (v3 : p=κ*u+s) :
    Bp p ((u - 1)*(p - 1)+1)≤((κ+1 : ℕ) : ℝ) / (p : ℝ):=by
  have v6 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast (by omega : 0<p)
  have hκ1 : 1≤κ:=by
    by_contra h0;push Not at h0
    have : κ=0:=by omega
    rw [this,zero_mul,zero_add] at v3;omega
  have hκ_lt : κ+1≤p:=by nlinarith
  have hpy : (p : ℝ)*(((κ+1 : ℕ) : ℝ) / (p : ℝ))=(κ : ℝ)+1:=by
    push_cast;field_simp [v6.ne']
  rw [Xq (by omega) (by positivity) (by
    rw [hpy];have h1 : ((κ+1 : ℕ) : ℝ)≤(p : ℝ):=by exact_mod_cast hκ_lt
    push_cast at h1;linarith)]
  rw [hpy]
  have v9 : (((u - 1)*(p - 1)+1 : ℕ) : ℝ)=((u : ℝ) - 1)*((p : ℝ) - 1)+1:=by
    rw [yC,Ys,Za (by omega),Za (by omega)];push_cast;rfl
  rw [v9];have hpR : (p : ℝ)=(κ : ℝ)*(u : ℝ)+(s : ℝ):=by exact_mod_cast v3
  rw [hpR]
  let F : ℝ→ℝ:=fun x =>
    (((u : ℝ) - 1)*((κ : ℝ)*(u : ℝ)+x - 1)+1)*(1+((κ : ℝ)+1))^2 -
    (2*((κ : ℝ)*(u : ℝ)+x)+1 - ((κ : ℝ)+1))^2
  suffices hF : 0≤F (s : ℝ) by dsimp only [F] at hF;linarith
  have v0 : (1 : ℝ)≤(s : ℝ):=by exact_mod_cast hs1
  have v2 : (s : ℝ)≤(u : ℝ) - 1:=by
    have : ((s : ℕ) : ℝ)≤((u - 1 : ℕ) : ℝ):=by exact_mod_cast hsu
    rwa [Za (by omega),yN] at this
  have hκ_R : (1 : ℝ)≤(κ : ℝ):=by exact_mod_cast hκ1
  have v1 : (2 : ℝ)≤(u : ℝ):=by exact_mod_cast hu
  have hF1 : 0≤F 1:=by
    have hid : F 1=(κ : ℝ)*((u : ℝ) - 1)*((κ : ℝ)^2*(u : ℝ)+4*(u : ℝ) - 8):=by
      dsimp only [F];ring
    rw [hid];have h1 : 0≤(κ : ℝ)^2*(u : ℝ)+4*(u : ℝ) - 8:=by nlinarith only [hκ_R,v1]
    exact mul_nonneg (mul_nonneg (by linarith only [hκ_R]) (by linarith only [v1])) h1
  have hFu : 0≤F ((u : ℝ) - 1):=by
    by_cases hκ_eq : κ=1
    . subst hκ_eq
      have hid : F ((u : ℝ) - 1)=2*((u : ℝ) - 3)^2+(u : ℝ)*0:=by dsimp only [F];ring
      have v8 : F ((u : ℝ) - 1)=2*((u : ℝ) - 3)^2:=by dsimp only [F];norm_num;ring
      rw [v8];positivity
    . have hκ2 : (2 : ℝ)≤(κ : ℝ):=by exact_mod_cast (by omega : 2≤κ)
      let v : ℝ:=(u : ℝ) - 2;have hv : 0≤v:=by dsimp only [v];linarith
      have va : (u : ℝ)=v+2:=by dsimp only [v];ring
      have hid : F ((u : ℝ) - 1) =
          (κ : ℝ)^2*((κ : ℝ)+1)*v^2 +
          (3*(κ : ℝ)^3+(κ : ℝ)^2 - 4*(κ : ℝ) - 4)*v+2*(κ : ℝ)^3:=by
        dsimp only [F];rw [va];ring
      rw [hid]
      have h1 : 0≤3*(κ : ℝ)^3+(κ : ℝ)^2 - 4*(κ : ℝ) - 4:=by
        have : 3*(κ : ℝ)^3+(κ : ℝ)^2 - 4*(κ : ℝ) - 4 =
            3*((κ : ℝ) - 2)^3+19*((κ : ℝ) - 2)^2+36*((κ : ℝ) - 2)+16:=by ring
        nlinarith [pow_nonneg (by linarith : 0≤(κ : ℝ) - 2) 3]
      nlinarith [sq_nonneg v,pow_nonneg (by linarith : 0≤(κ : ℝ)) 3]
  by_cases hu2 : u=2
  . subst hu2
    have v4 : s=1:=by omega
    rw [v4];simpa using hF1
  . have hu3 : (3 : ℝ)≤(u : ℝ):=by exact_mod_cast (by omega : 3≤u)
    have v7 : ((u : ℝ) - 2)*F (s : ℝ) =
        ((u : ℝ) - 1 - (s : ℝ))*F 1+((s : ℝ) - 1)*F ((u : ℝ) - 1) +
        4*((u : ℝ) - 2)*((s : ℝ) - 1)*((u : ℝ) - 1 - (s : ℝ)):=by
      dsimp only [F];ring
    have v5 : 0≤((u : ℝ) - 1 - (s : ℝ))*F 1+((s : ℝ) - 1)*F ((u : ℝ) - 1) +
        4*((u : ℝ) - 2)*((s : ℝ) - 1)*((u : ℝ) - 1 - (s : ℝ)):=by
      have ha : 0≤((u : ℝ) - 1 - (s : ℝ))*F 1:=mul_nonneg (by linarith only [v2]) hF1
      have hb : 0≤((s : ℝ) - 1)*F ((u : ℝ) - 1):=mul_nonneg (by linarith only [v0]) hFu
      have hc : 0≤4*((u : ℝ) - 2)*((s : ℝ) - 1)*((u : ℝ) - 1 - (s : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hu3])) (by linarith only [v0])) (by linarith only [v2])
      linarith only [ha,hb,hc]
    nlinarith only [v7,v5,hu3]
lemma Xu {K : Type} [Field K] {p : ℕ} {κ : K} (hκ : κ≠0) (f : S2 K) :
    U1 p (z3 κ*f)=U1 p f:=by
  have hnu : ∀ e : ℕ,nu p (z3 κ*f) e=nu p f e:=fun e=>by
    unfold nu
    congr 1;funext N
    rw [mul_pow,← map_pow]
    exact propext ⟨fun v1 v0=>v1 (zE _ (z3 (κ^N)) v0),
      fun v1 v0=>v1 (by
        have h1:=zE _ (z3 (κ^N)⁻¹) v0
        rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero N hκ),map_one,one_mul] at h1)⟩
  unfold U1;simp_rw [hnu]
lemma Xv {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {A B : ℕ} (hA : 2≤A) (hB : 2≤B) (hpA : ¬ p ∣ A) (hpB : ¬ p ∣ B)
    {u v : K} (hu : u≠0) (hv : v≠0)
    {f : S2 K} (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)]
    (v1 : ((A*B : ℕ) : ENat)≤zb (wVec A B) f)
    (hin : xS A B (A*B) f=z1 u*z0 1^A+z1 v*z0 0^B) :
    Bp p (z8 K (U2 f))≤U1 p f:=by
  let g : P2 K:=z1 u*z0 1^A+z1 v*z0 0^B;have hAB : A+B≤A*B:=by nlinarith
  have hDa : A<A*B:=by nlinarith
  have hDc : B<A*B:=by nlinarith
  have vg : Qy A B (A*B) g:=by
    dsimp only [g];rw [← hin];exact xU (by omega) (by omega) f
  have v2 : (A : K)≠0:=fun h0=>hpA ((zO K p A).mp h0);have v5 : (B : K)≠0:=fun h0=>hpB ((zO K p B).mp h0)
  have v6 : z7 0 g=z1 (v*(B : K))*z0 0^(B - 1):=by
    dsimp only [g]
    simp only [map_add,ZB,Z7,Ze,
      yu,yt (by decide : (1 : Fin 2)≠0),
      smul_eq_mul,nsmul_eq_mul,map_mul,map_natCast,mul_zero,zero_mul,add_zero,zero_add,mul_one]
    ring
  have v4 : z7 1 g=z1 (u*(A : K))*z0 1^(A - 1):=by
    dsimp only [g]
    simp only [map_add,ZB,Z7,Ze,
      yu,yt (by decide : (0 : Fin 2)≠1),
      smul_eq_mul,nsmul_eq_mul,map_mul,map_natCast,mul_zero,zero_mul,add_zero,zero_add,mul_one]
    ring
  have vb : z7 0 g≠0:=by
    rw [v6];exact mul_ne_zero (fun h=>mul_ne_zero hv v5 (yf (Fin 2) K (by simpa using h)))
      (pow_ne_zero _ (zH (0 : Fin 2)))
  have va : z7 1 g≠0:=by
    rw [v4];exact mul_ne_zero (fun h=>mul_ne_zero hu v2 (yf (Fin 2) K (by simpa using h)))
      (pow_ne_zero _ (zH (1 : Fin 2)))
  have v9 : IsRelPrime (QK A B (z7 0 g))
      (QK A B (z7 1 g)):=by
    rw [v6,v4]
    simp only [map_mul,map_pow,QK,ZW,ZV,
      Zc,zn,zs,← pow_mul]
    have hu0 : IsUnit (z1 (v*(B : K)) : P2 K):=(IsUnit.mk0 _ (mul_ne_zero hv v5)).map z1;have hu1 : IsUnit (z1 (u*(A : K)) : P2 K):=(IsUnit.mk0 _ (mul_ne_zero hu v2)).map z1;rw [← map_mul,← map_mul,mul_comm (z1 (v*(B : K))),mul_comm (z1 (u*(A : K)))];exact ((xi (A*(B - 1)) (B*(A - 1))).mul_left (hu0.isRelPrime_left)).mul_right (hu1.isRelPrime_right)
  have v0:=xa hp (by omega) (by omega) hDa hDc v1
    (by dsimp only [g];rw [← hin,xW (by omega) (by omega)]) vg vb va v9
  have vh:=weighted_milnor_bound_of_ord (by omega) (by omega) hDa hDc hf v1
  have ⟨_,ve⟩:=X5 (by omega) (by omega) hAB vh
  have vd:=Xp hp.pos (by exact ve)
  have hS_le1 : ((A : ℝ)+(B : ℝ)) / ((A*B : ℕ) : ℝ)≤1:=by
    rw [div_le_one (by exact_mod_cast (by nlinarith : 0<A*B))]
    exact_mod_cast hAB
  have v7 : (0 : ℝ)<((A*B : ℕ) : ℝ):=by exact_mod_cast (by nlinarith : 0<A*B)
  have v3 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
  have vc : min (1 : ℝ) (((A+B : ℝ) / ((A*B : ℕ) : ℝ)) -
      max 0 (((A*B : ℕ) : ℝ) - (A : ℝ) - (B : ℝ)) / ((p : ℝ)*((A*B : ℕ) : ℝ))) =
      ((p+1 : ℝ)*(((A : ℝ)+(B : ℝ)) / ((A*B : ℕ) : ℝ)) - 1) / (p : ℝ):=by
    have vf : 0≤((A*B : ℕ) : ℝ) - (A : ℝ) - (B : ℝ):=by
      have : (A : ℝ)+(B : ℝ)≤((A*B : ℕ) : ℝ):=by exact_mod_cast hAB
      linarith
    rw [max_eq_right vf]
    have v8 : ((A+B : ℝ) / ((A*B : ℕ) : ℝ)) -
        (((A*B : ℕ) : ℝ) - (A : ℝ) - (B : ℝ)) / ((p : ℝ)*((A*B : ℕ) : ℝ)) =
        ((p+1 : ℝ)*(((A : ℝ)+(B : ℝ)) / ((A*B : ℕ) : ℝ)) - 1) / (p : ℝ):=by
      field_simp [v7.ne',v3.ne'];ring
    rw [v8,min_eq_right];rw [div_le_one v3];nlinarith
  rw [vc] at v0;exact vd.trans v0
set_option maxHeartbeats 800000 in
theorem Xw {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} (hp : p.Prime) [CharP K p]
    (hp5 : 5≤p)
    {f : S2 K} (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)]
    {m : ℕ} (ve : m≤p) (v7 : f.order=(m : ENat))
    (hμ_lt : z8 K (U2 f)<p^2)
    {a c D α β r : ℕ} {κ : K} {η : Fin r→K} {d : Fin r→ℕ}
    (ha : 1≤a) (hac : a≤c) (vH : ZX a c) (vm : a+c<D) (hr : 1≤r)
    (hκ : κ≠0) (hη_ne : ∀ i,η i≠0) (hη_inj : Zj η) (v5 : ∀ i,1≤d i)
    (v0 : D=a*α+c*β+a*c*∑ i : Fin r,d i)
    (hα_bd : α*(a+c)≤D) (hβ_bd : β*(a+c)≤D) (vp : ∀ i,d i*(a+c)≤D)
    (v3 : (D : ENat)≤zb (wVec a c) f)
    (vO : xS a c D f=z1 κ*z0 0^α*z0 1^β *
      ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i)
    (hpa : ¬ p ∣ a) (hpc : ¬ p ∣ c) :
    Bp p (z8 K (U2 f))≤U1 p f:=by
  let g₀ : P2 K:=z0 0^α*z0 1^β *
    ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i
  have hc : 1≤c:=ha.trans hac;have v1 : (0 : ℝ)<(D : ℝ):=by exact_mod_cast (by omega : 0<D)
  have v8 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
  let S : ℝ:=(a+c : ℝ) / (D : ℝ)
  have vj : U1 p (g₀ : S2 K)≤U1 p f:=by
    have h1:=qq hp.two_le (wVec a c) v3;rw [← xW ha hc,vO] at h1
    have vT : ((z1 κ*z0 0^α*z0 1^β *
        ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i : P2 K) : S2 K) =
        z3 κ*(g₀ : S2 K):=by
      dsimp only [g₀];push_cast;ring
    rw [vT,Xu hκ] at h1;exact h1
  have vD:=weighted_milnor_bound_of_ord ha hc (by omega) (by omega) hf v3
  have ⟨hμ1,vd⟩:=X5 ha hc vm.le vD
  have vE : Bp p (z8 K (U2 f))≤S - (1 - S) / (p : ℝ):=by
    have h1:=Xp hp.pos (by exact vd)
    have h2 : ((p+1 : ℝ)*S - 1) / (p : ℝ)=S - (1 - S) / (p : ℝ):=by field_simp [v8.ne'];ring
    rwa [h2] at h1
  by_cases vf : S≤U1 p (g₀ : S2 K)
  . exact (Xo hp.pos hμ1).trans ((vd.trans vf).trans vj)
  push Not at vf
  have h45:=xM hp ha hc (by simp : c=c*p^0) hpa hpc hr η hη_ne hη_inj d v5
    (by rwa [← v0])
  let N : ℕ:=a*c*r+(if α=0 then 0 else 1)+(if β=0 then 0 else 1)
  have hgap : S - U1 p (g₀ : S2 K)≤((N - 2 : ℕ) : ℝ) / ((p : ℝ)*(D : ℝ)):=by
    rcases h45 with vK | ⟨vX,vY,e_bin,vt,vq,vV,vv,vL,vs,vG,_,_,vP⟩
    . simpa [N,S,g₀,← v0] using vK
    . exfalso
      have vz : vX=0:=by
        by_cases hα0 : α=0
        . exact vV hα0
        . have h1:=vv (Zf hα0)
          have h2 : (vX : ℝ)<(a : ℝ):=by
            have hαR : S*(α : ℝ)≤1:=by
              dsimp only [S];rw [div_mul_eq_mul_div,div_le_one v1,mul_comm];exact_mod_cast hα_bd
            have haR : (0 : ℝ)<(a : ℝ):=by exact_mod_cast ha
            have : S*((a*α : ℕ) : ℝ)=(a : ℝ)*(S*(α : ℝ)):=by push_cast;ring
            have h1' : (vX : ℝ)<(a+c : ℝ) / (D : ℝ)*(a*α : ℝ):=by rwa [← v0] at h1
            dsimp only [S] at this hαR;nlinarith
          have hlt : vX<a:=by exact_mod_cast h2
          obtain ⟨q,rfl⟩:=vt
          cases q with | zero=>simp | succ q=>nlinarith
      have vS : vY=0:=by
        by_cases hβ0 : β=0
        . exact vL hβ0
        . have h1:=vs (Zf hβ0)
          have h2 : (vY : ℝ)<(c : ℝ):=by
            have hβR : S*(β : ℝ)≤1:=by
              dsimp only [S];rw [div_mul_eq_mul_div,div_le_one v1,mul_comm];exact_mod_cast hβ_bd
            have hcR : (0 : ℝ)<(c : ℝ):=by exact_mod_cast hc
            have h1' : (vY : ℝ)<(a+c : ℝ) / (D : ℝ)*(c*β : ℝ):=by rwa [← v0] at h1
            dsimp only [S] at hβR;nlinarith
          have hlt : vY<c:=by exact_mod_cast h2
          obtain ⟨q,rfl⟩:=vq
          cases q with | zero=>simp | succ q=>nlinarith
      have vo : ∀ i : Fin r,e_bin i=0:=fun i=>by
        have h1:=vG i;simp only [pow_zero,one_mul] at h1
        have h2 : (e_bin i : ℝ)<1:=by
          have hdR : S*(d i : ℝ)≤1:=by
            dsimp only [S];rw [div_mul_eq_mul_div,div_le_one v1,mul_comm];exact_mod_cast vp i
          have h1' : (e_bin i : ℝ)<(a+c : ℝ) / (D : ℝ)*(d i : ℝ):=by rwa [← v0] at h1
          dsimp only [S] at hdR;linarith
        have hlt : e_bin i<1:=by exact_mod_cast h2
        omega
      have vy:=vP vz;simp only [vS,vo,Finset.sum_const_zero,mul_zero,add_zero] at vy;omega
  by_cases v4 : N - 2≤D - a - c
  . have h1 : ((N - 2 : ℕ) : ℝ) / ((p : ℝ)*(D : ℝ))≤(1 - S) / (p : ℝ):=by
      have vi : (1 - S) / (p : ℝ)=((D - a - c : ℕ) : ℝ) / ((p : ℝ)*(D : ℝ)):=by
        have h1' : ((D - a - c : ℕ) : ℝ)=(D : ℝ) - (a : ℝ) - (c : ℝ):=by
          have : D - a - c+(a+c)=D:=by omega
          have h2' : ((D - a - c : ℕ) : ℝ)+((a+c : ℕ) : ℝ)=(D : ℝ):=by exact_mod_cast this
          push_cast at h2';linarith
        rw [h1'];dsimp only [S];field_simp [v8.ne',v1.ne'];ring
      rw [vi];exact div_le_div_of_nonneg_right (by exact_mod_cast v4) (mul_pos v8 v1).le
    linarith
  ·
    have hd_sum_ge : r≤∑ i : Fin r,d i:=by
      calc r=∑ _i : Fin r,1:=by simp
        _≤∑ i : Fin r,d i:=y4 fun i _=>v5 i
    have v9 : ∑ i : Fin r,d i=r:=by
      by_contra hne
      have hgt : r+1≤∑ i : Fin r,d i:=by omega
      apply v4
      have hα_term : (if α=0 then 0 else 1)≤a*α:=by
        split_ifs with h0
        . omega
        . exact Z2 ha (Zf h0)
      have hβ_term : (if β=0 then 0 else 1)≤c*β:=by
        split_ifs with h0
        . omega
        . exact Z2 hc (Zf h0)
      have hac_term : a+c≤a*c+1:=by nlinarith only [ha,hc]
      dsimp only [N]
      have h1 : a*c*r+a*c≤a*c*∑ i : Fin r,d i:=by
        have h1' : a*c*(r+1)≤a*c*∑ i : Fin r,d i:=zF (a*c) hgt;have h2 : a*c*(r+1)=a*c*r+a*c:=by ring
        omega
      have vi : D - a - c=D - (a+c):=Nat.sub_sub D a c;omega
    have vx : ∀ i : Fin r,d i=1:=fun i=>by
      by_contra hne
      have hge2 : 2≤d i:=by have:=v5 i;omega
      have hsum_gt : r<∑ j : Fin r,d j :=
        calc r=∑ _j : Fin r,1:=by simp
          _<∑ j : Fin r,d j:=z0G (fun j _=>v5 j) ⟨i,zo i,by omega⟩
      omega
    have vU : 2≤a*r:=by
      by_contra hlt;push Not at hlt
      have ha1 : a=1:=by nlinarith only [ha,hr,hlt]
      have hr1 : r=1:=by nlinarith only [ha,hr,hlt]
      subst ha1 hr1;rw [v9,one_mul,mul_one] at v0
      by_cases hβ0 : β=0
      . rw [hβ0,mul_zero,add_zero] at v0
        have hα1 : α≤1:=by nlinarith only [hα_bd,v0,hc]
        omega
      . apply v4
        dsimp only [N];have h1 : (if β=0 then 0 else 1)=1:=if_neg hβ0;have h2 : (if α=0 then 0 else 1)≤α:=by split_ifs <;> omega
        have hβ1 : 1≤β:=Zf hβ0;have hcβ : c≤c*β:=ZM c hβ1;rw [h1];omega
    have vI : a<c:=by
      by_contra hge
      have heq : a=c:=by omega
      have vu : ZX c c:=heq ▸ vH;have hc1 : c=1:=z1T (by rw [← vu.gcd_eq_one];exact Nat.dvd_gcd dvd_rfl dvd_rfl)
      have ha1 : a=1:=heq.trans hc1;subst ha1 hc1;apply v4;dsimp only [N];have h1 : (if α=0 then 0 else 1)≤α:=by split_ifs <;> omega
      have h2 : (if β=0 then 0 else 1)≤β:=by split_ifs <;> omega
      omega
    have vC : ¬ p ∣ r:=by
      intro hpr;have vW : p≤r:=Y7 hr hpr
      have va : D≤c*m:=by
        have vQ : ∃ e : Fin 2 →₀ ℕ,z5 e f≠0∧e 0+e 1=m:=by
          obtain ⟨e,hce,vg⟩:=(z0z.mp v7).1;exact ⟨e,hce,by rwa [← q5]⟩
        obtain ⟨e,hce,vg⟩:=vQ
        have hwt : D≤a*e 0+c*e 1:=by
          by_contra hlt;push Not at hlt
          exact hce ((weightedOrder_ge_iff (wVec a c) f D).mp v3 e (by rw [weight_wVec];exact hlt))
        nlinarith only [hwt,vg,hac]
      have v6 : c*(a*r)≤D:=by rw [v0,v9];nlinarith only []
      have vk : a*r=p:=by nlinarith only [ha,hc,vW,ve,va,v6]
      have vF : m=p:=by nlinarith only [hc,ve,va,v6,vk]
      have vR : D=c*p:=by nlinarith only [va,v6,vk,vF]
      have vb : ∀ e : Fin 2 →₀ ℕ,e 0+e 1=p→e 0≠0→z5 e f=0:=by
        intro e vJ he0;have vr : 1≤e 0:=Zf he0;have hlt : a*e 0+c*e 1<D:=by rw [vR];nlinarith only [vI,vJ,vr]
        exact (weightedOrder_ge_iff (wVec a c) f D).mp v3 e (by rw [weight_wVec];exact hlt)
      have vl : (p : ENat)≤(za K (0 : Fin 2) f).order:=by
        rw [← weightedOrder_ge_iff_one,weightedOrder_ge_iff];intro d hd;rw [weight_wVec,one_mul,one_mul] at hd;rw [zU]
        by_cases hlt : d 0+1+d 1<p
        . have hz:=(weightedOrder_ge_iff (wVec 1 1) f m).mp ((weightedOrder_ge_iff_one f m).mpr (by rw [v7]))
            (d+z9 (0 : Fin 2) (1 : ℕ)) (by rw [weight_wVec];simp;omega)
          rw [hz,zero_mul]
        . have heq : (d+z9 (0 : Fin 2) (1 : ℕ)) 0+(d+z9 (0 : Fin 2) (1 : ℕ)) 1=p:=by simp;omega
          rw [vb _ heq (by simp),zero_mul]
      have vn : (p : ENat)≤(za K (1 : Fin 2) f).order:=by
        rw [← weightedOrder_ge_iff_one,weightedOrder_ge_iff];intro d hd;rw [weight_wVec,one_mul,one_mul] at hd;rw [zU]
        by_cases hlt : d 0+(d 1+1)<p
        . have hz:=(weightedOrder_ge_iff (wVec 1 1) f m).mp ((weightedOrder_ge_iff_one f m).mpr (by rw [v7]))
            (d+z9 (1 : Fin 2) (1 : ℕ)) (by rw [weight_wVec];simp;omega)
          rw [hz,zero_mul]
        . by_cases hd0 : d 0≠0
          . have heq : (d+z9 (1 : Fin 2) (1 : ℕ)) 0+(d+z9 (1 : Fin 2) (1 : ℕ)) 1=p:=by simp;omega
            rw [vb _ heq (by simpa using hd0),zero_mul]
          . push Not at hd0
            have hd1 : d 1+1=p:=by omega
            have vw : ((d 1 : K)+1)=0:=by
              have : ((d 1+1 : ℕ) : K)=0:=(zO K p (d 1+1)).mpr (by rw [hd1])
              simpa using this
            rw [vw,mul_zero]
      have vc:=pderiv_zero_ne_zero_of_finite_milnor hf;have vh:=xZ hf
      have vN : p≤(za K (0 : Fin 2) f).order.toNat:=by
        rw [← Z9 (Zk.not.mpr vc)] at vl
        exact_mod_cast vl
      have vB : p≤(za K (1 : Fin 2) f).order.toNat:=by
        rw [← Z9 (Zk.not.mpr vh)] at vn
        exact_mod_cast vn
      have h1:=Qc 1 1 one_pos one_pos hf vc vh (by
        rw [show wVec 1 1=(1 : Fin 2→ℕ) by ext i;fin_cases i <;> rfl];change 1≤(za K 0 f).order.toNat;omega)
        (by rw [show wVec 1 1=(1 : Fin 2→ℕ) by ext i;fin_cases i <;> rfl];change 1≤(za K 1 f).order.toNat;omega)
      have vM : wVec 1 1=(1 : Fin 2→ℕ):=by ext i;fin_cases i <;> rfl
      rw [vM] at h1
      change (za K 0 f).order.toNat*(za K 1 f).order.toNat ≤
        1*1*z8 K (U2 f) at h1
      have hp2_le : p^2≤z8 K (U2 f):=by
        have:=Zv vN vB;nlinarith
      omega
    have vA : ¬ p ∣ a*c*r:=fun h=>by
      rcases hp.dvd_mul.mp h with h1 | h2
      . exact (hp.dvd_mul.mp h1).elim hpa hpc
      . exact vC h2
    have v2 : D=a*α+c*β+a*c*r:=by rwa [v9] at v0
    have h54:=xb hp ha hac hr vU η hη_ne hη_inj vA
      (by rw [← v2,div_le_one v1];exact_mod_cast vm.le)
      (by rw [← v2,div_mul_eq_mul_div,div_le_one v1,mul_comm];exact_mod_cast hα_bd)
      (by rw [← v2,div_mul_eq_mul_div,div_le_one v1,mul_comm];exact_mod_cast hβ_bd)
    have hg₀_eq : g₀=z0 0^α*z0 1^β *
        ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c):=by
      dsimp only [g₀];congr 1;refine zX rfl fun i _=>by rw [vx i,pow_one]
    dsimp only at h54;rw [← hg₀_eq,← v2] at h54;exact vE.trans (h54.trans vj)
lemma Xx {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {f : S2 K} (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)]
    (v6 : (p : ENat)≤f.order)
    (v1 : ∀ e : Fin 2 →₀ ℕ,e 0+e 1=p→e 0≠0→z5 e f=0) :
    p^2≤z8 K (U2 f):=by
  have v5 : (p : ENat)≤(za K (0 : Fin 2) f).order:=by
    rw [← weightedOrder_ge_iff_one,weightedOrder_ge_iff];intro d hd;rw [weight_wVec,one_mul,one_mul] at hd;rw [zU]
    by_cases hlt : d 0+1+d 1<p
    . have hz:=(weightedOrder_ge_iff (wVec 1 1) f p).mp ((weightedOrder_ge_iff_one f p).mpr v6)
        (d+z9 0 1) (by rw [weight_wVec];simp;omega)
      rw [hz,zero_mul]
    . have heq : (d+z9 (0 : Fin 2) (1 : ℕ)) 0+(d+z9 (0 : Fin 2) (1 : ℕ)) 1=p:=by simp;omega
      rw [v1 _ heq (by simp),zero_mul]
  have v4 : (p : ENat)≤(za K (1 : Fin 2) f).order:=by
    rw [← weightedOrder_ge_iff_one,weightedOrder_ge_iff];intro d hd;rw [weight_wVec,one_mul,one_mul] at hd;rw [zU]
    by_cases hlt : d 0+(d 1+1)<p
    . have hz:=(weightedOrder_ge_iff (wVec 1 1) f p).mp ((weightedOrder_ge_iff_one f p).mpr v6)
        (d+z9 1 1) (by rw [weight_wVec];simp;omega)
      rw [hz,zero_mul]
    . by_cases hd0 : d 0≠0
      . have heq : (d+z9 (1 : Fin 2) (1 : ℕ)) 0+(d+z9 (1 : Fin 2) (1 : ℕ)) 1=p:=by simp;omega
        rw [v1 _ heq (by simpa using hd0),zero_mul]
      . push Not at hd0
        have hd1 : d 1+1=p:=by omega
        have v7 : ((d 1 : K)+1)=0:=by
          have : ((d 1+1 : ℕ) : K)=0:=(zO K p (d 1+1)).mpr (by rw [hd1])
          simpa using this
        rw [v7,mul_zero]
  have v2:=pderiv_zero_ne_zero_of_finite_milnor hf;have v3:=xZ hf
  have v9 : p≤(za K (0 : Fin 2) f).order.toNat:=by
    rw [← Z9 (Zk.not.mpr v2)] at v5
    exact_mod_cast v5
  have v8 : p≤(za K (1 : Fin 2) f).order.toNat:=by
    rw [← Z9 (Zk.not.mpr v3)] at v4
    exact_mod_cast v4
  have v0 : wVec 1 1=(1 : Fin 2→ℕ):=by ext i;fin_cases i <;> rfl
  have h1:=Qc 1 1 one_pos one_pos hf v2 v3
    (by rw [v0];change 1≤(za K 0 f).order.toNat;have:=hp.pos;omega)
    (by rw [v0];change 1≤(za K 1 f).order.toNat;have:=hp.pos;omega)
  rw [v0] at h1
  change (za K 0 f).order.toNat*(za K 1 f).order.toNat ≤
    1*1*z8 K (U2 f) at h1
  have:=Zv v9 v8
  nlinarith
set_option maxHeartbeats 800000 in
theorem Xy {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} (hp : p.Prime) [CharP K p]
    (hp5 : 5≤p)
    {f : S2 K} (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)]
    {m : ℕ} (vr : m≤p) (vp : f.order=(m : ENat))
    (hμ_lt : z8 K (U2 f)<p^2)
    {a c D α β r : ℕ} {κ : K} {η : Fin r→K} {d : Fin r→ℕ}
    (ha : 1≤a) (hac : a≤c) (Vb : ZX a c) (VR : a+c<D) (hr : 1≤r)
    (hκ : κ≠0) (hη_ne : ∀ i,η i≠0) (hη_inj : Zj η) (vd : ∀ i,1≤d i)
    (v3 : D=a*α+c*β+a*c*∑ i : Fin r,d i)
    (hα_bd : α*(a+c)≤D) (hβ_bd : β*(a+c)≤D) (hd_bd : ∀ i,d i*(a+c)≤D)
    (v5 : (D : ENat)≤zb (wVec a c) f)
    (vN : xS a c D f=z1 κ*z0 0^α*z0 1^β *
      ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i)
    (Vx : p ∣ a*c) :
    Bp p (z8 K (U2 f))≤U1 p f:=by
  let g₀ : P2 K:=z0 0^α*z0 1^β *
    ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i
  have hc : 1≤c:=ha.trans hac;have vi : (0 : ℝ)<(D : ℝ):=by exact_mod_cast (by omega : 0<D)
  have v6 : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
  let S : ℝ:=(a+c : ℝ) / (D : ℝ)
  have v9 : U1 p (g₀ : S2 K)≤U1 p f:=by
    have h1:=qq hp.two_le (wVec a c) v5;rw [← xW ha hc,vN] at h1
    have VP : ((z1 κ*z0 0^α*z0 1^β *
        ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i : P2 K) : S2 K) =
        z3 κ*(g₀ : S2 K):=by
      dsimp only [g₀];push_cast;ring
    rw [VP,Xu hκ] at h1;exact h1
  have vk:=weighted_milnor_bound_of_ord ha hc (by omega) (by omega) hf v5
  have ⟨hμ1,vz⟩:=X5 ha hc VR.le vk
  have hBp_le_S : Bp p (z8 K (U2 f))≤S - (1 - S) / (p : ℝ):=by
    have h1:=Xp hp.pos (by exact vz)
    have h2 : ((p+1 : ℝ)*S - 1) / (p : ℝ)=S - (1 - S) / (p : ℝ):=by field_simp [v6.ne'];ring
    rwa [h2] at h1
  by_cases vC : S≤U1 p (g₀ : S2 K)
  . exact (Xo hp.pos hμ1).trans ((vz.trans vC).trans v9)
  push Not at vC
  have va : D≤c*m:=by
    obtain ⟨e,hce,hdeg⟩:=(z0z.mp vp).1;have hsum : e 0+e 1=m:=by rwa [← q5]
    have hwt : D≤a*e 0+c*e 1:=by
      by_contra hlt;push Not at hlt
      exact hce ((weightedOrder_ge_iff (wVec a c) f D).mp v5 e (by rw [weight_wVec];exact hlt))
    nlinarith
  have ve : 1≤∑ i : Fin r,d i :=
    (vd ⟨0,hr⟩).trans (ZH (fun _ _=>Z4 _) (zo _))
  have hpa : ¬ p ∣ a:=by
    intro vc;have vM : p≤a:=Y7 ha vc
    have vt : c*a≤D:=by
      have h1 : a*c*1≤a*c*∑ i : Fin r,d i:=zF (a*c) ve;have h2 : c*a=a*c*1:=by ring
      omega
    have vE : a=p:=by nlinarith only [vM,vt,va,vr,hc]
    have vb : m=p:=by nlinarith only [vM,vt,va,vr,hc]
    have Vm : D=c*p:=by nlinarith only [vE,vb,vt,va]
    have vm : a<c:=by
      by_contra hge;have heq : a=c:=by omega
      have vU : ZX c c:=heq ▸ Vb;have hc1 : c=1:=z1T (by rw [← vU.gcd_eq_one];exact Nat.dvd_gcd dvd_rfl dvd_rfl)
      omega
    have hp2:=Xx hp hf (by rw [vp,vb]) (fun e he he0=>by
      have vo : 1≤e 0:=Zf he0
      exact (weightedOrder_ge_iff (wVec a c) f D).mp v5 e (by rw [weight_wVec,Vm];nlinarith only [vm,he,vo,vE]))
    omega
  have hpc : p ∣ c:=(hp.dvd_mul.mp Vx).resolve_left hpa;have vD : p≤c:=Y7 hc hpc
  have vm : a<c:=by
    by_contra hge;have heq : a=c:=by omega
    rw [heq] at hpa;exact hpa hpc
  let k:=c.factorization p;have vB : c≠0:=by omega
  have V3 : 1≤k:=(hp.dvd_iff_one_le_factorization vB).mp hpc;have vI : p^k ∣ c:=Nat.ordProj_dvd c p;let c':=c / p^k;have v4 : c=c'*p^k:=(Nat.div_mul_cancel vI).symm
  have Vh : 1≤c':=by
    by_contra h0
    have Vc : c'=0:=YX.mp (z0w h0);rw [Vc,zero_mul] at v4;omega
  have V0 : ¬ p ∣ c':=by
    intro vc
    have Vs : p^(k+1) ∣ c:=by
      obtain ⟨q,hq⟩:=vc
      refine ⟨q,?_⟩;rw [v4,hq,pow_succ'];ring
    have hle:=(hp.pow_dvd_iff_le_factorization vB).mp Vs;omega
  let v0:=∑ i : Fin r,d i;let u:=β+a*v0;have vn : c*u≤D:=by dsimp only [u,v0];rw [v3];nlinarith only []
  have V7 : u≤ m:=y8 (vn.trans va) hc;have Vd : u≤p:=V7.trans vr
  have vf : 2≤u:=by
    by_contra hlt;push Not at hlt
    have hu_def : u=β+a*v0:=rfl;have had : 1≤a*v0:=Z2 ha ve;have hu1 : u=1:=by omega
    have vJ : a*v0=1:=by omega
    have hβ0 : β=0:=by omega
    have ha1 : a=1:=by have hle_a : a≤a*v0:=ZM a ve;omega
    have hd1 : v0=1:=by rw [ha1,one_mul] at vJ;exact vJ
    rw [ha1,hβ0,show ∑ i : Fin r,d i=1 from hd1] at v3;have hα_ge2 : 2≤α:=by omega
    nlinarith only [hα_bd,v3,ha1,hα_ge2,hc]
  have h45:=xM hp ha Vh v4 hpa V0 hr η hη_ne hη_inj d vd
    (by rwa [← v3])
  rcases h45 with VK | ⟨vX,vY,e_bin,Vr,_,VQ,vW,vL,_,_,Vk,V1,Vg⟩
  ·
    let N : ℕ:=a*c'*r+(if α=0 then 0 else 1)+(if β=0 then 0 else 1)
    have Vv : N - 2≤D - a - c:=by
      have VL : r≤v0:=by
        dsimp only [v0];calc r=∑ _i : Fin r,1:=by simp
          _≤∑ i : Fin r,d i:=y4 fun i _=>vd i
      have hN2 : N - 2≤a*c'*r:=by dsimp only [N];split_ifs <;> omega
      have V5 : p≤p^k:=by
        calc p=p^1:=(pow_one p).symm
          _≤p^k:=Y0 hp.pos V3
      have VG : p*(N - 2)≤c*u:=by
        calc p*(N - 2)≤p*(a*c'*r):=zF p hN2
          _=(c'*p)*(a*r):=by ring
          _≤(c'*p^k)*(a*v0):=Zv (zF c' V5) (zF a VL)
          _≤c*u:=by rw [← v4];dsimp only [u];nlinarith
      have vs : a≤u:=by dsimp only [u];nlinarith
      have VO : c*u≤p*(D - a - c):=by
        have h1 : c*(u - 1) - a≤D - a - c:=by
          have : c*(u - 1)=c*u - c:=by rw [Z6,mul_one]
          omega
        have h2 : p*(c*(u - 1) - a)=p*(c*(u - 1)) - p*a:=Z6 p _ a
        have h3 : c*u+p*a≤p*(c*(u - 1)):=by
          have hpa_le : p*a≤c*u:=Zv vD vs
          have h2u : 2*u≤p*(u - 1):=by
            have : 5*(u - 1)≤p*(u - 1):=zD (u - 1) hp5;omega
          have h2cu : 2*(c*u)≤p*(c*(u - 1)):=by
            have:=zF c h2u
            linarith
          omega
        have h4 : c*u≤p*(c*(u - 1) - a):=by omega
        exact h4.trans (zF p h1)
      exact y8 (VG.trans VO) hp.pos
    have hgap' : S - U1 p (g₀ : S2 K)≤((N - 2 : ℕ) : ℝ) / ((p : ℝ)*(D : ℝ)):=by
      simpa [N,S,g₀,← v3] using VK
    have h1 : ((N - 2 : ℕ) : ℝ) / ((p : ℝ)*(D : ℝ))≤(1 - S) / (p : ℝ):=by
      have vv : (1 - S) / (p : ℝ)=((D - a - c : ℕ) : ℝ) / ((p : ℝ)*(D : ℝ)):=by
        have h1' : ((D - a - c : ℕ) : ℝ)=(D : ℝ) - (a : ℝ) - (c : ℝ):=by
          have : D - a - c+(a+c)=D:=by omega
          have h2' : ((D - a - c : ℕ) : ℝ)+((a+c : ℕ) : ℝ)=(D : ℝ):=by exact_mod_cast this
          push_cast at h2';linarith
        rw [h1'];dsimp only [S];field_simp [v6.ne',vi.ne'];ring
      rw [vv];exact div_le_div_of_nonneg_right (by exact_mod_cast Vv) (mul_pos v6 vi).le
    linarith
  ·
    let T : ℝ:=U1 p (g₀ : S2 K)
    have Vy : vX=0:=by
      by_cases hα0 : α=0
      . exact VQ hα0
      . have h1:=vW (Zf hα0)
        have h2 : (vX : ℝ)<(a : ℝ):=by
          have hαR : S*(α : ℝ)≤1:=by
            dsimp only [S];rw [div_mul_eq_mul_div,div_le_one vi,mul_comm];exact_mod_cast hα_bd
          have haR : (0 : ℝ)<(a : ℝ):=by exact_mod_cast ha
          have h1' : (vX : ℝ)<(a+c : ℝ) / (D : ℝ)*(a*α : ℝ):=by rwa [← v3] at h1
          dsimp only [S] at hαR;nlinarith
        have hlt : vX<a:=by exact_mod_cast h2
        obtain ⟨q,rfl⟩:=Vr
        cases q with | zero=>simp | succ q=>nlinarith
    have vj : c≤vY+a*c'*∑ i : Fin r,e_bin i:=Vg Vy
    have vg : (vY : ℝ)≤T*(c : ℝ)*(β : ℝ):=by
      by_cases hβ0 : β=0
      . rw [vL hβ0,hβ0];simp
      . have h1:=Vk (Zf hβ0)
        change (vY : ℝ)≤T*((c : ℝ)*(β : ℝ)) at h1;linarith
    have vF : ∀ i : Fin r,(e_bin i : ℝ)≤T*((p^k : ℕ) : ℝ)*(d i : ℝ):=fun i=>by
      have h1:=V1 i;change (e_bin i : ℝ)≤T*(((p^k*d i : ℕ) : ℝ)) at h1;rw [Ys] at h1;linarith
    have vK : (1 : ℝ) / (u : ℝ)≤T:=by
      have v7 : (0 : ℝ)<(u : ℝ):=by exact_mod_cast (by omega : 0<u)
      have VM : (0 : ℝ)<(c : ℝ):=by exact_mod_cast hc
      rw [div_le_iff₀ v7]
      have V8 : (∑ i : Fin r,(e_bin i : ℝ))≤T*((p^k : ℕ) : ℝ)*(v0 : ℝ):=by
        calc ∑ i : Fin r,(e_bin i : ℝ)
            ≤ ∑ i : Fin r,(T*((p^k : ℕ) : ℝ)*(d i : ℝ)):=y4 fun i _=>vF i
          _=T*((p^k : ℕ) : ℝ)*∑ i : Fin r,(d i : ℝ):=(ZI _ _ _).symm
          _=T*((p^k : ℕ) : ℝ)*(v0 : ℝ):=by dsimp only [v0];rw [y5]
      have VD : (c : ℝ)≤(vY : ℝ)+(a : ℝ)*(c' : ℝ)*∑ i : Fin r,(e_bin i : ℝ):=by
        have : ((c : ℕ) : ℝ)≤((vY+a*c'*∑ i : Fin r,e_bin i : ℕ) : ℝ):=by exact_mod_cast vj
        simpa [y5] using this
      have V4 : (c : ℝ)=(c' : ℝ)*((p^k : ℕ) : ℝ):=by exact_mod_cast v4
      have VS : (u : ℝ)=(β : ℝ)+(a : ℝ)*(v0 : ℝ):=by dsimp only [u];push_cast;rfl
      have h1 : (c : ℝ)*1≤(c : ℝ)*(T*(u : ℝ)):=by
        have VE : (0 : ℝ)≤(a : ℝ)*(c' : ℝ):=by positivity
        have h2:=mul_le_mul_of_nonneg_left V8 VE
        calc (c : ℝ)*1=(c : ℝ):=mul_one _
          _≤(vY : ℝ)+(a : ℝ)*(c' : ℝ)*∑ i : Fin r,(e_bin i : ℝ):=VD
          _≤T*(c : ℝ)*(β : ℝ)+(a : ℝ)*(c' : ℝ)*(T*((p^k : ℕ) : ℝ)*(v0 : ℝ)):=by linarith
          _=T*(c : ℝ)*(β : ℝ)+T*((c' : ℝ)*((p^k : ℕ) : ℝ))*((a : ℝ)*(v0 : ℝ)):=by ring
          _=(c : ℝ)*(T*(u : ℝ)):=by rw [← V4,VS];ring
      exact le_of_mul_le_mul_left h1 VM
    have vG : (u - 1)*(c*u - a)≤a*z8 K (U2 f):=by
      have h1 : (c*u - a)*(c*(u - 1))≤a*c*z8 K (U2 f):=by
        have vx : c*u - a≤D - a:=Nat.sub_le_sub_right vn a
        have vy : c*(u - 1)≤D - c:=by
          have : c*(u - 1)=c*u - c:=by rw [Z6,mul_one]
          omega
        exact (Zv vx vy).trans vk
      have h2 : c*((u - 1)*(c*u - a))≤c*(a*z8 K (U2 f)):=by linarith
      exact y8 h2 hc
    by_cases vq : 2*p≤c∨2*a≤u
    . have hcu_ge : 2*p*a≤c*u:=by
        rcases vq with h1 | h2
        . have hau : a≤u:=by
            have : a≤a*v0:=ZM a ve;dsimp only [u];omega
          exact Zv h1 hau
        . calc 2*p*a=p*(2*a):=by ring
            _≤c*u:=Zv vD h2
      have hμ_ge : (u - 1)*(2*p - 1)≤z8 K (U2 f):=by
        have h1 : a*((u - 1)*(2*p - 1))≤(u - 1)*(c*u - a):=by
          have : a*(2*p - 1)≤c*u - a:=by
            have vv : a*(2*p - 1)=a*(2*p) - a:=by rw [Z6,mul_one]
            have hcomm : a*(2*p)=2*p*a:=by ring
            omega
          calc a*((u - 1)*(2*p - 1))=(u - 1)*(a*(2*p - 1)):=by ring
            _≤(u - 1)*(c*u - a):=zF (u - 1) this
        exact y8 (h1.trans vG) ha
      exact (Xn hp.pos hμ_ge).trans ((Xr hp5 vf Vd).trans (vK.trans v9))
    . push Not at vq
      obtain ⟨VJ,Vt⟩:=vq
      have v1 : c=p:=by
        obtain ⟨q,hq⟩:=hpc;have hq1 : q=1:=by nlinarith only [hq,VJ,hp.pos,hc]
        rw [hq,hq1,mul_one]
      have hk1 : k=1:=by
        by_contra hne
        have hk2 : 2≤k:=by omega
        have h1 : p^2≤p^k:=Y0 hp.pos hk2;have h2 : p^2≤c:=h1.trans (Y7 hc vI);nlinarith only [h2,v1,hp5]
      have Vu : c'=1:=by
        rw [v1,hk1,pow_one] at v4;exact mul_right_cancel₀ hp.pos.ne' (by linarith only [v4])
      have v2 : v0=1:=by
        have Vl : a*v0<2*a:=by dsimp only [u] at Vt;omega
        have hd_lt2 : v0<2:=by nlinarith only [Vl,ha]
        omega
      have hr1 : r=1:=by
        have : r≤v0:=by dsimp only [v0];calc r=∑ _i : Fin r,1:=by simp
          _≤∑ i : Fin r,d i:=y4 fun i _=>vd i
        omega
      have vl : u=β+a:=by dsimp only [u];rw [v2,mul_one]
      have hβ_lt_a : β<a:=by omega
      have vV : (u - 1)*(p*u - a)<a*z8 K (U2 f):=by
        by_cases hα0 : α=0
        ·
          have VB : z7 0 (xS a c D f)=0:=by
            rw [vN,hα0,pow_zero,mul_one];subst hr1;have hd0 : d 0=1:=by dsimp only [v0] at v2;simpa using v2
            simp only [Yv,hd0,pow_one]
            simp only [ZB,Z7,Ze,map_sub,
              yu,yt (by decide : (1 : Fin 2)≠0),
              smul_eq_mul,nsmul_eq_mul,mul_zero,zero_mul,add_zero,zero_add,sub_zero,v1]
            have hp0 : ((p : ℕ) : P2 K)=0:=by
              rw [← map_natCast z1,Yw K p,map_zero]
            rw [hp0];ring
          have hst:=X4 ha hc (by omega) (by omega) hf v5 VB
          have Vp : D=p*u:=by
            rw [v3,hα0,mul_zero,zero_add,v1,vl];dsimp only [v0] at v2;rw [v2];ring
          rw [Vp,v1] at hst
          have h1 : p*((u - 1)*(p*u - a+1))≤p*(a*z8 K (U2 f)):=by
            have : p*u - p=p*(u - 1):=by rw [Z6,mul_one]
            rw [this] at hst;linarith only [hst]
          have h2:=y8 h1 hp.pos
          have : (u - 1)*(p*u - a)<(u - 1)*(p*u - a+1) :=
            yi (Nat.lt_succ_self _) (by omega)
          omega
        . have hD_gt : p*u+a≤D:=by
            rw [v3,v1,vl];dsimp only [v0] at v2;rw [v2];have haα : a≤a*α:=ZM a (Zf hα0);nlinarith only [haα]
          have h1 : (p*u)*(p*(u - 1)+a)≤a*p*z8 K (U2 f):=by
            have vx : p*u≤D - a:=by omega
            have vy : p*(u - 1)+a≤D - c:=by
              rw [v1];have : p*(u - 1)=p*u - p:=by rw [Z6,mul_one]
              omega
            exact (Zv vx vy).trans (v1 ▸ vk)
          have h2 : p*((u - 1)*(p*u - a))<p*(a*z8 K (U2 f)):=by
            have Vz : (u - 1)*(p*u - a)<u*(p*(u - 1)+a):=by
              have hle : (u - 1)*(p*u - a)≤(u - 1)*(p*u):=zF (u - 1) (Nat.sub_le _ _);have hpos : 0<u*a:=Z2 (by omega) ha
              have heq : u*(p*(u - 1)+a)=(u - 1)*(p*u)+u*a:=by ring
              omega
            have vT : p*(u*(p*(u - 1)+a))=(p*u)*(p*(u - 1)+a):=by ring
            have vR:=yi Vz hp.pos;linarith only [vR,vT,h1]
          exact z0A h2
      have vA : u<p:=by
        by_contra hge
        have Vf : u=p:=by omega
        have vb : m=p:=by omega
        have vQ : D=p*p:=by rw [v1,Vf] at vn;rw [v1,vb] at va;omega
        have hp2:=Xx hp hf (by rw [vp,vb]) (fun e he he0=>by
          have vo : 1≤e 0:=Zf he0
          exact (weightedOrder_ge_iff (wVec a c) f D).mp v5 e (by rw [weight_wVec,vQ,v1];nlinarith only [vm,he,vo,v1]))
        omega
      let κ_q:=p / u;let s:=p % u;have v8 : p=κ_q*u+s:=by dsimp only [κ_q,s];rw [mul_comm,Zq]
      have vZ : s≤u - 1:=by have:=zW p (by omega : 0<u);omega
      have vu : 1≤ s:=by
        by_contra h0;push Not at h0
        have hs0 : s=0:=by omega
        have vP : u ∣ p:=z0t hs0
        rcases hp.eq_one_or_self_of_dvd u vP with h1 | h2 <;> omega
      have hκ_pos : 1≤κ_q:=by
        by_contra h0;push Not at h0
        have hκ0 : κ_q=0:=YX.mp h0;rw [hκ0,zero_mul,zero_add] at v8;omega
      let i0 : Fin r:=⟨0,hr⟩;let e0:=e_bin i0
      have VH : p≤vY+a*e0:=by
        have VA : ∑ i : Fin r,e_bin i=e0:=by
          subst hr1;simp [e0,i0]
        rw [v1,Vu,mul_one,VA] at vj;exact vj
      have vH : (e0 : ℝ)≤(p : ℝ)*T:=by
        have h1:=vF i0
        have hd0 : d i0=1:=by
          subst hr1;dsimp only [v0] at v2;simpa [i0] using v2
        rw [hk1,pow_one,hd0,yN,mul_one] at h1;linarith
      by_cases hβs : β≤ s
      ·
        have Va : ((κ_q+1 : ℕ) : ℝ)≤(p : ℝ)*T:=by
          by_cases Vn : κ_q+1≤e0
          . exact (by exact_mod_cast Vn : ((κ_q+1 : ℕ) : ℝ)≤(e0 : ℝ)).trans vH
          . have vS : e0≤κ_q:=by omega
            have vh : κ_q*β+s≤vY:=by
              have hle : a*e0≤a*κ_q:=zF a vS;nlinarith only [VH,hle,v8,vl]
            have hβ_pos : 1≤β:=by
              by_contra h0;push Not at h0
              have hβ0 : β=0:=by omega
              rw [vL hβ0] at vh;omega
            have V6 : (κ_q+1)*β≤vY:=by nlinarith only [vh,hβs]
            have hβ_pos_R : (0 : ℝ)<(β : ℝ):=by exact_mod_cast hβ_pos
            have h1 : ((κ_q+1 : ℕ) : ℝ)*(β : ℝ)≤(p : ℝ)*T*(β : ℝ):=by
              have h2 : ((κ_q+1 : ℕ) : ℝ)*(β : ℝ)≤(vY : ℝ):=by exact_mod_cast V6
              rw [v1] at vg;linarith only [h2,vg]
            exact le_of_mul_le_mul_right h1 hβ_pos_R
        have hμ_ge : (u - 1)*(p - 1)+1≤z8 K (U2 f):=by
          have vs : a≤u:=by omega
          have h1 : a*((u - 1)*(p - 1))≤(u - 1)*(p*u - a):=by
            have : a*(p - 1)≤p*u - a:=by
              have vv : a*(p - 1)=a*p - a:=by rw [Z6,mul_one]
              have hap : a*p≤p*u:=by rw [mul_comm];exact zF p vs
              omega
            calc a*((u - 1)*(p - 1))=(u - 1)*(a*(p - 1)):=by ring
              _≤(u - 1)*(p*u - a):=zF (u - 1) this
          have hlt : a*((u - 1)*(p - 1))<a*z8 K (U2 f) :=
            lt_of_le_of_lt h1 vV
          have:=z0A hlt
          omega
        have vw : ((κ_q+1 : ℕ) : ℝ) / (p : ℝ)≤T:=(div_le_iff₀ v6).mpr (by linarith only [Va])
        exact (Xn hp.pos hμ_ge).trans ((Xt hp5 vf vA vu vZ v8).trans (vw.trans v9))
      ·
        push Not at hβs
        have hβ_pos : 1≤β:=by omega
        have Vi : a≤u - 1:=by omega
        have hμ_ge : u*(p - 1)+1≤z8 K (U2 f):=by
          have h1 : a*(u*(p - 1))<(u - 1)*(p*u - a):=by
            have h1' : a*(u*(p - 1))+a*u=a*(p*u):=by
              have : u*(p - 1)+u=p*u:=by rw [← mul_add_one,zi hp.one_le];ring
              rw [← mul_add,this]
            have h2' : (u - 1)*(p*u - a)+(u - 1)*a=(u - 1)*(p*u):=by
              have hau : a≤u:=by omega
              rw [← mul_add,zi (by nlinarith only [hau,hp5,vf] : a≤p*u)]
            have hle : a*(p*u)≤(u - 1)*(p*u):=zD (p*u) Vi
            have hlt_a : (u - 1)*a<a*u:=by
              rw [mul_comm (u - 1) a];exact yi (by omega : u - 1<u) ha
            omega
          have hlt : a*(u*(p - 1))<a*z8 K (U2 f):=h1.trans_le (by rwa [v1] at vG)
          have:=z0A hlt
          omega
        by_cases hκ2 : 2≤κ_q
        . have h2u : 2*u≤p:=by nlinarith only [hκ2,v8,vu]
          exact (Xn hp.pos hμ_ge).trans ((Xs hp5 vf h2u).trans (vK.trans v9))
        . have hκ1 : κ_q=1:=by omega
          have Vo : p=u+s:=by rw [v8,hκ1,one_mul]
          let ρ : ℝ:=1+(s : ℝ) / (β : ℝ);have hβ_pos_R : (0 : ℝ)<(β : ℝ):=by exact_mod_cast hβ_pos
          have hρ_le_pT : ρ≤(p : ℝ)*T:=by
            by_cases he2 : 2≤e0
            . have VFβ : (s : ℝ) / (β : ℝ)<1:=(div_lt_one hβ_pos_R).mpr (by exact_mod_cast hβs)
              have vO : (2 : ℝ)≤(e0 : ℝ):=by exact_mod_cast he2
              dsimp only [ρ];linarith only [VFβ,vO,vH]
            . have he1 : e0≤1:=by omega
              have vh : β+s≤vY:=by
                have hle : a*e0≤a:=by nlinarith only [he1,ha]
                omega
              have h1 : (β+s : ℝ)≤(p : ℝ)*T*(β : ℝ):=by
                have h2 : ((β+s : ℕ) : ℝ)≤(vY : ℝ):=by exact_mod_cast vh
                rw [v1] at vg;push_cast at h2;linarith only [h2,vg]
              have h2 : ρ*(β : ℝ)=(β : ℝ)+(s : ℝ):=by dsimp only [ρ];field_simp [hβ_pos_R.ne']
              exact le_of_mul_le_mul_right (by linarith only [h1,h2]) hβ_pos_R
          have h2β_lt_u : 2*β<u:=by omega
          have hρ1_gt : 2*(p : ℝ) / (u : ℝ)<ρ+1:=by
            have v7 : (0 : ℝ)<(u : ℝ):=by exact_mod_cast (by omega : 0<u)
            have h2β_R : 2*(β : ℝ)<(u : ℝ):=by exact_mod_cast h2β_lt_u
            have VC : (0 : ℝ)<(s : ℝ):=by exact_mod_cast vu
            have Vq : (p : ℝ)=(u : ℝ)+(s : ℝ):=by exact_mod_cast Vo
            have vc : 2*(s : ℝ) / (u : ℝ)<(s : ℝ) / (β : ℝ):=by
              rw [div_lt_div_iff₀ v7 hβ_pos_R];nlinarith only [h2β_R,VC]
            have h1 : 2*(p : ℝ) / (u : ℝ)=2+2*(s : ℝ) / (u : ℝ):=by
              rw [Vq];field_simp [v7.ne']
            dsimp only [ρ];linarith only [vc,h1]
          have hμ_gt_u2 : (u : ℝ)^2<(z8 K (U2 f) : ℝ):=by
            have hle : u*u≤u*(p - 1):=zF u (by omega)
            have hlt : u^2<z8 K (U2 f):=by rw [sq];omega
            exact_mod_cast hlt
          have Vj : (u : ℝ)<zy (z8 K (U2 f) : ℝ):=by
            have VN : (0 : ℝ)≤(u : ℝ):=y6 u;rw [← YY VN];exact Real.sqrt_lt_sqrt (sq_nonneg _) hμ_gt_u2
          have V2 : Bp p (z8 K (U2 f))≤ρ / (p : ℝ):=by
            unfold Bp lambdaVal;rw [div_le_div_iff_of_pos_right v6];have VI : (0 : ℝ)<1+zy (z8 K (U2 f) : ℝ):=by positivity
            have hρ1_pos : (0 : ℝ)<ρ+1:=by dsimp only [ρ];positivity
            have h1 : 2*((p : ℝ)+1)≤(ρ+1)*(1+zy (z8 K (U2 f) : ℝ)):=by
              have v7 : (0 : ℝ)<(u : ℝ):=by exact_mod_cast (by omega : 0<u)
              have hu_lt_pR : (u : ℝ)<(p : ℝ):=by exact_mod_cast vA
              have Vw : 2*(p : ℝ)<(ρ+1)*(u : ℝ):=(div_lt_iff₀ v7).mp hρ1_gt
              have V9 : (ρ+1)*(u : ℝ)<(ρ+1)*zy (z8 K (U2 f) : ℝ) :=
                mul_lt_mul_of_pos_left Vj hρ1_pos
              have Veρ1 : (2 : ℝ)≤ρ+1:=by
                dsimp only [ρ];have hnn : 0≤(s : ℝ) / (β : ℝ):=by positivity
                linarith only [hnn]
              nlinarith only [Vw,V9,Veρ1]
            have h2 : ((p : ℝ)+1)*(2 / (1+zy (z8 K (U2 f) : ℝ)))≤ρ+1:=by
              rw [← mul_div_assoc,div_le_iff₀ VI];linarith only [h1]
            linarith only [h2]
          have vw : ρ / (p : ℝ)≤T:=(div_le_iff₀ v6).mpr (by linarith only [hρ_le_pT])
          exact V2.trans (vw.trans v9)
set_option maxHeartbeats 800000 in
lemma Xz {K : Type} [Field K] {f : S2 K} {m : ℕ}
    (v2 : (m : ENat)≤f.order) {κ A B : K} (hκ : κ≠0) (hAB : A≠0∨B≠0)
    (hfm : xS 1 1 m f=z1 κ*(z1 A*z0 0+z1 B*z0 1)^m) :
    ∃ (Φ : U5 K 2) (κ' : K),κ'≠0 ∧
      (m : ENat)≤(Φ.toAlgEquiv f).order ∧
      xS 1 1 m (Φ.toAlgEquiv f)=z1 κ'*z0 1^m:=by
  by_cases hB : B≠0
  . have v1 : (1 : K)*B⁻¹ - 0*(-A*B⁻¹)≠0:=by simp [hB]
    let Φ:=U5.linear 1 0 (-A*B⁻¹) B⁻¹ v1;have v0:=Xk v1 v2
    refine ⟨Φ,κ,hκ,v0.1,?_⟩
    rw [v0.2,hfm]
    simp only [map_mul,map_pow,map_add,ZW,ZV,
      Zc,zn,zs,map_one,one_mul,map_zero,zero_mul,add_zero]
    simp only [← z1R];apply congrArg (fun x=>z1 κ*x^m)
    have hc1 : z1 A+z1 B*z1 (-A*B⁻¹)=(0 : P2 K):=by
      rw [← map_mul,← map_add,← map_zero z1];congr 1;field_simp [hB];ring
    have hc2 : z1 B*z1 B⁻¹=(1 : P2 K):=by
      rw [← map_mul,mul_inv_cancel₀ hB,map_one]
    calc (z1 A : P2 K)*z0 0+z1 B*(z1 (-A*B⁻¹)*z0 0+z1 B⁻¹*z0 1)
        = (z1 A+z1 B*z1 (-A*B⁻¹))*z0 0 +
          (z1 B*z1 B⁻¹)*z0 1:=by ring
      _=z0 1:=by rw [hc1,hc2];ring
  . push Not at hB
    have hA : A≠0:=hAB.resolve_right (not_not.mpr hB);have v1 : (0 : K)*0 - A⁻¹*1≠0:=by simp [hA]
    let Φ:=U5.linear 0 A⁻¹ 1 0 v1;have v0:=Xk v1 v2
    refine ⟨Φ,κ,hκ,v0.1,?_⟩
    rw [v0.2,hfm,hB]
    simp only [map_mul,map_pow,map_add,ZW,ZV,
      Zc,zn,zs,map_one,one_mul,map_zero,zero_mul,add_zero,zero_add]
    apply congrArg (fun x=>z1 κ*x^m);rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hA,map_one,one_mul]
lemma XA {K : Type} [Field K] (Φ : U5 K 2) (f : S2 K) :
    (Φ.toAlgEquiv f).order=f.order:=by
  have hle : ∀ (Ψ : U5 K 2) (g : S2 K),g.order≤(Ψ.toAlgEquiv g).order:=by
    intro Ψ g
    by_cases hg : g=0
    . rw [hg,map_zero]
    . have hne : g.order≠⊤:=Zk.not.mpr hg
      let m:=g.order.toNat;have hm : g.order=m:=(Z9 hne).symm;rw [hm,← weightedOrder_ge_iff_one,weightedOrder_ge_iff];intro d hd;rw [weight_wVec,one_mul,one_mul] at hd;rw [U5.apply_eq];let N:=d.degree+2;have v0:=qu Ψ.ha0 g d N (by simp [N])
      rw [v0,yx];let P:=Zz K (q7 2 N) g;have v2 : P=∑ e ∈ P.support,z6 e (z4 e P):=by ext e;simp
      change z5 d (zC Ψ.a P)=0;rw [v2,map_sum,map_sum]
      refine zl fun e he=>?_
      have he_deg : m≤e 0+e 1:=by
        by_contra hlt;push Not at hlt
        have hce : z4 e P≠0:=ze.mp he;dsimp only [P] at hce;rw [Z5] at hce
        split_ifs at hce with hlt'
        . exact hce ((weightedOrder_ge_iff (wVec 1 1) g m).mp ((weightedOrder_ge_iff_one g m).mpr (by rw [hm])) e (by rw [weight_wVec];omega))
        . exact hce rfl
      rw [Zr,Zw _ _ (fun _=>pow_zero _),zL,
          xN,Zo]
      have h0 : ((1 : ℕ) : ENat)≤zb (wVec 1 1) (Ψ.a 0) :=
        (weightedOrder_ge_iff_one _ 1).mpr (qr (Ψ.ha0 0))
      have h1 : ((1 : ℕ) : ENat)≤zb (wVec 1 1) (Ψ.a 1) :=
        (weightedOrder_ge_iff_one _ 1).mpr (qr (Ψ.ha0 1))
      have v1 : ((e 0+e 1 : ℕ) : ENat)≤zb (wVec 1 1) (Ψ.a 0^e 0*Ψ.a 1^e 1):=by
        have hp0:=X9 (wVec 1 1) h0 (e 0);have hp1:=X9 (wVec 1 1) h1 (e 1);simpa using X8 (wVec 1 1) hp0 hp1
      rw [(weightedOrder_ge_iff (wVec 1 1) _ _).mp v1 d (by rw [weight_wVec];omega),mul_zero]
  apply le_antisymm
  . let Φinv : U5 K 2:=⟨Φ.b,Φ.a,Φ.hb0,Φ.ha0,Φ.ba,Φ.ab⟩
    have v3 : Φinv.toAlgEquiv (Φ.toAlgEquiv f)=f:=by
      rw [← U5.comp_apply,U5.apply_eq];have ha : (Φinv.comp Φ).a=z2:=funext Φ.ba;rw [ha,ZQ];rfl
    have h:=hle Φinv (Φ.toAlgEquiv f);rwa [v3] at h
  . exact hle Φ f
lemma XB {K : Type} [Field K] (k : ℕ) (G : S2 K) :
    zf k (qK (k+1) G)=xS 1 1 k G:=by
  ext d
  rw [zm,xT le_rfl le_rfl];rw [q5,one_mul,one_mul]
  split_ifs with h
  . rw [qL,if_pos (by rw [q5];omega)]
  . rfl
lemma XC : Bp 3 5≤1 / 2:=by
  rw [Xq (by omega) (by norm_num) (by norm_num)]
  norm_num
lemma XD : Bp 3 3≤2 / 3:=by
  rw [Xq (by omega) (by norm_num) (by norm_num)]
  norm_num
lemma XE {K : Type} [Field K] {p : ℕ} (hp : p.Prime)
    {f : S2 K} (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)]
    {a c t : ℕ} {κ : K} (ha : 1≤a) (hc : 1≤c) (ht : 1≤t) (hκ : κ≠0)
    (v1 : (((a+c)*t : ℕ) : ENat)≤zb (wVec a c) f)
    (hin : xS a c ((a+c)*t) f=z1 κ*(z0 0*z0 1)^t) :
    Bp p (z8 K (U2 f))≤U1 p f:=by
  have h1:=qq hp.two_le (wVec a c) v1;rw [← xW ha hc,hin,mul_pow,← mul_assoc] at h1;have h2:=Xh hp hκ (i:=t) (j:=t) (by simpa using ht)
  simp only [max_self] at h2;have v3:=weighted_milnor_bound_of_ord ha hc (by nlinarith) (by nlinarith) hf v1
  have ⟨hμ1,v0⟩:=X5 ha hc (by nlinarith) v3
  have v5 : ((a : ℝ)+(c : ℝ)) / (((a+c)*t : ℕ) : ℝ)=1 / (t : ℝ):=by
    push_cast;have v2 : (a : ℝ)+(c : ℝ)≠0:=by positivity
    have v4 : (t : ℝ)≠0:=by exact_mod_cast (by omega : t≠0)
    field_simp [v2,v4]
  rw [v5] at v0;exact (Xo hp.pos hμ1).trans (v0.trans (h2.trans h1))
lemma XF {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {f : S2 K} (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)]
    {a c D α β r : ℕ} {κ : K} {η : Fin r→K} {d : Fin r→ℕ}
    (ha : 1≤a) (hac : a≤c) (v8 : ZX a c) (v4 : D=a+c) (hr : 1≤r)
    (hκ : κ≠0) (hη_ne : ∀ i,η i≠0) (hη_inj : Zj η) (va : ∀ i,1≤d i)
    (vc : D=a*α+c*β+a*c*∑ i : Fin r,d i)
    (vf : ∀ i,d i*(a+c)≤D)
    (vb : (D : ENat)≤zb (wVec a c) f)
    (v0 : xS a c D f=z1 κ*z0 0^α*z0 1^β *
      ∏ i : Fin r,(z0 1^a - z1 (η i)*z0 0^c)^d i) :
    Bp p (z8 K (U2 f))≤U1 p f:=by
  have hc : 1≤c:=ha.trans hac
  have vg : 1≤∑ i : Fin r,d i :=
    (va ⟨0,hr⟩).trans (ZH (fun _ _=>Z4 _) (zo _))
  have ha1 : a=1:=by
    by_contra hne
    have ha2 : 2≤a:=by omega
    have hle : a*c≤a+c:=by nlinarith only [vc,v4,vg]
    have ha_le2 : a≤2:=by nlinarith only [ha2,hac,hle]
    have hc_le2 : c≤2:=by nlinarith only [ha2,hac,hle]
    have heq : a=2∧c=2:=⟨by omega,by omega⟩
    rw [heq.1,heq.2] at v8;norm_num at v8
  subst ha1
  have v1 : ∀ i : Fin r,d i=1:=fun i=>by
    have:=va i;have:=vf i;rw [v4] at this;nlinarith
  have vl : ((2 : ℕ) : ENat)≤f.order:=by
    rw [← weightedOrder_ge_iff_one,weightedOrder_ge_iff];intro e he;rw [weight_wVec] at he;exact coeff_eq_zero_of_mem_m_sq hf (by omega)
  have vp:=weighted_milnor_bound_of_ord le_rfl hc (by omega) (by omega) hf vb
  have ⟨hμ1,_⟩:=X5 le_rfl hc v4.ge vp
  have vi : Bp p (z8 K (U2 f))≤1:=by
    refine (Xo hp.pos hμ1).trans ?_
    unfold lambdaVal;rw [div_le_one (by positivity)]
    have : (1 : ℝ)≤zy (z8 K (U2 f) : ℝ):=by
      rw [← z0y];exact yP (by exact_mod_cast hμ1)
    linarith
  suffices h : xS 1 1 2 f≠0 ∧
      ∀ (u A B : K),u≠0→(A≠0∨B≠0) →
        xS 1 1 2 f≠z1 u*(z1 A*z0 0+z1 B*z0 1)^2 by
    have v9:=Xl hp le_rfl vl h.1 h.2;simp only [show (2 - 1 : ℕ)=1 from rfl,yN,div_one] at v9;exact vi.trans v9
  by_cases hc1 : c=1
  . subst hc1
    have hD2 : D=2:=by omega
    subst hD2
    have vd : ∑ i : Fin r,d i=r:=by
      calc ∑ i : Fin r,d i=∑ _i : Fin r,1:=zp rfl fun i _=>v1 i
        _=r:=by simp
    rw [vd,one_mul,one_mul] at vc
    have v5 : xS 1 1 2 f≠0:=by
      rw [v0]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h=>hκ (yf (Fin 2) K (by simpa using h)))
        (pow_ne_zero _ (zH (0 : Fin 2))))
        (pow_ne_zero _ (zH (1 : Fin 2)))) ?_
      rw [Y1];intro i _
      refine pow_ne_zero _ fun h=>?_
      have:=congrArg (zg ![0,1]) h;simp at this
    refine ⟨v5,fun u A B hu hAB heq=>?_⟩
    have v2 : ∀ x y : K,zg ![x,y] (xS 1 1 2 f)=0→A*x+B*y=0:=fun x y h0=>by
      rw [heq] at h0
      simp only [map_mul,map_pow,map_add,ZD,Z1,
        zn,zs] at h0
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hu)
    let i0 : Fin r:=⟨0,hr⟩
    have hr0 : A*1+B*η i0=0:=v2 1 (η i0) (by
      rw [v0,map_mul,map_prod,yA (zo i0)
        (by simp [v1 i0]),mul_zero])
    by_cases hα1 : α=1
    . have hr1 : A*0+B*1=0:=v2 0 1 (by rw [v0,hα1];simp)
      simp only [mul_zero,zero_add,mul_one] at hr1;rw [hr1,zero_mul,add_zero,mul_one] at hr0;exact hAB.elim (fun h=>h hr0) (fun h=>h hr1)
    . by_cases hβ1 : β=1
      . have hr1 : A*1+B*0=0:=v2 1 0 (by rw [v0,hβ1];simp)
        simp only [mul_one,mul_zero,add_zero] at hr1;rw [hr1,zero_mul,zero_add] at hr0;have hB0 : B=0:=(mul_eq_zero.mp hr0).resolve_right (hη_ne i0);exact hAB.elim (fun h=>h hr1) (fun h=>h hB0)
      . have hr2 : r=2:=by omega
        let i1 : Fin r:=⟨1,by omega⟩
        have hr1 : A*1+B*η i1=0:=v2 1 (η i1) (by
          rw [v0,map_mul,map_prod,yA (zo i1)
            (by simp [v1 i1]),mul_zero])
        have vm : B*(η i1 - η i0)=0:=by linear_combination hr1 - hr0
        have hηne : η i1 - η i0≠0:=sub_ne_zero.mpr fun h=>by
          have:=hη_inj h;exact absurd (congrArg Fin.val this) (by simp [i0,i1])
        have hB0 : B=0:=(mul_eq_zero.mp vm).resolve_right hηne;rw [hB0,zero_mul,add_zero,mul_one] at hr0;exact hAB.elim (fun h=>h hr0) (fun h=>h hB0)
  . have hc2 : 2≤c:=by omega
    have hα1 : α=1∧β=0∧∑ i : Fin r,d i=1:=by
      have : β+∑ i : Fin r,d i≤1:=by nlinarith
      have : β=0:=by omega
      have : ∑ i : Fin r,d i=1:=by omega
      have : α=1:=by nlinarith
      exact ⟨by assumption,by assumption,by assumption⟩
    have hr1 : r=1:=by
      have vd : ∑ i : Fin r,d i=r:=by
        calc ∑ i : Fin r,d i=∑ _i : Fin r,1:=zp rfl fun i _=>v1 i
          _=r:=by simp
      omega
    subst hr1
    have v7 : z5 (q0 1 1) f=κ:=by
      have h1:=congrArg (z4 (q0 1 1)) v0;rw [xT le_rfl hc,if_pos (by simp;omega)] at h1
      rw [hα1.1,hα1.2.1,pow_one,pow_zero,mul_one,Yv,v1 0,pow_one,pow_one] at h1;rw [mul_sub,yJ] at h1
      have ht1 : z4 (q0 1 1) (z1 κ*z0 (0 : Fin 2)*z0 1)=κ:=by
        have v3 : (z1 κ*z0 (0 : Fin 2)*z0 1 : P2 K) =
            z6 (q0 1 1) κ:=by
          rw [mul_assoc,z0,z0,zK,Zd,
              mul_one,mul_one]
          apply congrArg (fun x=>z6 x κ);ext k;fin_cases k <;> simp [q0]
        rw [v3,zj,if_pos rfl]
      have ht2 : z4 (q0 1 1) (z1 κ*z0 (0 : Fin 2)*(z1 (η 0)*z0 0^c))=0:=by
        have v3 : (z1 κ*z0 (0 : Fin 2)*(z1 (η 0)*z0 0^c) : P2 K) =
            z6 (q0 (1+c) 0) (κ*η 0):=by
          calc z1 κ*z0 (0 : Fin 2)*(z1 (η 0)*z0 0^c)
              = z1 (κ*η 0)*z0 0^(1+c):=by rw [map_mul,pow_add,pow_one];ring
            _=z6 (q0 (1+c) 0) (κ*η 0):=by
                rw [z0,zk,Zd,one_pow,mul_one];apply congrArg (fun x=>z6 x (κ*η 0));ext k;fin_cases k <;> simp [q0]
        rw [v3,zj,if_neg];intro h;have:=congrArg (fun e=>e 1) h;simp at this
      rw [ht1,ht2,sub_zero] at h1;exact h1
    have vh : z5 (q0 2 0) f=0 :=
      (weightedOrder_ge_iff (wVec 1 c) f D).mp vb (q0 2 0) (by rw [weight_wVec];simp;omega)
    have v5 : xS 1 1 2 f≠0:=by
      intro h0
      have:=congrArg (z4 (q0 1 1)) h0
      rw [xT le_rfl le_rfl,if_pos (by simp),v7,zQ] at this
      exact hκ this
    refine ⟨v5,fun u A B hu _ heq=>?_⟩
    have h20:=congrArg (z4 (q0 2 0)) heq;have h11:=congrArg (z4 (q0 1 1)) heq;rw [xT le_rfl le_rfl,if_pos (by simp),vh] at h20
    rw [xT le_rfl le_rfl,if_pos (by simp),v7] at h11
    have vj : z1 u*(z1 A*z0 (0 : Fin 2)+z1 B*z0 1)^2 =
        z6 (q0 2 0) (u*A^2) +
        z6 (q0 1 1) (2*u*A*B) +
        z6 (q0 0 2) (u*B^2):=by
      have vr : (z0 (0 : Fin 2) : P2 K)^2=z6 (q0 2 0) 1:=by
        rw [z0,zk,one_pow];apply congrArg (fun x=>z6 x (1 : K));ext k;fin_cases k <;> simp [q0]
      have vk : (z0 (0 : Fin 2)*z0 1 : P2 K)=z6 (q0 1 1) 1:=by
        rw [z0,z0,zK,one_mul];apply congrArg (fun x=>z6 x (1 : K));ext k;fin_cases k <;> simp [q0]
      have ve : (z0 (1 : Fin 2) : P2 K)^2=z6 (q0 0 2) 1:=by
        rw [z0,zk,one_pow];apply congrArg (fun x=>z6 x (1 : K));ext k;fin_cases k <;> simp [q0]
      have hC : ∀ (c : K) (e : Fin 2 →₀ ℕ),z1 c*z6 e (1 : K)=z6 e c:=by
        intro c e;rw [Zd,mul_one]
      rw [← hC (u*A^2),← hC (2*u*A*B),← hC (u*B^2),← vr,← vk,← ve];simp only [map_mul,map_pow,map_ofNat];ring
    rw [vj] at h20 h11;simp only [y1,zj] at h20 h11;have v6 : q0 1 1≠q0 2 0:=fun h=>by have:=congrArg (fun e=>e 0) h;simp at this
    have vn : q0 0 2≠q0 2 0:=fun h=>by have:=congrArg (fun e=>e 0) h;simp at this
    have vq : q0 2 0≠q0 1 1:=v6.symm;have vo : q0 0 2≠q0 1 1:=fun h=>by have:=congrArg (fun e=>e 0) h;simp at this
    rw [if_pos trivial,if_neg v6,if_neg vn,add_zero,add_zero] at h20;rw [if_neg vq,if_pos trivial,if_neg vo,zero_add,add_zero] at h11;have hA0 : A=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h20.symm).resolve_left hu);rw [hA0,mul_zero,zero_mul] at h11;exact hκ h11
set_option maxHeartbeats 800000 in
theorem XG {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {f : S2 K} (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)]
    (Vp : ¬ (5≤p∧f.order.toNat≤p∧z8 K (U2 f)<p^2)) :
    Bp p (z8 K (U2 f))≤U1 p f:=by
  have vm:=pderiv_zero_ne_zero_of_finite_milnor hf;have vT:=xZ hf;have vS : f≠0:=fun h0=>vm (by rw [h0,map_zero])
  have VE : f.order≠⊤:=Zk.not.mpr vS;let m:=f.order.toNat;have v2 : f.order=(m : ENat):=(Z9 VE).symm
  have hm2 : 2≤ m:=by
    have h1 : ((2 : ℕ) : ENat)≤f.order:=by
      rw [← weightedOrder_ge_iff_one,weightedOrder_ge_iff];intro e he;rw [weight_wVec] at he;exact coeff_eq_zero_of_mem_m_sq hf (by omega)
    rw [v2] at h1;exact_mod_cast h1
  have ve : xS 1 1 m f≠0:=xY vS;have Vg:=weighted_milnor_bound_of_ord le_rfl le_rfl (by omega : 1< m) (by omega : 1< m) hf
    ((weightedOrder_ge_iff_one f m).mpr (by rw [v2]))
  have hμ_ge_sq : (m - 1)^2≤z8 K (U2 f):=by
    rw [sq];simpa using Vg
  have hμ1 : 1≤z8 K (U2 f):=by
    have : 1≤ m - 1:=by omega
    nlinarith only [this,hμ_ge_sq]
  have VC : lambdaVal (z8 K (U2 f))≤2 / (m : ℝ):=by
    unfold lambdaVal
    have vZ : ((m - 1 : ℕ) : ℝ)≤zy (z8 K (U2 f) : ℝ):=by
      rw [← YY (y6 (m - 1))];exact yP (by exact_mod_cast hμ_ge_sq)
    have hm1 : (1 : ℝ)+((m - 1 : ℕ) : ℝ)=(m : ℝ):=by
      rw [Za (by omega),yN];ring
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (by omega : 0< m)) (by linarith)
  have vk : (1 : ℝ) / (m : ℝ)≤U1 p f:=Xj hp (by omega) (by rw [v2]) ve
  by_cases VO : p+2≤ m
  . have Vx : Bp p (z8 K (U2 f))≤1 / (m : ℝ):=by
      refine (Xp hp.pos VC).trans ?_
      have vE : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
      have V3 : (0 : ℝ)<(m : ℝ):=by exact_mod_cast (by omega : 0< m)
      have hmb : (p : ℝ)+2≤(m : ℝ):=by exact_mod_cast VO
      rw [div_le_div_iff₀ vE V3];have : ((p : ℝ)+1)*(2 / (m : ℝ))*(m : ℝ)=2*((p : ℝ)+1):=by field_simp [V3.ne']
      nlinarith
    exact Vx.trans vk
  by_cases vg : m=p+1
  . have hμ_ge_p2 : p^2≤z8 K (U2 f):=by rw [vg] at hμ_ge_sq;simpa using hμ_ge_sq
    have vs : Bp p (z8 K (U2 f))≤1 / (p : ℝ):=by
      have vE : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
      have vZ : (p : ℝ)≤zy (z8 K (U2 f) : ℝ):=by
        rw [← YY (y6 p)];exact yP (by exact_mod_cast hμ_ge_p2)
      have vH : lambdaVal (z8 K (U2 f))≤2 / ((p : ℝ)+1):=by
        unfold lambdaVal;exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      refine (Xp hp.pos vH).trans ?_
      have h1 : ((p : ℝ)+1)*(2 / ((p : ℝ)+1)) - 1=1:=by field_simp [(by positivity : (p : ℝ)+1≠0)];ring
      rw [h1]
    by_cases v4 : ∃ (κ A B : K),κ≠0∧(A≠0∨B≠0) ∧
        xS 1 1 m f=z1 κ*(z1 A*z0 0+z1 B*z0 1)^m
    . obtain ⟨κ,A,B,hκ,hAB,vf⟩:=v4
      obtain ⟨Φ,κ',hκ',va,v9⟩:=Xz (by rw [v2]) hκ hAB vf
      let F:=Φ.toAlgEquiv f;have v1 : F ∈ (U0 1 : Ideal (S2 K))^2:=(Φ.mem_m_sq_iff f).mpr hf
      haveI : Module.Finite K (U2 F):=(Φ.module_finite_iff f).mpr inferInstance
      have hμ_eq : z8 K (U2 F)=z8 K (U2 f):=Φ.finrank_milnor_eq f;rw [← hμ_eq,← Φ.fPureThreshold_eq hp f];have vd : F.order=((p+1 : ℕ) : ENat):=by rw [XA,v2,vg]
      rw [vg] at v9;have vW:=pderiv_zero_ne_zero_of_finite_milnor v1;have VH:=xZ v1
      have vo : ∀ e : Fin 2 →₀ ℕ,e 0+e 1=p+1→e≠q0 0 (p+1)→z5 e F=0:=by
        intro e he hne;have h1:=congrArg (z4 e) v9;rw [xT le_rfl le_rfl,if_pos (by omega)] at h1
        have v7 : (z1 κ'*z0 (1 : Fin 2)^(p+1) : P2 K) =
            z6 (q0 0 (p+1)) κ':=by
          rw [z0,zk,Zd,one_pow,mul_one];apply congrArg (fun x=>z6 x κ');ext k;fin_cases k <;> simp [q0]
        rw [v7,zj,if_neg (Ne.symm hne)] at h1;exact h1
      have vy : z5 (q0 0 (p+1)) F=κ':=by
        have h1:=congrArg (z4 (q0 0 (p+1))) v9;rw [xT le_rfl le_rfl,if_pos (by simp)] at h1
        have v7 : (z1 κ'*z0 (1 : Fin 2)^(p+1) : P2 K) =
            z6 (q0 0 (p+1)) κ':=by
          rw [z0,zk,Zd,one_pow,mul_one];apply congrArg (fun x=>z6 x κ');ext k;fin_cases k <;> simp [q0]
        rw [v7,zj,if_pos rfl] at h1;exact h1
      have Vz : (za K (1 : Fin 2) F).order=(p : ENat):=by
        have hge : (p : ENat)≤(za K (1 : Fin 2) F).order:=by
          rw [← weightedOrder_ge_iff_one];simpa using X3 ((weightedOrder_ge_iff_one F (p+1)).mpr (by rw [vd]))
        have hne : z5 (q0 0 p) (za K (1 : Fin 2) F)≠0:=by
          rw [zU];have vi : q0 0 p+z9 (1 : Fin 2) 1=q0 0 (p+1):=by ext k;fin_cases k <;> simp [q0]
          rw [vi,vy,mkExp_one,Yw K p,zero_add,mul_one];exact hκ'
        have hle:=MvPowerSeries.weightedOrder_le (wVec 1 1) hne
        have hw : zb (wVec 1 1) (za K (1 : Fin 2) F) =
            (za K (1 : Fin 2) F).order:=by
          have : wVec 1 1=(fun _ : Fin 2=>1):=by ext i;fin_cases i <;> rfl
          rw [this,z1L]
        rw [hw,weight_wVec] at hle;simp at hle;exact le_antisymm hle hge
      have V5 : ((p+1 : ℕ) : ENat)≤(za K (0 : Fin 2) F).order:=by
        rw [← weightedOrder_ge_iff_one,weightedOrder_ge_iff];intro d hd;rw [weight_wVec,one_mul,one_mul] at hd;rw [zU]
        by_cases hlt : d 0+1+d 1<p+1
        . rw [(weightedOrder_ge_iff (wVec 1 1) F (p+1)).mp ((weightedOrder_ge_iff_one F (p+1)).mpr (by rw [vd]))
            (d+z9 0 1) (by rw [weight_wVec];simp;omega),zero_mul]
        . have heq : (d+z9 (0 : Fin 2) (1 : ℕ)) 0+(d+z9 (0 : Fin 2) (1 : ℕ)) 1=p+1:=by simp;omega
          have hne : d+z9 (0 : Fin 2) (1 : ℕ)≠q0 0 (p+1):=fun h=>by
            have:=congrArg (fun e=>e 0) h;simp at this
          rw [vo _ heq hne,zero_mul]
      have vN : U3 F=zd {za K (0 : Fin 2) F,za K (1 : Fin 2) F}:=by
        rw [U3];congr 1;ext x;simp only [YB,Yz,YA]
        constructor
        . rintro ⟨i,rfl⟩;fin_cases i <;> simp
        . rintro (rfl | rfl)
          . exact ⟨0,rfl⟩
          . exact ⟨1,rfl⟩
      haveI : Module.Finite K (S2 K ⧸ zd {za K (0 : Fin 2) F,za K (1 : Fin 2) F}):=by
        rw [← vN];exact inferInstance
      have hdx_toNat : p+1≤(za K (0 : Fin 2) F).order.toNat:=by
        rw [← Z9 (Zk.not.mpr vW)] at V5
        exact_mod_cast V5
      have V1 : (za K (1 : Fin 2) F).order.toNat=p:=by rw [Vz,ENat.toNat_coe]
      have hfq:=Q6 vW VH (by omega) (by rw [V1];exact hp.pos)
      have vu : z8 K (S2 K ⧸ zd {za K (0 : Fin 2) F,za K (1 : Fin 2) F}) =
          z8 K (U2 F):=by rw [← vN]
      rw [vu,V1] at hfq
      by_cases hμ_big : p*(p+1)+1≤z8 K (U2 F)
      ·
        have Vw : Bp p (p*(p+1)+1)≤1 / ((p+1 : ℕ) : ℝ):=by
          have vq : (0 : ℝ)<(p : ℝ)+1:=by positivity
          rw [Xq hp.pos (by positivity) (by
            have : (p : ℝ)*(1 / ((p+1 : ℕ) : ℝ))<1:=by
              push_cast;rw [mul_one_div,div_lt_one vq];linarith
            linarith)]
          have Vl : ((p*(p+1)+1 : ℕ) : ℝ)=(p : ℝ)*((p : ℝ)+1)+1:=by push_cast;ring
          rw [Vl]
          suffices h : ((p : ℝ)+1)^2*(2*(p : ℝ)+1 - (p : ℝ)*(1 / ((p+1 : ℕ) : ℝ)))^2 ≤
              ((p : ℝ)+1)^2*(((p : ℝ)*((p : ℝ)+1)+1)*(1+(p : ℝ)*(1 / ((p+1 : ℕ) : ℝ)))^2) by
            exact le_of_mul_le_mul_left h (sq_pos_of_pos vq)
          have h1 : ((p : ℝ)+1)^2*(2*(p : ℝ)+1 - (p : ℝ)*(1 / ((p+1 : ℕ) : ℝ)))^2 =
              (2*(p : ℝ)^2+2*(p : ℝ)+1)^2:=by push_cast;field_simp [vq.ne'];ring
          have h2 : ((p : ℝ)+1)^2*(((p : ℝ)*((p : ℝ)+1)+1)*(1+(p : ℝ)*(1 / ((p+1 : ℕ) : ℝ)))^2) =
              ((p : ℝ)*((p : ℝ)+1)+1)*(2*(p : ℝ)+1)^2:=by push_cast;field_simp [vq.ne'];ring
          rw [h1,h2]
          have hdiff : ((p : ℝ)*((p : ℝ)+1)+1)*(2*(p : ℝ)+1)^2 -
              (2*(p : ℝ)^2+2*(p : ℝ)+1)^2=(p : ℝ)^2+(p : ℝ):=by ring
          nlinarith
        have Vv : (1 : ℝ) / ((p+1 : ℕ) : ℝ)≤U1 p F:=by
          rw [← vg,Φ.fPureThreshold_eq hp f];exact vk
        exact (Xn hp.pos hμ_big).trans (Vw.trans Vv)
      ·
        have V6 : (za K (0 : Fin 2) F).order.toNat=p+1:=by nlinarith
        have Vs : ¬ (z0 (1 : Fin 2) : P2 K) ∣ xS 1 1 (p+1) (za K (0 : Fin 2) F):=by
          rintro ⟨U₁,hU₁⟩
          have Vc : xS 1 1 p (za K (1 : Fin 2) F) =
              z0 (1 : Fin 2)*(z1 κ'*z0 1^(p - 1)):=by
            ext d;rw [xT le_rfl le_rfl]
            have v7 : (z0 (1 : Fin 2)*(z1 κ'*z0 1^(p - 1)) : P2 K) =
                z6 (q0 0 p) κ':=by
              calc z0 (1 : Fin 2)*(z1 κ'*z0 1^(p - 1))
                  = z1 κ'*z0 1^p:=by rw [← mul_left_comm,← pow_succ',zi hp.one_le]
                _=z6 (q0 0 p) κ':=by
                    rw [z0,zk,Zd,one_pow,mul_one];apply congrArg (fun x=>z6 x κ');ext k;fin_cases k <;> simp [q0]
            rw [v7,zj]
            by_cases vw : d=q0 0 p
            . subst vw;rw [if_pos (by simp),if_pos rfl,zU]
              have vi : q0 0 p+z9 (1 : Fin 2) 1=q0 0 (p+1):=by ext k;fin_cases k <;> simp [q0]
              rw [vi,vy,mkExp_one,Yw K p,zero_add,mul_one]
            . rw [if_neg (Ne.symm vw)]
              split_ifs with hwt
              . rw [zU]
                have hne : d+z9 (1 : Fin 2) 1≠q0 0 (p+1):=fun h=>vw (by
                  ext k;have:=congrArg (fun e=>e k) h;fin_cases k <;> simp [q0] at this ⊢ <;> omega)
                rw [vo _ (by simp;omega) hne,zero_mul]
              . rfl
          have vl:=hfq.2 ⟨z0 (1 : Fin 2),U₁,z1 κ'*z0 1^(p - 1),
            zx K 1,zH (1 : Fin 2),
            by rw [V6,XB];exact hU₁,
            by rw [XB];exact Vc⟩
          rw [V6] at vl;nlinarith only [vl,hμ_big]
        have vp : z5 (q0 (p+1) 0) (za K (0 : Fin 2) F)≠0:=by
          intro h0;apply Vs
          have hev : zg ![1,0] (xS 1 1 (p+1) (za K (0 : Fin 2) F))=0:=by
            rw [Qu (xV (p+1) _),
                xT le_rfl le_rfl,if_pos (by simp),h0,zero_mul]
          have vQ:=Qw (xV (p+1) _) (Or.inl one_ne_zero) hev;simp only [map_zero,zero_mul,map_one,one_mul,zero_sub] at vQ;exact neg_dvd.mp vQ
        rw [zU] at vp;have vi : q0 (p+1) 0+z9 (0 : Fin 2) 1=q0 (p+2) 0:=by ext k;fin_cases k <;> simp [q0]
        rw [vi,mkExp_zero] at vp;have Vq : z5 (q0 (p+2) 0) F≠0:=left_ne_zero_of_mul vp
        have Vd : ((p+2 : ℕ) : K)≠0:=by
          have heq : ((p+2 : ℕ) : K)=((p+1 : ℕ) : K)+1:=by push_cast;ring
          rw [heq];exact right_ne_zero_of_mul vp
        have VD : ¬ p ∣ p+2:=fun h=>Vd ((zO K p (p+2)).mpr h)
        have VI : ¬ p ∣ p+1:=fun h=>by
          have : p ∣ 1:=(Nat.dvd_add_right (dvd_refl p)).mp h
          have:=Y7 one_pos this;have:=hp.two_le;omega
        have v3 : (((p+1)*(p+2) : ℕ) : ENat)≤zb (wVec (p+1) (p+2)) F:=by
          rw [weightedOrder_ge_iff];intro d hd;rw [weight_wVec] at hd
          by_cases hlt : d 0+d 1<p+1
          . exact (weightedOrder_ge_iff (wVec 1 1) F (p+1)).mp ((weightedOrder_ge_iff_one F (p+1)).mpr (by rw [vd])) d (by rw [weight_wVec];omega)
          . by_cases heq : d 0+d 1=p+1
            . exact vo d heq (fun h=>by rw [h] at hd;simp at hd;nlinarith only [hd])
            . have vP : p+2≤d 0+d 1:=by omega
              exfalso;nlinarith only [hd,vP]
        have vI : xS (p+1) (p+2) ((p+1)*(p+2)) F =
            z1 κ'*z0 1^(p+1) +
            z1 (z5 (q0 (p+2) 0) F)*z0 0^(p+2):=by
          ext d;rw [xT (by omega) (by omega),y1]
          have Vm : (z1 κ'*z0 (1 : Fin 2)^(p+1) : P2 K)=z6 (q0 0 (p+1)) κ':=by
            rw [z0,zk,Zd,one_pow,mul_one];apply congrArg (fun x=>z6 x κ');ext k;fin_cases k <;> simp [q0]
          have Vf : (z1 (z5 (q0 (p+2) 0) F)*z0 (0 : Fin 2)^(p+2) : P2 K) =
              z6 (q0 (p+2) 0) (z5 (q0 (p+2) 0) F):=by
            rw [z0,zk,Zd,one_pow,mul_one];apply congrArg (fun x=>z6 x _);ext k;fin_cases k <;> simp [q0]
          rw [Vm,Vf,zj,zj]
          by_cases hd1 : d=q0 0 (p+1)
          . subst hd1;rw [if_pos (by simp;ring),if_pos rfl,if_neg (fun h=>by have:=congrArg (fun e=>e 0) h;simp at this),add_zero,vy]
          . by_cases hd2 : d=q0 (p+2) 0
            . subst hd2;rw [if_pos (by simp),if_neg (fun h=>by have:=congrArg (fun e=>e 0) h;simp at this),if_pos rfl,zero_add]
            . rw [if_neg (Ne.symm hd1),if_neg (Ne.symm hd2),add_zero]
              split_ifs with hwt
              . by_cases hlt : d 0+d 1<p+1
                . exact (weightedOrder_ge_iff (wVec 1 1) F (p+1)).mp ((weightedOrder_ge_iff_one F (p+1)).mpr (by rw [vd])) d (by rw [weight_wVec];omega)
                . by_cases heq : d 0+d 1=p+1
                  . exact vo d heq hd1
                  . exfalso
                    have vP : p+2≤d 0+d 1:=by omega
                    have VA : d 1=0:=by nlinarith
                    have Va : d 0=p+2:=by nlinarith
                    exact hd2 (by rw [q1 d,Va,VA])
              . rfl
        have VJ:=Xv hp (A:=p+1) (B:=p+2) (by omega) (by omega)
          VI VD hκ' Vq v1 v3 vI
        exact VJ
    . push Not at v4
      have v8:=Xl hp hm2 (by rw [v2]) ve v4
      rw [vg,show p+1 - 1=p by omega] at v8
      exact vs.trans v8
  have vL : m≤p:=by omega
  by_cases hμ_big : p^2≤z8 K (U2 f)
  . have vE : (0 : ℝ)<(p : ℝ):=by exact_mod_cast hp.pos
    have vZ : (p : ℝ)≤zy (z8 K (U2 f) : ℝ):=by
      rw [← YY (y6 p)];exact yP (by exact_mod_cast hμ_big)
    have vH : lambdaVal (z8 K (U2 f))≤2 / ((p : ℝ)+1):=by
      unfold lambdaVal;exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have vs : Bp p (z8 K (U2 f))≤1 / (p : ℝ):=by
      refine (Xp hp.pos vH).trans ?_
      have h1 : ((p : ℝ)+1)*(2 / ((p : ℝ)+1)) - 1=1:=by field_simp [(by positivity : (p : ℝ)+1≠0)];ring
      rw [h1]
    have VL : (1 : ℝ) / (p : ℝ)≤1 / (m : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0< m)) (by exact_mod_cast vL)
    exact vs.trans (VL.trans vk)
  have hp_lt5 : p<5:=by
    by_contra hge;push Not at hge
    exact Vp ⟨hge,vL,by omega⟩
  have Vu : p=2∨p=3:=by
    have:=hp.two_le
    interval_cases p
    . exact Or.inl rfl
    . exact Or.inr rfl
    . exfalso;exact absurd hp (by decide)
  rcases Vu with rfl | rfl
  ·
    have vx : m=2:=by omega
    by_cases v4 : ∃ (κ A B : K),κ≠0∧(A≠0∨B≠0) ∧
        xS 1 1 2 f=z1 κ*(z1 A*z0 0+z1 B*z0 1)^2
    . obtain ⟨κ,A,B,hκ,hAB,vf⟩:=v4
      obtain ⟨Φ,κ',_,va,v9⟩:=Xz (by rw [v2,vx]) hκ hAB vf
      let F:=Φ.toAlgEquiv f;have v1 : F ∈ (U0 1 : Ideal (S2 K))^2:=(Φ.mem_m_sq_iff f).mpr hf
      haveI : Module.Finite K (U2 F):=(Φ.module_finite_iff f).mpr inferInstance
      have hμ_ge4:=Xx hp v1 va (fun e he he0=>by
        have h1:=congrArg (z4 e) v9;rw [xT le_rfl le_rfl,if_pos (by omega)] at h1
        have v7 : (z1 κ'*z0 (1 : Fin 2)^2 : P2 K)=z6 (q0 0 2) κ':=by
          rw [z0,zk,Zd,one_pow,mul_one];apply congrArg (fun x=>z6 x κ');ext k;fin_cases k <;> simp [q0]
        rw [v7,zj,if_neg (fun h=>he0 (by rw [← h];simp))] at h1
        exact h1)
      rw [Φ.finrank_milnor_eq f] at hμ_ge4;omega
    . push Not at v4
      have v8:=Xl hp le_rfl (by rw [v2,vx]) (by rw [vx] at ve;exact ve) v4
      simp only [show (2 - 1 : ℕ)=1 from rfl,yN,div_one] at v8
      have Vh : Bp 2 (z8 K (U2 f))≤1:=by
        refine (Xo (by decide) hμ1).trans ?_
        unfold lambdaVal;rw [div_le_one (by positivity)]
        have : (1 : ℝ)≤zy (z8 K (U2 f) : ℝ):=by
          rw [← z0y];exact yP (by exact_mod_cast hμ1)
        linarith
      exact Vh.trans v8
  ·
    by_cases hm3 : m=3
    . by_cases v4 : ∃ (κ A B : K),κ≠0∧(A≠0∨B≠0) ∧
          xS 1 1 3 f=z1 κ*(z1 A*z0 0+z1 B*z0 1)^3
      . obtain ⟨κ,A,B,hκ,hAB,vf⟩:=v4
        obtain ⟨Φ,κ',_,va,v9⟩:=Xz (by rw [v2,hm3]) hκ hAB vf
        let F:=Φ.toAlgEquiv f;have v1 : F ∈ (U0 1 : Ideal (S2 K))^2:=(Φ.mem_m_sq_iff f).mpr hf
        haveI : Module.Finite K (U2 F):=(Φ.module_finite_iff f).mpr inferInstance
        have hμ_ge9:=Xx hp v1 va (fun e he he0=>by
          have h1:=congrArg (z4 e) v9;rw [xT le_rfl le_rfl,if_pos (by omega)] at h1
          have v7 : (z1 κ'*z0 (1 : Fin 2)^3 : P2 K)=z6 (q0 0 3) κ':=by
            rw [z0,zk,Zd,one_pow,mul_one];apply congrArg (fun x=>z6 x κ');ext k;fin_cases k <;> simp [q0]
          rw [v7,zj,if_neg (fun h=>he0 (by rw [← h];simp))] at h1
          exact h1)
        rw [Φ.finrank_milnor_eq f] at hμ_ge9;omega
      . push Not at v4
        have v8:=Xl hp (by omega : 2≤3) (by rw [v2,hm3]) (by rw [hm3] at ve;exact ve) v4
        simp only [show (3 - 1 : ℕ)=2 from rfl,Nat.cast_ofNat] at v8
        have hμ5 : 5≤z8 K (U2 f):=by
          have V8 : U3 f=zd {za K (0 : Fin 2) f,za K (1 : Fin 2) f}:=by
            rw [U3];congr 1;ext x;simp only [YB,Yz,YA]
            constructor
            . rintro ⟨i,rfl⟩;fin_cases i <;> simp
            . rintro (rfl | rfl)
              . exact ⟨0,rfl⟩
              . exact ⟨1,rfl⟩
          haveI : Module.Finite K (S2 K ⧸ zd {za K (0 : Fin 2) f,za K (1 : Fin 2) f}):=by
            rw [← V8];exact inferInstance
          have hdx_ge2 : 2≤(za K (0 : Fin 2) f).order.toNat:=by
            have h1:=X2 (a:=1) (c:=1) ((weightedOrder_ge_iff_one f 3).mpr (by rw [v2,hm3]))
            rw [weightedOrder_ge_iff_one,← Z9 (Zk.not.mpr vm)] at h1
            exact_mod_cast h1
          have hdy_ge2 : 2≤(za K (1 : Fin 2) f).order.toNat:=by
            have h1:=X3 (a:=1) (c:=1) ((weightedOrder_ge_iff_one f 3).mpr (by rw [v2,hm3]))
            rw [weightedOrder_ge_iff_one,← Z9 (Zk.not.mpr vT)] at h1
            exact_mod_cast h1
          have hfq:=Q6 vm vT (by omega) (by omega)
          have vu : z8 K (S2 K ⧸ zd {za K (0 : Fin 2) f,za K (1 : Fin 2) f}) =
              z8 K (U2 f):=by rw [← V8]
          rw [vu] at hfq
          by_cases hgt : 3≤(za K (0 : Fin 2) f).order.toNat∨3≤(za K (1 : Fin 2) f).order.toNat
          . rcases hgt with h1 | h2 <;> nlinarith
          . push Not at hgt
            have vD : (za K (0 : Fin 2) f).order.toNat=2:=by omega
            have vR : (za K (1 : Fin 2) f).order.toNat=2:=by omega
            have vB : xS 1 1 2 (za K (0 : Fin 2) f) =
                z7 0 (xS 1 1 3 f):=by
              ext d;rw [xT le_rfl le_rfl,ZG,xT le_rfl le_rfl]
              simp only [Zs,ZC,
                ZR (by decide : (1 : Fin 2)≠0),add_zero,one_mul]
              split_ifs with h1 h2
              . rw [zU]
              . omega
              . omega
              . ring
            have Vi : xS 1 1 2 (za K (1 : Fin 2) f) =
                z7 1 (xS 1 1 3 f):=by
              ext d;rw [xT le_rfl le_rfl,ZG,xT le_rfl le_rfl]
              simp only [Zs,ZC,
                ZR (by decide : (0 : Fin 2)≠1),add_zero,one_mul]
              split_ifs with h1 h2
              . rw [zU]
              . omega
              . omega
              . ring
            have vG:=QJ (xU (a:=1) (c:=1) (D:=3) le_rfl le_rfl f);simp only [yN,map_one,one_mul,Yw K 3,map_zero,zero_mul] at vG
            have VG : (z0 (1 : Fin 2) : P2 K) ∣ z7 0 (xS 1 1 3 f) :=
              Qh xh.symm ⟨-z7 1 (xS 1 1 3 f),by linear_combination vG⟩
            obtain ⟨L,hL⟩:=VG
            have Vb : z7 1 (xS 1 1 3 f)=L*(-z0 (0 : Fin 2)):=by
              apply mul_left_cancel₀ (zH (R:=K) (1 : Fin 2))
              linear_combination vG - z0 0*hL
            have V9 : z7 0 (xS 1 1 3 f)≠0:=by
              rw [← vB];have h:=xY vm;rwa [vD] at h
            have V2 : L≠0:=fun h0=>V9 (by rw [hL,h0,mul_zero])
            have Vr : L.IsHomogeneous 1:=by
              have h2h : (z7 0 (xS 1 1 3 f)).IsHomogeneous 2:=by
                rw [← vB];exact xV 2 _
              have ⟨_,hLh,Vn⟩:=Qm (zH (R:=K) (1 : Fin 2)) V2 (hL ▸ h2h)
              have hX1d : (z0 (1 : Fin 2) : P2 K).totalDegree=1 :=
                Qi (zH (R:=K) (1 : Fin 2)) (zx K 1)
              have : L.totalDegree=1:=by omega
              rwa [this] at hLh
            have vl:=hfq.2 ⟨L,z0 1,-z0 0,Vr,V2,
              by rw [vD,XB,vB,hL,mul_comm],
              by rw [vR,XB,Vi,Vb]⟩
            rw [vD,vR] at vl;exact vl
        exact (Xn (by decide) hμ5).trans (XC.trans v8)
    ·
      have vU : m=2:=by omega
      have Vy : (1 : ℝ) / 2≤U1 3 f:=by rw [vU] at vk;simpa using vk
      obtain ⟨Φ,h53⟩:=Xg hf;let F:=Φ.toAlgEquiv f;have v1 : F ∈ (U0 1 : Ideal (S2 K))^2:=(Φ.mem_m_sq_iff f).mpr hf
      haveI : Module.Finite K (U2 F):=(Φ.module_finite_iff f).mpr inferInstance
      have vd : F.order=((2 : ℕ) : ENat):=by rw [XA,v2,vU]
      rw [← Φ.finrank_milnor_eq f,← Φ.fPureThreshold_eq hp f]
      rcases h53 with ⟨a,c,t,κ,ha,hc,ht,hκ,v3,vI⟩ |
        ⟨a,c,D,α,β,r,κ,η,d,ha,hac,vv,hS,hr,hκ,hη_ne,hη_inj,vh,vb,hα_bd,_,vM,v3,vF⟩
      . exact XE hp v1 ha hc ht hκ v3 vI
      . by_cases hS1 : D=a+c
        . exact XF hp v1 ha hac vv hS1 hr hκ hη_ne hη_inj vh vb vM v3 vF
        . have hS_lt : a+c<D:=lt_of_le_of_ne hS (Ne.symm hS1)
          have hc : 1≤c:=ha.trans hac
          have Vk : D≤2*c:=by
            obtain ⟨e,hce,hdeg⟩:=(z0z.mp vd).1;have Vn : e 0+e 1=2:=by rwa [← q5]
            have hwt : D≤a*e 0+c*e 1:=by
              by_contra hlt;push Not at hlt
              exact hce ((weightedOrder_ge_iff (wVec a c) F D).mp v3 e (by rw [weight_wVec];exact hlt))
            nlinarith
          let v0:=∑ i : Fin r,d i
          have vA : 1≤v0 :=
            (vh ⟨0,hr⟩).trans (ZH (fun _ _=>Z4 _) (zo _))
          have hu_le2 : β+a*v0≤2:=by
            have : c*(β+a*v0)≤c*2:=by dsimp only [v0];nlinarith only [vb,Vk]
            exact y8 this hc
          have V7 : β+a*v0=2:=by
            by_contra hne
            have had : 1≤a*v0:=Z2 ha vA;have hu1 : β+a*v0=1:=by omega
            have had1 : a*v0=1:=by omega
            have hβ0 : β=0:=by omega
            have ha1 : a=1:=by have hle_a : a≤a*v0:=ZM a vA;omega
            have hd1 : v0=1:=by have:=YV v0 ha;omega
            rw [ha1,hβ0,show ∑ i : Fin r,d i=1 from hd1] at vb;rw [ha1] at hα_bd;have hα2 : 2≤α:=by omega
            nlinarith only [hα_bd,vb,hα2,hc]
          have v6 : D=2*c:=by
            have h1 : c*(β+a*v0)≤D:=by dsimp only [v0];rw [vb];nlinarith only []
            rw [V7] at h1;omega
          have hα0 : α=0:=by
            have h1 : c*(β+a*v0)=2*c:=by rw [V7];ring
            have h2 : a*α+c*(β+a*v0)=D:=by dsimp only [v0];rw [vb];ring
            nlinarith only [h1,h2,v6,ha]
          have vX : (1 : ℝ) / 2≤U1 3 F:=by rw [Φ.fPureThreshold_eq hp f];exact Vy
          by_cases ha2 : a=2
          ·
            subst ha2;have hβ0 : β=0:=by omega
            have hd1 : v0=1:=by omega
            have hr1 : r=1:=by
              have : r≤v0:=by dsimp only [v0];calc r=∑ _i : Fin r,1:=by simp
                _≤∑ i : Fin r,d i:=y4 fun i _=>vh i
              omega
            subst hr1;have hd0 : d 0=1:=by dsimp only [v0] at hd1;simpa using hd1
            have hc3 : 3≤c:=by
              by_contra hlt;push Not at hlt
              have hc2 : c=2:=by omega
              rw [hc2] at vv;norm_num at vv
            have vn : xS 2 c (2*c) F =
                z1 κ*z0 1^2+z1 (-(κ*η 0))*z0 0^c:=by
              rw [← v6,vF,hα0,hβ0,pow_zero,pow_zero,mul_one,mul_one,Yv,hd0,pow_one,map_neg,map_mul];ring
            by_cases h3c : 3 ∣ c
            . by_cases Ve : c=3
              . subst Ve
                have V4 : ((6 : ℕ) : ENat)≤zb (wVec 2 3) F:=by
                  rw [v6] at v3;exact v3
                have vj : z7 0 (xS 2 3 6 F)=0:=by
                  rw [show (6 : ℕ)=2*3 from rfl,vn]
                  simp only [map_add,ZB,Z7,Ze,
                    yu,yt (by decide : (1 : Fin 2)≠0),
                    smul_eq_mul,nsmul_eq_mul,mul_zero,zero_mul,add_zero,zero_add,mul_one]
                  have h30 : ((3 : ℕ) : P2 K)=0:=by rw [← map_natCast z1,Yw K 3,map_zero]
                  rw [h30];ring
                have hst:=X4 (a:=2) (c:=3) (D:=6) (by decide) (by decide) (by decide) (by decide) v1 V4 vj
                have hμ3 : 3≤z8 K (U2 F):=by omega
                have h1:=qq hp.two_le (wVec 2 3) V4;rw [← xW (by decide) (by decide),show (6 : ℕ)=2*3 from rfl,vn] at h1
                have vK : ((z1 κ*z0 (1 : Fin 2)^2+z1 (-(κ*η 0))*z0 0^3 : P2 K) : S2 K) =
                    z3 κ*((z0 (1 : Fin 2)^2 - z1 (η 0)*z0 0^3 : P2 K) : S2 K):=by
                  have VN : (z1 κ*z0 (1 : Fin 2)^2+z1 (-(κ*η 0))*z0 0^3 : P2 K) =
                      z1 κ*(z0 1^2 - z1 (η 0)*z0 0^3):=by
                    rw [map_neg,map_mul];ring
                  rw [VN,ym,MvPolynomial.coe_C]
                rw [vK,Xu hκ] at h1;exact (Xn (by decide) hμ3).trans (XD.trans ((Xm (hη_ne 0)).trans h1))
              . have hc6 : 6≤c:=by obtain ⟨q,rfl⟩:=h3c;omega
                have vj : z7 0 (xS 2 c (2*c) F)=0:=by
                  rw [vn]
                  simp only [map_add,ZB,Z7,Ze,
                    yu,yt (by decide : (1 : Fin 2)≠0),
                    smul_eq_mul,nsmul_eq_mul,mul_zero,zero_mul,add_zero,zero_add,mul_one]
                  have hc0 : ((c : ℕ) : P2 K)=0:=by
                    rw [← map_natCast z1,(zO K 3 c).mpr h3c,map_zero]
                  rw [hc0];ring
                have hst:=X4 (a:=2) (c:=c) (D:=2*c) (by decide) hc (by omega) (by omega) v1 (v6 ▸ v3) vj
                have hμ5 : 5≤z8 K (U2 F):=by
                  have h1 : c*(2*c - 1)≤c*(2*z8 K (U2 F)):=by
                    have : 2*c - 2+1=2*c - 1:=by omega
                    have : 2*c - c=c:=by omega
                    nlinarith
                  have:=y8 h1 hc
                  omega
                exact (Xn (by decide) hμ5).trans (XC.trans vX)
            . have vt : ((2*c : ℕ) : ENat)≤zb (wVec 2 c) F:=by
                rw [v6] at v3;exact v3
              exact Xv hp (A:=2) (B:=c) le_rfl (by omega)
                (by decide) h3c hκ (neg_ne_zero.mpr (mul_ne_zero hκ (hη_ne 0))) v1 vt vn
          ·
            have ha1 : a=1:=by
              have Vj : a*v0≤2:=by omega
              have ha_le2 : a≤2:=(ZM a vA).trans Vj;omega
            subst ha1
            have vc : (2 : K)≠0:=by
              intro h0;have:=(zO K 3 2).mp (by simpa using h0);omega
            have VF : ∃ (s γ : K),γ≠0 ∧
                zC ![z0 (0 : Fin 2),z0 1+z1 s*z0 0^c]
                  (xS 1 c (2*c) F) =
                z1 κ*z0 1^2+z1 (-(κ*γ))*z0 0^(2*c):=by
              have vO : xS 1 c (2*c) F =
                  z1 κ*z0 0^α*z0 1^β *
                    ∏ i : Fin r,(z0 1^1 - z1 (η i)*z0 0^c)^d i:=by
                rw [← v6];exact vF
              by_cases hβ1 : β=1
              . have hd1 : v0=1:=by omega
                have hr1 : r=1:=by
                  have : r≤v0:=by dsimp only [v0];calc r=∑ _i : Fin r,1:=by simp
                    _≤∑ i : Fin r,d i:=y4 fun i _=>vh i
                  omega
                subst hr1;have hd0 : d 0=1:=by dsimp only [v0] at hd1;simpa using hd1
                refine ⟨η 0 / 2,(η 0 / 2)^2,pow_ne_zero 2 (div_ne_zero (hη_ne 0) vc),?_⟩
                rw [vO,hα0,hβ1,pow_zero,pow_one,mul_one,Yv,hd0,pow_one]
                simp only [map_mul,map_sub,map_pow,ZW,ZV,Zc,
                  zn,zs]
                have hc1 : z1 (η 0 / 2)+z1 (η 0 / 2)=(z1 (η 0) : P2 K):=by
                  rw [← map_add];congr 1;field_simp [vc];ring
                have hc2 : z1 (η 0 / 2)*(z1 (η 0 / 2) - z1 (η 0)) =
                    (z1 (-((η 0 / 2)^2)) : P2 K):=by
                  rw [← map_sub,← map_mul];congr 1;field_simp [vc];ring
                have vJ : (z0 (0 : Fin 2)^c : P2 K)*z0 0^c=z0 0^(2*c):=by
                  rw [← pow_add,two_mul]
                calc (z1 κ : P2 K)*(z0 1+z1 (η 0 / 2)*z0 0^c) *
                      (z0 1+z1 (η 0 / 2)*z0 0^c - z1 (η 0)*z0 0^c)
                    = z1 κ*z0 1^2 +
                      z1 κ*(z1 (η 0 / 2)+z1 (η 0 / 2) - z1 (η 0))*z0 1*z0 0^c +
                      z1 κ*(z1 (η 0 / 2)*(z1 (η 0 / 2) - z1 (η 0)))*(z0 0^c*z0 0^c):=by ring
                  _=z1 κ*z0 1^2+z1 (-(κ*(η 0 / 2)^2))*z0 0^(2*c):=by
                      rw [hc1,sub_self,hc2,vJ,← map_mul];simp [mul_neg]
              . have hβ0 : β=0:=by omega
                have hd2 : v0=2:=by omega
                have vC : ∀ i : Fin r,d i=1:=fun i=>by
                  have:=vh i;have:=vM i;rw [v6] at this;nlinarith
                have hr2 : r=2:=by
                  have : v0=r:=by dsimp only [v0];calc ∑ i : Fin r,d i=∑ _i : Fin r,1:=zp rfl fun i _=>vC i
                    _=r:=by simp
                  omega
                subst hr2
                have hη_ne' : η 0 - η 1≠0:=sub_ne_zero.mpr fun h=>by
                  have:=hη_inj h;exact absurd (congrArg Fin.val this) (by decide)
                refine ⟨(η 0+η 1) / 2,((η 0 - η 1) / 2)^2,pow_ne_zero 2 (div_ne_zero hη_ne' vc),?_⟩
                rw [vO,hα0,hβ0,pow_zero,pow_zero,mul_one,mul_one,zL,
                    vC 0,vC 1]
                simp only [pow_one,map_mul,map_sub,map_pow,ZW,ZV,Zc,
                  zn,zs]
                have hc1 : (z1 ((η 0+η 1) / 2) - z1 (η 0)) +
                    (z1 ((η 0+η 1) / 2) - z1 (η 1))=(0 : P2 K):=by
                  rw [← map_sub,← map_sub,← map_add,← map_zero z1];congr 1;field_simp [vc];ring
                have hc2 : (z1 ((η 0+η 1) / 2) - z1 (η 0)) *
                    (z1 ((η 0+η 1) / 2) - z1 (η 1))=(z1 (-(((η 0 - η 1) / 2)^2)) : P2 K):=by
                  rw [← map_sub,← map_sub,← map_mul];congr 1;field_simp [vc];ring
                have vJ : (z0 (0 : Fin 2)^c : P2 K)*z0 0^c=z0 0^(2*c):=by
                  rw [← pow_add,two_mul]
                calc (z1 κ : P2 K) *
                      ((z0 1+z1 ((η 0+η 1) / 2)*z0 0^c - z1 (η 0)*z0 0^c) *
                       (z0 1+z1 ((η 0+η 1) / 2)*z0 0^c - z1 (η 1)*z0 0^c))
                    = z1 κ*z0 1^2 +
                      z1 κ*((z1 ((η 0+η 1) / 2) - z1 (η 0))+(z1 ((η 0+η 1) / 2) - z1 (η 1)))*z0 1*z0 0^c +
                      z1 κ*((z1 ((η 0+η 1) / 2) - z1 (η 0))*(z1 ((η 0+η 1) / 2) - z1 (η 1)))*(z0 0^c*z0 0^c):=by ring
                  _=z1 κ*z0 1^2+z1 (-(κ*((η 0 - η 1) / 2)^2))*z0 0^(2*c):=by
                      rw [hc1,hc2,vJ,← map_mul];simp [mul_neg]
            obtain ⟨s,γ,hγ,VM⟩:=VF;let v5 : S2 K:=z3 s*z2 0^c;have vz : zq v5=0:=by simp [v5,zero_pow (by omega : c≠0)]
            have vr : ∀ e : Fin 2 →₀ ℕ,e 1≠0→z5 e v5=0:=fun e he1=>by
              simp only [v5,Zo,z2,zM,one_pow,zu]
              split_ifs with h
              . exfalso;apply he1;rw [h];simp
              . ring
            have V0 : ∀ e : Fin 2 →₀ ℕ,e 0<c→z5 e v5=0:=fun e he0=>by
              simp only [v5,Zo,z2,zM,one_pow,zu]
              split_ifs with h
              . exfalso;have:=congrArg (fun x=>x 0) h;simp at this;omega
              . ring
            let Φsh:=U5.shear v5 vz vr;let F':=Φsh.toAlgEquiv F;have vY : F' ∈ (U0 1 : Ideal (S2 K))^2:=(Φsh.mem_m_sq_iff F).mpr v1
            haveI : Module.Finite K (U2 F'):=(Φsh.module_finite_iff F).mpr inferInstance
            rw [← Φsh.finrank_milnor_eq F,← Φsh.fPureThreshold_eq hp F]
            have va : ((2*c : ℕ) : ENat)≤zb (wVec 1 c) F' :=
              Xa hc vz vr V0 (v6 ▸ v3)
            have vV : xS 1 c (2*c) F' =
                z1 κ*z0 1^2+z1 (-(κ*γ))*z0 0^(2*c):=by
              have h1:=Xb hc vz vr V0 (v6 ▸ v3)
              have hcs : z5 (q0 c 0) v5=s:=by
                simp only [v5,Zo,z2,zM,
                  one_pow,zu]
                rw [if_pos (by ext k;fin_cases k <;> simp [q0]),mul_one]
              rw [hcs] at h1;exact h1.trans VM
            by_cases h3c : 3 ∣ c
            . have hc3 : 3≤c:=Y7 hc h3c
              have vj : z7 0 (xS 1 c (2*c) F')=0:=by
                rw [vV]
                simp only [map_add,ZB,Z7,Ze,
                  yu,yt (by decide : (1 : Fin 2)≠0),
                  smul_eq_mul,nsmul_eq_mul,mul_zero,zero_mul,add_zero,zero_add,mul_one]
                have Vt : ((2*c : ℕ) : P2 K)=0:=by
                  rw [← map_natCast z1,(zO K 3 (2*c)).mpr (dvd_mul_of_dvd_right h3c 2),map_zero]
                rw [Vt];ring
              have hst:=X4 le_rfl hc (by omega : 1<2*c) (by omega : c<2*c) vY va vj
              have hμ6 : 5≤z8 K (U2 F'):=by
                have h1 : c*(2*c)≤c*z8 K (U2 F'):=by
                  have : 2*c - 1+1=2*c:=by omega
                  have : 2*c - c=c:=by omega
                  nlinarith
                have:=y8 h1 hc;omega
              have VK : (1 : ℝ) / 2≤U1 3 F':=by rw [Φsh.fPureThreshold_eq hp F];exact vX
              exact (Xn (by decide) hμ6).trans (XC.trans VK)
            . have VB : ¬ 3 ∣ 2*c:=fun h=>by
                rcases hp.dvd_mul.mp h with h1 | h2
                . omega
                . exact h3c h2
              have vt : (((2*(2*c) : ℕ) : ENat))≤zb (wVec 2 (2*c)) F':=by
                rw [weightedOrder_ge_iff];intro d hd;rw [weight_wVec] at hd;have vK : 2*c*d 1=2*(c*d 1):=by ring
                exact (weightedOrder_ge_iff (wVec 1 c) F' (2*c)).mp va d (by rw [weight_wVec];omega)
              have Vo : xS 2 (2*c) (2*(2*c)) F' =
                  z1 κ*z0 1^2+z1 (-(κ*γ))*z0 0^(2*c):=by
                rw [← vV];ext d;rw [xT (by omega) (by omega),xT le_rfl hc]
                have vK : 2*c*d 1=2*(c*d 1):=by ring
                by_cases h : 1*d 0+c*d 1=2*c
                . rw [if_pos (by omega),if_pos h]
                . rw [if_neg (by omega),if_neg h]
              exact Xv hp (A:=2) (B:=2*c) le_rfl (by omega)
                (by decide) VB hκ (neg_ne_zero.mpr (mul_ne_zero hκ hγ)) vY vt Vo
theorem theorem_5_1 {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {f : S2 K} (hf : f ∈ (U0 1 : Ideal (S2 K))^2)
    [Module.Finite K (U2 f)] :
    Bp p (z8 K (U2 f))≤U1 p f:=by
  by_cases v8 : 5≤p∧f.order.toNat≤p∧z8 K (U2 f)<p^2
  . obtain ⟨hp5,v9,hμ_lt⟩:=v8
    obtain ⟨Φ,h53⟩:=Xg hf;let F:=Φ.toAlgEquiv f;have v0 : F ∈ (U0 1 : Ideal (S2 K))^2:=(Φ.mem_m_sq_iff f).mpr hf
    haveI : Module.Finite K (U2 F):=(Φ.module_finite_iff f).mpr inferInstance
    have vd:=pderiv_zero_ne_zero_of_finite_milnor v0;have ve : F≠0:=fun h0=>vd (by rw [h0,map_zero])
    have hF_ord_ne : F.order≠⊤:=Zk.not.mpr ve
    have va : F.order=(f.order.toNat : ENat):=by
      rw [XA,Z9 (by rwa [← XA Φ f])]
    rw [← Φ.finrank_milnor_eq f,← Φ.fPureThreshold_eq hp f];have hμ_lt' : z8 K (U2 F)<p^2:=by rwa [Φ.finrank_milnor_eq f]
    rcases h53 with ⟨a,c,t,κ,ha,hc,ht,hκ,v1,vc⟩ |
      ⟨a,c,D,α,β,r,κ,η,d,ha,hac,v4,hS,hr,hκ,hη_ne,hη_inj,v6,v2,hα_bd,hβ_bd,v3,v1,v7⟩
    . exact XE hp v0 ha hc ht hκ v1 vc
    . by_cases hS1 : D=a+c
      . exact XF hp v0 ha hac v4 hS1 hr hκ hη_ne hη_inj v6 v2 v3 v1 v7
      . have vb : a+c<D:=lt_of_le_of_ne hS (Ne.symm hS1)
        by_cases v5 : p ∣ a*c
        . exact Xy hp hp5 v0 v9 va hμ_lt' ha hac v4 vb hr hκ hη_ne hη_inj v6
            v2 hα_bd hβ_bd v3 v1 v7 v5
        . have hpa : ¬ p ∣ a:=fun h=>v5 (dvd_mul_of_dvd_left h c)
          have hpc : ¬ p ∣ c:=fun h=>v5 (dvd_mul_of_dvd_right h a);exact Xw hp hp5 v0 v9 va hμ_lt' ha hac v4 vb hr hκ hη_ne hη_inj v6
            v2 hα_bd hβ_bd v3 v1 v7 hpa hpc
  . exact XG hp hf v8
end SvorayPlaneCurve

theorem OMA.solution : OMA.R_arxiv_2606_04014_R1.H1 := by
  intro p hp K _ _ _ n hn f hf hfin _ _ _ _ _
  subst hn
  haveI : Module.Finite K (OMA.S_arxiv_2606_04014.MilnorAlgebra f) := hfin
  have h51 := SvorayPlaneCurve.theorem_5_1 hp hf
  -- Show the target bound equals `Bp p μ`!
  let μ := Module.finrank K (OMA.S_arxiv_2606_04014.MilnorAlgebra f)
  have hμ1 : 1 ≤ μ := by
    have hdx_ne := SvorayPlaneCurve.pderiv_zero_ne_zero_of_finite_milnor hf
    have hf_ne : f ≠ 0 := fun h0 => hdx_ne (by rw [h0, map_zero])
    have hm2 : ((2 : ℕ) : ℕ∞) ≤ f.order := by
      rw [← SvorayPlaneCurve.weightedOrder_ge_iff_one, SvorayPlaneCurve.weightedOrder_ge_iff]
      intro e he; rw [SvorayPlaneCurve.weight_wVec] at he
      exact SvorayPlaneCurve.coeff_eq_zero_of_mem_m_sq hf (by omega)
    have hmil := SvorayPlaneCurve.weighted_milnor_bound_of_ord le_rfl le_rfl (by decide : 1 < 2) (by decide : 1 < 2) hf
      ((SvorayPlaneCurve.weightedOrder_ge_iff_one f 2).mpr hm2)
    simpa [μ] using hmil
  have hrpow : Real.rpow (μ : ℝ) (1 / ((2 : ℕ) : ℝ)) = Real.sqrt (μ : ℝ) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have hlam_le1 : ((2 : ℕ) : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / ((2 : ℕ) : ℝ))) ≤ 1 := by
    rw [hrpow]; norm_num
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ Real.sqrt (μ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hμ1)
    linarith
  have ht_eq : min 1 (((2 : ℕ) : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / ((2 : ℕ) : ℝ)))) =
      SvorayPlaneCurve.lambdaVal μ := by
    rw [min_eq_right hlam_le1, hrpow]
    unfold SvorayPlaneCurve.lambdaVal; norm_num
  have hB_eq : min 1 (((2 : ℕ) : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / ((2 : ℕ) : ℝ)))) -
      (((2 : ℕ) : ℝ) - 1 - min 1 (((2 : ℕ) : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / ((2 : ℕ) : ℝ))))) / (p : ℝ) =
      SvorayPlaneCurve.Bp p μ := by
    rw [ht_eq]
    unfold SvorayPlaneCurve.Bp
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast; field_simp [hp_ne]; ring
  rw [hB_eq]
  exact h51
