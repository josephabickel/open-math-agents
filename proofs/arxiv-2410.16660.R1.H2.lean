import OMAReductions.R_arxiv_2410_16660_R1

-- Step arxiv-2410.16660.R1.H2: hypothesis H2 of reduction arxiv-2410.16660.R1
-- Credit: @josephabickel

namespace OMA.P_arxiv_2410_16660_R1_H2

open Finset

lemma zmod_nsmul_mod {V : Type*} [AddCommGroup V] {q : ℕ}
    (hqV : ∀ v : V, q • v = 0) (m : ℕ) (v : V) : (m % q) • v = m • v := by
  conv_rhs => rw [← Nat.div_add_mod m q]
  rw [add_nsmul, mul_comm q (m / q), mul_nsmul, hqV, zero_add]

def mkZModModule {V : Type*} [AddCommGroup V] {q : ℕ} [Fact q.Prime]
    (hqV : ∀ v : V, q • v = 0) : Module (ZMod q) V where
  smul c v := c.val • v
  one_smul v := by
    change (1 : ZMod q).val • v = v
    rw [ZMod.val_one, one_nsmul]
  mul_smul a b v := by
    change (a * b).val • v = a.val • (b.val • v)
    rw [ZMod.val_mul, zmod_nsmul_mod hqV, mul_comm a.val b.val, mul_nsmul]
  smul_zero c := by
    change c.val • (0 : V) = 0
    exact smul_zero c.val
  smul_add c u v := by
    change c.val • (u + v) = c.val • u + c.val • v
    exact smul_add c.val u v
  add_smul a b v := by
    change (a + b).val • v = a.val • v + b.val • v
    rw [ZMod.val_add, zmod_nsmul_mod hqV, add_nsmul]
  zero_smul v := by
    change (0 : ZMod q).val • v = 0
    simp

lemma mkZModModule_smul {V : Type*} [AddCommGroup V] {q : ℕ} [Fact q.Prime]
    (hqV : ∀ v : V, q • v = 0) (c : ZMod q) (v : V) :
    let _ : Module (ZMod q) V := mkZModModule hqV
    c • v = c.val • v := rfl

lemma module_finite_of_discrete {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] :
    Module.Finite ℤ L := by
  let E : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (L : Set _)
  let L' : Submodule ℤ E := L.comap (E.subtype.restrictScalars ℤ)
  have hmem : ∀ x : L, (x : EuclideanSpace ℝ (Fin n)) ∈ E := fun x =>
    Submodule.subset_span x.2
  let e : L ≃ₗ[ℤ] L' :=
    { toFun := fun x => ⟨⟨x.1, hmem x⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcont : Continuous (fun y : L' => (e.symm y : L)) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  have : DiscreteTopology L' := DiscreteTopology.of_continuous_injective hcont e.symm.injective
  have : IsZLattice ℝ L' := by
    constructor
    apply top_unique
    intro y _
    have hmap : Submodule.map E.subtype (Submodule.span ℝ (L' : Set E)) = E := by
      rw [Submodule.map_span]
      congr 1
      ext z
      simp only [Set.mem_image, SetLike.mem_coe, Submodule.coe_subtype]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz; exact ⟨⟨z, Submodule.subset_span hz⟩, hz, rfl⟩
    have hy' : (y : EuclideanSpace ℝ (Fin n)) ∈ Submodule.map E.subtype (Submodule.span ℝ (L' : Set E)) :=
      hmap.symm ▸ y.2
    obtain ⟨w, hw, hweq⟩ := hy'
    exact (Subtype.ext hweq : w = y) ▸ hw
  have : Module.Finite ℤ L' := ZLattice.module_finite ℝ L'
  exact Module.Finite.equiv e.symm

lemma exists_dual_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {v : V} (hv : v ≠ 0) : ∃ ψ : V →ₗ[F] F, ψ v ≠ 0 := by
  let b := Module.Basis.ofVectorSpace F V
  by_contra! h
  apply hv
  apply b.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  exact h (b.coord i)

lemma exists_dual_zero_and_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {g x : V} (hnot : ∀ c : F, x ≠ c • g) :
    ∃ φ : V →ₗ[F] F, φ g = 0 ∧ φ x ≠ 0 := by
  let S : Submodule F V := Submodule.span F {g}
  have hxS : x ∉ S := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    exact hnot c hc.symm
  have hne : Submodule.Quotient.mk (p := S) x ≠ 0 := by
    intro h0
    exact hxS ((Submodule.Quotient.mk_eq_zero S).mp h0)
  obtain ⟨ψ, hψ⟩ := exists_dual_ne_zero (F := F) hne
  refine ⟨ψ.comp S.mkQ, ?_, hψ⟩
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  have hgS : g ∈ S := Submodule.subset_span (Set.mem_singleton g)
  rw [(Submodule.Quotient.mk_eq_zero S).mpr hgS, map_zero]

lemma card_dual_ker_le {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype (V →ₗ[F] F)]
    [DecidableEq F]
    (g : V) :
    Fintype.card (V →ₗ[F] F) ≤
      Fintype.card F * (Finset.univ.filter (fun φ : V →ₗ[F] F => φ g = 0)).card := by
  let Wg := Finset.univ.filter (fun φ : V →ₗ[F] F => φ g = 0)
  by_cases hg : g = 0
  · have huniv : Wg = Finset.univ := by
      ext φ
      simp [Wg, hg]
    change Fintype.card (V →ₗ[F] F) ≤ Fintype.card F * Wg.card
    rw [huniv, Finset.card_univ]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  · obtain ⟨φ₀, hφ₀⟩ := exists_dual_ne_zero (F := F) hg
    let u : V →ₗ[F] F := (φ₀ g)⁻¹ • φ₀
    have hu : u g = 1 := by
      simp only [u, LinearMap.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hφ₀
    let e : (V →ₗ[F] F) ≃ F × {φ : V →ₗ[F] F // φ ∈ Wg} :=
      { toFun := fun φ => (φ g, ⟨φ - (φ g) • u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hu, mul_one, sub_self]⟩⟩)
        invFun := fun p => p.1 • u + p.2.1
        left_inv := fun φ => add_sub_cancel (φ g • u) φ
        right_inv := fun ⟨t, ⟨ψ, hψ⟩⟩ => by
          have hψg : ψ g = 0 := (Finset.mem_filter.mp hψ).2
          have h1 : (t • u + ψ) g = t := by
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hu, hψg, mul_one, add_zero]
          apply Prod.ext
          · exact h1
          · apply Subtype.ext
            dsimp
            rw [hu, hψg, mul_one, add_zero, add_sub_cancel_left] }
    change Fintype.card (V →ₗ[F] F) ≤ Fintype.card F * Wg.card
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]

lemma card_dual_ker_inter {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype (V →ₗ[F] F)]
    [DecidableEq F]
    {g x : V} (hnot : ∀ c : F, x ≠ c • g) :
    Fintype.card F *
      (Finset.univ.filter (fun φ : V →ₗ[F] F => φ g = 0 ∧ φ x = 0)).card =
    (Finset.univ.filter (fun φ : V →ₗ[F] F => φ g = 0)).card := by
  let Wg := Finset.univ.filter (fun φ : V →ₗ[F] F => φ g = 0)
  let Kg := Finset.univ.filter (fun φ : V →ₗ[F] F => φ g = 0 ∧ φ x = 0)
  obtain ⟨φ₀, hφg, hφx⟩ := exists_dual_zero_and_ne_zero hnot
  let u : V →ₗ[F] F := (φ₀ x)⁻¹ • φ₀
  have hug : u g = 0 := by
    simp only [u, LinearMap.smul_apply, smul_eq_mul, hφg, mul_zero]
  have hux : u x = 1 := by
    simp only [u, LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hφx
  let e : {φ : V →ₗ[F] F // φ ∈ Wg} ≃ F × {φ : V →ₗ[F] F // φ ∈ Kg} :=
    { toFun := fun ⟨φ, hφ⟩ =>
        have hφ0 : φ g = 0 := (Finset.mem_filter.mp hφ).2
        (φ x, ⟨φ - (φ x) • u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hφ0, hug, mul_zero, sub_self],
           by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hux, mul_one, sub_self]⟩⟩⟩)
      invFun := fun ⟨t, ⟨ψ, hψ⟩⟩ =>
        have hψg : ψ g = 0 := (Finset.mem_filter.mp hψ).2.1
        ⟨t • u + ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hug, hψg, mul_zero, add_zero]⟩⟩
      left_inv := fun ⟨φ, _⟩ => Subtype.ext (add_sub_cancel (φ x • u) φ)
      right_inv := fun ⟨t, ⟨ψ, hψ⟩⟩ => by
        have hψx : ψ x = 0 := (Finset.mem_filter.mp hψ).2.2
        have h1 : (t • u + ψ) x = t := by
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hux, hψx, mul_one, add_zero]
        apply Prod.ext
        · exact h1
        · apply Subtype.ext
          dsimp
          rw [hux, hψx, mul_one, add_zero, add_sub_cancel_left] }
  change Fintype.card F * Kg.card = Wg.card
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe] at hc
  exact hc.symm

end OMA.P_arxiv_2410_16660_R1_H2

theorem OMA.solution : OMA.R_arxiv_2410_16660_R1.H2 := by
  classical
  intro n L B G q hdisc hprime hqB hGne hBL hGL hsep
  have : DiscreteTopology L := hdisc
  have : Fact q.Prime := ⟨hprime⟩
  have : Module.Finite ℤ L := OMA.P_arxiv_2410_16660_R1_H2.module_finite_of_discrete L
  let qL : Submodule ℤ L := LinearMap.range ((q : ℤ) • (LinearMap.id : L →ₗ[ℤ] L))
  let V := L ⧸ qL
  let π : L →ₗ[ℤ] V := qL.mkQ
  have hqV : ∀ v : V, q • v = 0 := by
    intro v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective qL v
    change Submodule.Quotient.mk (q • x) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨x, natCast_zsmul x q⟩
  let _ : Module (ZMod q) V := OMA.P_arxiv_2410_16660_R1_H2.mkZModModule hqV
  have : Module.Finite ℤ V := Module.Finite.of_surjective π (Submodule.Quotient.mk_surjective qL)
  have : Module.Finite (ZMod q) V := by
    obtain ⟨s, hs⟩ := ‹Module.Finite ℤ V›
    refine ⟨⟨s, ?_⟩⟩
    apply top_unique
    intro v _
    have hv : v ∈ Submodule.span ℤ (s : Set V) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) ?_ hv
    · intro x hx; exact Submodule.subset_span hx
    · intro a x _ hx
      have hsmul : a • x = ((a : ZMod q)) • x := by
        rw [OMA.P_arxiv_2410_16660_R1_H2.mkZModModule_smul hqV]
        have hmod : a = (q : ℤ) * (a / (q : ℤ)) + (a % (q : ℤ)) := (Int.mul_ediv_add_emod a q).symm
        have hnn : 0 ≤ a % (q : ℤ) := Int.emod_nonneg a (by exact_mod_cast hprime.ne_zero)
        have hval_int : ((a : ZMod q).val : ℤ) = a % (q : ℤ) := ZMod.val_intCast a
        have hval : (a : ZMod q).val = (a % (q : ℤ)).toNat := by omega
        rw [hval]
        conv_lhs => rw [hmod]
        rw [add_zsmul, mul_zsmul, natCast_zsmul, hqV, zero_add]
        conv_lhs => rw [← Int.toNat_of_nonneg hnn]
        rw [natCast_zsmul]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hx
  have : Finite V := Module.finite_of_finite (ZMod q)
  let _ : Fintype V := Fintype.ofFinite V
  let Dual := V →ₗ[ZMod q] ZMod q
  have : Finite Dual := Finite.of_injective (fun φ : Dual => (φ : V → ZMod q)) DFunLike.coe_injective
  let _ : Fintype Dual := Fintype.ofFinite Dual
  let proj (x : EuclideanSpace ℝ (Fin n)) : V :=
    if hx : x ∈ L then π ⟨x, hx⟩ else 0
  let B₀ := B.filter (fun x => x ≠ 0)
  have hB₀ : 2 * B₀.card < q :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)) hqB
  have hnot_mul : ∀ x ∈ B₀, ∀ g ∈ G, ∀ c : ZMod q, proj x ≠ c • proj g := by
    intro x hx g hg c heq
    have hxB : x ∈ B := (Finset.mem_filter.mp hx).1
    have hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2
    have hxL : x ∈ L := hBL x hxB
    have hgL : g ∈ L := hGL g hg
    simp only [proj, dif_pos hxL, dif_pos hgL] at heq
    rw [OMA.P_arxiv_2410_16660_R1_H2.mkZModModule_smul hqV] at heq
    rw [← map_nsmul, ← sub_eq_zero, ← map_sub] at heq
    have hmem : (⟨x, hxL⟩ : L) - c.val • (⟨g, hgL⟩ : L) ∈ qL :=
      (Submodule.Quotient.mk_eq_zero qL).mp heq
    obtain ⟨z, hz⟩ := hmem
    have hzeq : (q : ℤ) • (z : EuclideanSpace ℝ (Fin n)) = x + (-(c.val : ℤ)) • g := by
      have hval := congrArg Subtype.val hz
      change (q : ℤ) • (z : EuclideanSpace ℝ (Fin n)) = x - c.val • g at hval
      rw [hval, sub_eq_add_neg, neg_smul, natCast_zsmul]
    exact hsep x hxB hx0 g hg (-(c.val : ℤ)) z.1 z.2 hzeq
  have hgood_bound : ∀ g ∈ G,
      Fintype.card Dual ≤
        2 * q * (Finset.univ.filter (fun φ : Dual => φ (proj g) = 0 ∧ ∀ x ∈ B₀, φ (proj x) ≠ 0)).card := by
    intro g hg
    let Wg := Finset.univ.filter (fun φ : Dual => φ (proj g) = 0)
    let Gg := Finset.univ.filter (fun φ : Dual => φ (proj g) = 0 ∧ ∀ x ∈ B₀, φ (proj x) ≠ 0)
    let Bad (x : EuclideanSpace ℝ (Fin n)) :=
      Finset.univ.filter (fun φ : Dual => φ (proj g) = 0 ∧ φ (proj x) = 0)
    have hsub : Wg \ Gg ⊆ B₀.biUnion Bad := by
      intro φ hφ
      rw [Finset.mem_sdiff] at hφ
      have h1 : φ (proj g) = 0 := (Finset.mem_filter.mp hφ.1).2
      have h2 : ¬ ∀ x ∈ B₀, φ (proj x) ≠ 0 := by
        intro hall
        exact hφ.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hall⟩)
      push Not at h2
      obtain ⟨x, hx, hφx⟩ := h2
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hφx⟩⟩
    have hGg_sub : Gg ⊆ Wg := fun φ hφ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2.1⟩
    have hdiff : Wg.card ≤ Gg.card + ∑ x ∈ B₀, (Bad x).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hGg_sub
      have h2 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      omega
    have hq_bad : ∀ x ∈ B₀, q * (Bad x).card = Wg.card := fun x hx => by
      simpa [ZMod.card] using
        OMA.P_arxiv_2410_16660_R1_H2.card_dual_ker_inter (F := ZMod q) (hnot_mul x hx g hg)
    have hq_sum : q * ∑ x ∈ B₀, (Bad x).card = B₀.card * Wg.card := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hq_bad, Finset.sum_const, smul_eq_mul]
    have h1 : q * Wg.card ≤ q * Gg.card + B₀.card * Wg.card := by
      rw [← hq_sum, ← Nat.mul_add]
      exact Nat.mul_le_mul_left q hdiff
    have h2 : q * Wg.card ≤ 2 * q * Gg.card := by
      have : (2 * (q - B₀.card)) * Wg.card ≤ 2 * q * Gg.card := by
        have hsub' : (q - B₀.card) * Wg.card ≤ q * Gg.card := by
          rw [Nat.sub_mul]
          omega
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hsub'
      have hqle : q ≤ 2 * (q - B₀.card) := by omega
      exact (Nat.mul_le_mul_right Wg.card hqle).trans this
    have h3 : Fintype.card Dual ≤ q * Wg.card := by
      simpa [ZMod.card] using OMA.P_arxiv_2410_16660_R1_H2.card_dual_ker_le (F := ZMod q) (proj g)
    exact h3.trans h2
  let score (φ : Dual) : ℕ :=
    if ∀ x ∈ B₀, φ (proj x) ≠ 0 then
      2 * q * (G.filter (fun g => φ (proj g) = 0)).card
    else 0
  have hsum_ge : G.card * Fintype.card Dual ≤ ∑ φ : Dual, score φ := by
    calc
      G.card * Fintype.card Dual = ∑ _g ∈ G, Fintype.card Dual := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ g ∈ G, 2 * q *
            (Finset.univ.filter (fun φ : Dual => φ (proj g) = 0 ∧ ∀ x ∈ B₀, φ (proj x) ≠ 0)).card :=
        Finset.sum_le_sum hgood_bound
      _ = ∑ g ∈ G, ∑ φ : Dual,
            if φ (proj g) = 0 ∧ ∀ x ∈ B₀, φ (proj x) ≠ 0 then 2 * q else 0 := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ φ : Dual, ∑ g ∈ G,
            if φ (proj g) = 0 ∧ ∀ x ∈ B₀, φ (proj x) ≠ 0 then 2 * q else 0 := Finset.sum_comm
      _ = ∑ φ : Dual, score φ := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        dsimp only [score]
        by_cases hall : ∀ x ∈ B₀, φ (proj x) ≠ 0
        · rw [if_pos hall]
          have heq : (∑ g ∈ G, if φ (proj g) = 0 ∧ ∀ x ∈ B₀, φ (proj x) ≠ 0 then 2 * q else 0) =
              ∑ g ∈ G, if φ (proj g) = 0 then 2 * q else 0 := by
            refine Finset.sum_congr rfl fun g _ => ?_
            by_cases hg0 : φ (proj g) = 0
            · rw [if_pos ⟨hg0, hall⟩, if_pos hg0]
            · rw [if_neg (fun h => hg0 h.1), if_neg hg0]
          rw [heq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            mul_comm]
        · rw [if_neg hall]
          have heq : (∑ g ∈ G, if φ (proj g) = 0 ∧ ∀ x ∈ B₀, φ (proj x) ≠ 0 then 2 * q else 0) =
              ∑ _g ∈ G, 0 := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [if_neg (fun h => hall h.2)]
          rw [heq, Finset.sum_const_zero]
  have hex : ∃ φ : Dual, G.card ≤ score φ := by
    by_contra! hlt
    have h1 : ∑ φ : Dual, score φ < ∑ _φ : Dual, G.card := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Dual))
      intro φ _; exact hlt φ
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h1
    omega
  obtain ⟨φ, hφ⟩ := hex
  have hGpos : 0 < G.card := Finset.card_pos.mpr hGne
  have hgood : ∀ x ∈ B₀, φ (proj x) ≠ 0 := by
    by_contra hbad
    have hsc0 : score φ = 0 := if_neg hbad
    rw [hsc0] at hφ
    omega
  have hScard : G.card ≤ 2 * q * (G.filter (fun g => φ (proj g) = 0)).card := by
    have hsc : score φ = 2 * q * (G.filter (fun g => φ (proj g) = 0)).card := if_pos hgood
    rwa [hsc] at hφ
  let K : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {x | ∃ hx : x ∈ L, φ (π ⟨x, hx⟩) = 0}
      zero_mem' := ⟨L.zero_mem, by change φ (π 0) = 0; rw [map_zero, map_zero]⟩
      add_mem' := by
        rintro x y ⟨hx, hφx⟩ ⟨hy, hφy⟩
        refine ⟨L.add_mem hx hy, ?_⟩
        have : (⟨x + y, L.add_mem hx hy⟩ : L) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [this, map_add, map_add, hφx, hφy, add_zero]
      smul_mem' := by
        rintro a x ⟨hx, hφx⟩
        refine ⟨L.smul_mem a hx, ?_⟩
        have : (⟨a • x, L.smul_mem a hx⟩ : L) = a • ⟨x, hx⟩ := rfl
        rw [this, map_zsmul, map_zsmul, hφx, smul_zero] }
  let S := G.filter (fun g => φ (proj g) = 0)
  refine ⟨K, S, ?_, ?_, ?_, Finset.filter_subset _ _, ?_, hScard⟩
  · intro x hx; exact hx.1
  · intro x hx
    refine ⟨L.smul_mem (q : ℤ) hx, ?_⟩
    have : (⟨(q : ℤ) • x, L.smul_mem (q : ℤ) hx⟩ : L) = (q : ℤ) • ⟨x, hx⟩ := rfl
    rw [this, map_zsmul, natCast_zsmul, hqV, map_zero]
  · intro x hxB hxK
    by_contra hx0
    have hxB₀ : x ∈ B₀ := Finset.mem_filter.mpr ⟨hxB, hx0⟩
    have h1 := hgood x hxB₀
    obtain ⟨hxL, hφx⟩ := hxK
    simp only [proj, dif_pos hxL] at h1
    exact h1 hφx
  · intro x hxS
    have hxG : x ∈ G := (Finset.mem_filter.mp hxS).1
    have hφx : φ (proj x) = 0 := (Finset.mem_filter.mp hxS).2
    have hxL : x ∈ L := hGL x hxG
    simp only [proj, dif_pos hxL] at hφx
    exact ⟨hxL, hφx⟩
