import OMAReductions.R_mo_378950_R1

-- Credit: @josephabickel

open Filter Finset
open scoped Topology BigOperators

namespace OMA.P_mo_378950_R1_H2

open OMA.S_mo_378950 (HasCompleteMinor hadwiger)
open OMA.R_mo_378950_R1 (minor_le)

/-! ## Section 1: Elementary analytic inequalities -/

private lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  exact (Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ))
    (fun i _ => by positivity) hmem).trans hsum

private lemma rpow_two_neg_eq_inv_pow (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℝ)) = (2 : ℝ)⁻¹ ^ k := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]

private lemma card_filter_add_card_filter_not' {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h1 : s.filter (fun x => ¬ p x) = s \ s.filter p := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [h1, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset p s)]

/-! ## Section 2: Finite edge-space probability on `SimpleGraph (Fin n)` -/

private abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private noncomputable def graphEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ (Edge n → Bool) :=
  letI : ∀ (G : SimpleGraph (Fin n)) (e : Edge n), Decidable (e.1 ∈ G.edgeSet) :=
    fun _ _ => Classical.propDecidable _
  { toFun := fun G e => decide (e.1 ∈ G.edgeSet)
    invFun := fun f =>
      { Adj := fun u v => ∃ h : u ≠ v, f ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using h⟩ = true
        symm := ⟨fun u v ⟨h, hf⟩ =>
          ⟨h.symm, by
            have heq : (⟨s(v, u), by simpa [Sym2.mk_isDiag_iff] using h.symm⟩ : Edge n) =
                ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using h⟩ := by
              apply Subtype.ext
              exact Sym2.eq_swap
            rwa [heq]⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ => h rfl⟩ }
    left_inv := fun G => by
      ext u v
      simp only [decide_eq_true_eq, SimpleGraph.mem_edgeSet]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨G.ne_of_adj h, h⟩⟩
    right_inv := fun f => by
      funext ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
        simp [SimpleGraph.mem_edgeSet, huv] }

private lemma graphEquiv_apply_eq_true {n : ℕ} (G : SimpleGraph (Fin n)) (e : Edge n) :
    graphEquiv n G e = true ↔ e.1 ∈ G.edgeSet := by
  simp [graphEquiv]

private lemma graphEquiv_apply_eq_false {n : ℕ} (G : SimpleGraph (Fin n)) (e : Edge n) :
    graphEquiv n G e = false ↔ e.1 ∉ G.edgeSet := by
  simp [graphEquiv]

private noncomputable def gCount {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : ℕ := by
  classical
  letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  exact Fintype.card {G : SimpleGraph (Fin n) // P G}

private noncomputable def gProb {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : ℝ := by
  classical
  letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  exact (gCount P : ℝ) / (Fintype.card (SimpleGraph (Fin n)) : ℝ)

private lemma card_simpleGraph_pos (n : ℕ) [Fintype (SimpleGraph (Fin n))] :
    0 < (Fintype.card (SimpleGraph (Fin n)) : ℝ) := by
  haveI : Nonempty (SimpleGraph (Fin n)) := ⟨⊥⟩
  exact_mod_cast Fintype.card_pos

private lemma card_subtype_add_card_subtype_not {α : Type*} [Fintype α] (p : α → Prop)
    [Fintype {x : α // p x}] [Fintype {x : α // ¬ p x}] :
    Fintype.card {x : α // p x} + Fintype.card {x : α // ¬ p x} = Fintype.card α := by
  classical
  rw [← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if hx : p x then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
      left_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr x => simp [x.2]
      right_inv := fun x => by
        by_cases hx : p x <;> simp [hx] }

private lemma card_fintype_congr {α : Type*} (i₁ i₂ : Fintype α) :
    @Fintype.card α i₁ = @Fintype.card α i₂ :=
  congrArg (@Fintype.card α) (Subsingleton.elim i₁ i₂)

private lemma gProb_eq_card_div {n : ℕ} (P : SimpleGraph (Fin n) → Prop)
    [iG : Fintype (SimpleGraph (Fin n))] [iP : Fintype {G : SimpleGraph (Fin n) // P G}] :
    gProb P = (Fintype.card {G : SimpleGraph (Fin n) // P G} : ℝ) /
      (Fintype.card (SimpleGraph (Fin n)) : ℝ) := by
  unfold gProb gCount
  congr 1
  · exact_mod_cast card_fintype_congr _ iP
  · exact_mod_cast card_fintype_congr _ iG

private lemma sum_ite_div_eq_gProb {n : ℕ} [Fintype (SimpleGraph (Fin n))]
    (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    (∑ G : SimpleGraph (Fin n), if P G then (1 : ℝ) else 0) /
      (Fintype.card (SimpleGraph (Fin n)) : ℝ) = gProb P := by
  rw [gProb_eq_card_div P]
  congr 1
  rw [Finset.sum_boole]
  exact_mod_cast (Fintype.card_subtype P).symm

private lemma gProb_nonneg {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : 0 ≤ gProb P := by
  classical
  unfold gProb
  positivity

private lemma gProb_mono {n : ℕ} {P Q : SimpleGraph (Fin n) → Prop}
    (h : ∀ G, P G → Q G) : gProb P ≤ gProb Q := by
  classical
  letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  unfold gProb gCount
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hle : Fintype.card {G : SimpleGraph (Fin n) // P G} ≤
      Fintype.card {G : SimpleGraph (Fin n) // Q G} :=
    Fintype.card_le_of_injective (fun x : {G : SimpleGraph (Fin n) // P G} => (⟨x.1, h x.1 x.2⟩ : {G : SimpleGraph (Fin n) // Q G}))
      (fun _ _ hxy => Subtype.ext (congrArg (Subtype.val : {G : SimpleGraph (Fin n) // Q G} → SimpleGraph (Fin n)) hxy))
  exact_mod_cast hle

private lemma gProb_or_le {n : ℕ} (P Q : SimpleGraph (Fin n) → Prop) :
    gProb (fun G => P G ∨ Q G) ≤ gProb P + gProb Q := by
  classical
  letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [← sum_ite_div_eq_gProb (fun G => P G ∨ Q G),
      ← sum_ite_div_eq_gProb P, ← sum_ite_div_eq_gProb Q, ← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (card_simpleGraph_pos n).le
  apply Finset.sum_le_sum
  intro G _
  by_cases hP : P G <;> by_cases hQ : Q G <;> simp [hP, hQ]

private lemma gProb_exists_le {n : ℕ} {ι : Type*} (S : Finset ι)
    (P : ι → SimpleGraph (Fin n) → Prop) :
    gProb (fun G => ∃ i ∈ S, P i G) ≤ ∑ i ∈ S, gProb (P i) := by
  classical
  letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [← sum_ite_div_eq_gProb (fun G => ∃ i ∈ S, P i G)]
  have hsum : ∑ i ∈ S, gProb (P i) =
      (∑ G : SimpleGraph (Fin n), ∑ i ∈ S, if P i G then (1 : ℝ) else 0) /
        (Fintype.card (SimpleGraph (Fin n)) : ℝ) := by
    simp_rw [← sum_ite_div_eq_gProb]
    rw [← Finset.sum_div, Finset.sum_comm]
  rw [hsum]
  apply div_le_div_of_nonneg_right _ (card_simpleGraph_pos n).le
  apply Finset.sum_le_sum
  intro G _
  by_cases hex : ∃ i ∈ S, P i G
  · rw [if_pos hex]
    obtain ⟨i₀, hi₀, hPi₀⟩ := hex
    have hle := Finset.single_le_sum (f := fun i => if P i G then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) hi₀
    simpa [hPi₀] using hle
  · rw [if_neg hex]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

private lemma gProb_markov {n : ℕ} {ι : Type*} (S : Finset ι)
    (E : ι → SimpleGraph (Fin n) → Prop) [∀ G, DecidablePred (fun i => E i G)]
    {t : ℝ} (ht : 0 < t) :
    gProb (fun G => t ≤ ((S.filter (fun i => E i G)).card : ℝ)) ≤
      (∑ i ∈ S, gProb (E i)) / t := by
  classical
  letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [← sum_ite_div_eq_gProb]
  have hsum : ∑ i ∈ S, gProb (E i) =
      (∑ G : SimpleGraph (Fin n), ((S.filter (fun i => E i G)).card : ℝ)) /
        (Fintype.card (SimpleGraph (Fin n)) : ℝ) := by
    simp_rw [← sum_ite_div_eq_gProb]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro G _
    rw [Finset.sum_boole]
  rw [hsum, div_right_comm]
  apply div_le_div_of_nonneg_right _ (card_simpleGraph_pos n).le
  rw [le_div_iff₀ ht, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro G _
  by_cases hG : t ≤ ((S.filter (fun i => E i G)).card : ℝ)
  · simpa [hG] using hG
  · simp only [hG, ↓reduceIte, zero_mul]
    exact Nat.cast_nonneg _

/-- Exact probability that no edge in `E` is present in `G`. -/
private lemma gProb_noEdge {n : ℕ} (E : Finset (Edge n)) :
    gProb (fun G => ∀ e ∈ E, e.1 ∉ G.edgeSet) = (2 : ℝ)⁻¹ ^ E.card := by
  classical
  letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [gProb_eq_card_div]
  have h1 : Fintype.card {G : SimpleGraph (Fin n) // ∀ e ∈ E, e.1 ∉ G.edgeSet} =
      Fintype.card {f : Edge n → Bool // ∀ e ∈ E, f e = false} := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨G, hG⟩ => ⟨graphEquiv n G, fun e he =>
          (graphEquiv_apply_eq_false G e).mpr (hG e he)⟩
        invFun := fun ⟨f, hf⟩ => ⟨(graphEquiv n).symm f, fun e he =>
          (graphEquiv_apply_eq_false ((graphEquiv n).symm f) e).mp (by
            rw [(graphEquiv n).apply_symm_apply]; exact hf e he)⟩
        left_inv := fun ⟨G, _⟩ => Subtype.ext ((graphEquiv n).symm_apply_apply G)
        right_inv := fun ⟨f, _⟩ => Subtype.ext ((graphEquiv n).apply_symm_apply f) }
  have h2 : Fintype.card {f : Edge n → Bool // ∀ e ∈ E, f e = false} =
      Fintype.card ({e : Edge n // e ∉ E} → Bool) := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨f, _⟩ e => f e.1
        invFun := fun g => ⟨fun e => if he : e ∈ E then false else g ⟨e, he⟩,
          fun e he => by simp [he]⟩
        left_inv := fun ⟨f, hf⟩ => by
          apply Subtype.ext; funext e
          by_cases he : e ∈ E
          · simp [he, hf e he]
          · simp [he]
        right_inv := fun g => by
          funext ⟨e, he⟩; simp [he] }
  have htot : Fintype.card (SimpleGraph (Fin n)) = Fintype.card (Edge n → Bool) :=
    Fintype.card_congr (graphEquiv n)
  rw [h1, h2, htot, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]
  have hcard : Fintype.card {e : Edge n // e ∉ E} + E.card = Fintype.card (Edge n) := by
    have hsum := card_subtype_add_card_subtype_not (fun e : Edge n => e ∈ E)
    have hmem : Fintype.card {e : Edge n // e ∈ E} = E.card := Fintype.card_coe E
    rw [hmem, add_comm] at hsum
    exact hsum
  rw [← hcard, pow_add]
  push_cast
  have hpos : (2 : ℝ) ^ Fintype.card {e : Edge n // e ∉ E} ≠ 0 := by positivity
  rw [div_mul_eq_div_div, div_self hpos, one_div, ← inv_pow]

/-- Exact probability that every edge set in a pairwise-disjoint family contains at least one edge. -/
private lemma gProb_all_hasEdge {n : ℕ} {ι : Type*} [Fintype ι]
    (E : ι → Finset (Edge n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (E i) (E j)) :
    gProb (fun G => ∀ i, ∃ e ∈ E i, e.1 ∈ G.edgeSet) =
      ∏ i : ι, (1 - (2 : ℝ)⁻¹ ^ (E i).card) := by
  classical
  letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [gProb_eq_card_div]
  let U : Finset (Edge n) := Finset.univ.biUnion E
  have h1 : Fintype.card {G : SimpleGraph (Fin n) // ∀ i, ∃ e ∈ E i, e.1 ∈ G.edgeSet} =
      Fintype.card {f : Edge n → Bool // ∀ i, ∃ e ∈ E i, f e = true} := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨G, hG⟩ => ⟨graphEquiv n G, fun i => by
          obtain ⟨e, he, hmem⟩ := hG i
          exact ⟨e, he, (graphEquiv_apply_eq_true G e).mpr hmem⟩⟩
        invFun := fun ⟨f, hf⟩ => ⟨(graphEquiv n).symm f, fun i => by
          obtain ⟨e, he, hfe⟩ := hf i
          exact ⟨e, he, (graphEquiv_apply_eq_true ((graphEquiv n).symm f) e).mp (by
            rw [(graphEquiv n).apply_symm_apply]; exact hfe)⟩⟩
        left_inv := fun ⟨G, _⟩ => Subtype.ext ((graphEquiv n).symm_apply_apply G)
        right_inv := fun ⟨f, _⟩ => Subtype.ext ((graphEquiv n).apply_symm_apply f) }
  -- Equivalence splitting `Edge n → Bool` into complement of `U` and each `E i`
  have huniq : ∀ e ∈ U, ∃! i : ι, e ∈ E i := by
    intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj j i hne) hj hi
  let splitEquiv :
      {f : Edge n → Bool // ∀ i, ∃ e ∈ E i, f e = true} ≃
      ({e : Edge n // e ∉ U} → Bool) ×
        ((i : ι) → {g : {e : Edge n // e ∈ E i} → Bool // ∃ e, g e = true}) :=
    { toFun := fun ⟨f, hf⟩ =>
        (fun e => f e.1, fun i => ⟨fun e => f e.1, by
          obtain ⟨e, he, hfe⟩ := hf i; exact ⟨⟨e, he⟩, hfe⟩⟩)
      invFun := fun ⟨g₀, gs⟩ =>
        ⟨fun e => if he : e ∈ U then
            (gs (Classical.choose (huniq e he))).1
              ⟨e, (Classical.choose_spec (huniq e he)).1⟩
          else g₀ ⟨e, he⟩,
        fun i => by
          obtain ⟨⟨e, he⟩, hge⟩ := (gs i).2
          have heU : e ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩
          have hch : Classical.choose (huniq e heU) = i :=
            ((Classical.choose_spec (huniq e heU)).2 i he).symm
          refine ⟨e, he, ?_⟩
          simp only [heU, ↓reduceDIte]
          have happly : ∀ (j : ι) (hj : e ∈ E j), j = i → (gs j).1 ⟨e, hj⟩ = (gs i).1 ⟨e, he⟩ := by
            rintro j hj rfl; rfl
          rw [happly _ _ hch]
          exact hge⟩
      left_inv := fun ⟨f, _⟩ => by
        apply Subtype.ext; funext e
        by_cases he : e ∈ U <;> simp [he]
      right_inv := fun ⟨g₀, gs⟩ => by
        apply Prod.ext
        · funext ⟨e, he⟩; simp [he]
        · funext i
          apply Subtype.ext; funext ⟨e, he⟩
          have heU : e ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩
          have hch : Classical.choose (huniq e heU) = i :=
            ((Classical.choose_spec (huniq e heU)).2 i he).symm
          simp only [heU, ↓reduceDIte]
          have happly : ∀ (j : ι) (hj : e ∈ E j), j = i → (gs j).1 ⟨e, hj⟩ = (gs i).1 ⟨e, he⟩ := by
            rintro j hj rfl; rfl
          exact happly _ _ hch }
  have h2 := Fintype.card_congr splitEquiv
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_bool] at h2
  have hfac : ∀ i : ι,
      Fintype.card {g : {e : Edge n // e ∈ E i} → Bool // ∃ e, g e = true} =
        2 ^ (E i).card - 1 := by
    intro i
    have hcompl : Fintype.card {g : {e : Edge n // e ∈ E i} → Bool // ¬ ∃ e, g e = true} = 1 := by
      haveI : Unique {g : {e : Edge n // e ∈ E i} → Bool // ¬ ∃ e, g e = true} :=
        { default := ⟨fun _ => false, by simp⟩
          uniq := fun ⟨g, hg⟩ => by
            apply Subtype.ext; funext e
            cases hge : g e with
            | false => exact hge
            | true => exact (hg ⟨e, hge⟩).elim }
      exact Fintype.card_unique
    have hsum := card_subtype_add_card_subtype_not
      (fun g : {e : Edge n // e ∈ E i} → Bool => ∃ e, g e = true)
    have hEi : Fintype.card {e : Edge n // e ∈ E i} = (E i).card := Fintype.card_coe (E i)
    rw [hcompl, Fintype.card_fun, Fintype.card_bool, hEi] at hsum
    omega
  simp_rw [hfac] at h2
  have htot : Fintype.card (SimpleGraph (Fin n)) = 2 ^ Fintype.card (Edge n) := by
    rw [Fintype.card_congr (graphEquiv n), Fintype.card_fun, Fintype.card_bool]
  have hUcard : U.card = ∑ i : ι, (E i).card :=
    Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)
  have hcard : Fintype.card {e : Edge n // e ∉ U} + ∑ i : ι, (E i).card =
      Fintype.card (Edge n) := by
    have hsum := card_subtype_add_card_subtype_not (fun e : Edge n => e ∈ U)
    have hmem : Fintype.card {e : Edge n // e ∈ U} = U.card := Fintype.card_coe U
    rw [hmem, hUcard, add_comm] at hsum
    exact hsum
  have hpow_sum : (2 : ℕ) ^ ∑ i : ι, (E i).card = ∏ i : ι, 2 ^ (E i).card := by
    suffices ∀ s : Finset ι, (2 : ℕ) ^ ∑ i ∈ s, (E i).card = ∏ i ∈ s, 2 ^ (E i).card from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]
  rw [h1, h2, htot, ← hcard, pow_add, hpow_sum]
  push_cast
  have hpos : (2 : ℝ) ^ Fintype.card {e : Edge n // e ∉ U} ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hpos, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hge1 : 1 ≤ 2 ^ (E i).card := Nat.one_le_two_pow
  rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div,
      div_self (by positivity : (2 : ℝ) ^ (E i).card ≠ 0), one_div, ← inv_pow]

/-! ## Section 3: Cross edges between disjoint vertex sets -/

private noncomputable def crossEdges {n : ℕ} (A B : Finset (Fin n)) : Finset (Edge n) := by
  classical
  exact Finset.univ.filter (fun e : Edge n => ∃ u ∈ A, ∃ v ∈ B, e.1 = s(u, v))

private lemma card_crossEdges {n : ℕ} {A B : Finset (Fin n)} (hd : Disjoint A B) :
    (crossEdges A B).card = A.card * B.card := by
  classical
  symm
  rw [← Finset.card_product]
  refine Finset.card_bij (fun p hp =>
    ⟨s(p.1, p.2), by
      have hne : p.1 ≠ p.2 := fun heq =>
        Finset.disjoint_left.mp hd (Finset.mem_product.mp hp).1 (heq ▸ (Finset.mem_product.mp hp).2)
      simpa [Sym2.mk_isDiag_iff] using hne⟩) ?_ ?_ ?_
  · intro p hp
    simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hsym : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      exact Finset.disjoint_left.mp hd (Finset.mem_product.mp hp₁).1
        (h1 ▸ (Finset.mem_product.mp hp₂).2)
  · intro e he
    simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨u, hu, v, hv, rfl_e⟩ := he
    refine ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, Subtype.ext rfl_e.symm⟩

private lemma noEdge_crossEdges_iff {n : ℕ} (G : SimpleGraph (Fin n))
    {A B : Finset (Fin n)} (hd : Disjoint A B) :
    (∀ e ∈ crossEdges A B, e.1 ∉ G.edgeSet) ↔ (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) := by
  classical
  constructor
  · intro h u hu v hv hadj
    have hne : u ≠ v := G.ne_of_adj hadj
    have hmem : (⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using hne⟩ : Edge n) ∈ crossEdges A B := by
      simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, hu, v, hv, rfl⟩
    exact h _ hmem (by simpa [SimpleGraph.mem_edgeSet] using hadj)
  · intro h e he hmem
    simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨u, hu, v, hv, hval⟩ := he
    rw [hval, SimpleGraph.mem_edgeSet] at hmem
    exact h u hu v hv hmem

private lemma hasEdge_crossEdges_iff {n : ℕ} (G : SimpleGraph (Fin n))
    {A B : Finset (Fin n)} (hd : Disjoint A B) :
    (∃ e ∈ crossEdges A B, e.1 ∈ G.edgeSet) ↔ (∃ u ∈ A, ∃ v ∈ B, G.Adj u v) := by
  have h := not_congr (noEdge_crossEdges_iff G hd)
  push_neg at h
  exact h

private lemma disjoint_crossEdges_of_pairwise {n m : ℕ} (W : Fin m → Finset (Fin n))
    (hW : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    {i₁ j₁ i₂ j₂ : Fin m} (h1 : i₁ < j₁) (h2 : i₂ < j₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (crossEdges (W i₁) (W j₁)) (crossEdges (W i₂) (W j₂)) := by
  classical
  rw [Finset.disjoint_left]
  intro e he1 he2
  simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
  obtain ⟨u₁, hu₁, v₁, hv₁, hval1⟩ := he1
  obtain ⟨u₂, hu₂, v₂, hv₂, hval2⟩ := he2
  have hsym : s(u₁, v₁) = s(u₂, v₂) := hval1.symm.trans hval2
  rcases Sym2.eq_iff.mp hsym with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hi : i₁ = i₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (hW i₁ i₂ h) hu₁ (hu ▸ hu₂)
    have hj : j₁ = j₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (hW j₁ j₂ h) hv₁ (hv ▸ hv₂)
    exact hne (Prod.ext hi hj)
  · have hi : i₁ = j₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (hW i₁ j₂ h) hu₁ (hu ▸ hv₂)
    have hj : j₁ = i₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (hW j₁ i₂ h) hv₁ (hv ▸ hu₂)
    subst hi; subst hj
    exact lt_asymm h1 h2

/-! ## Section 4: `hadwiger` monotonicity helpers -/

private lemma hasCompleteMinor_le_hadwiger {n k : ℕ} {G : SimpleGraph (Fin n)}
    (h : HasCompleteMinor G k) : k ≤ hadwiger G := by
  unfold hadwiger
  exact le_csSup ⟨n, fun _ hm => minor_le hm⟩ h

private lemma hasCompleteMinor_mono {n k₁ k₂ : ℕ} {G : SimpleGraph (Fin n)}
    (hle : k₁ ≤ k₂) (h : HasCompleteMinor G k₂) : HasCompleteMinor G k₁ := by
  obtain ⟨bags, hconn, hpair⟩ := h
  refine ⟨fun i => bags (Fin.castLE hle i), fun i => hconn _, fun i j hij => ?_⟩
  apply hpair
  intro heq
  exact hij (Fin.castLE_injective hle heq)

private lemma hadwiger_mem_hasCompleteMinor {n : ℕ} (G : SimpleGraph (Fin n)) :
    HasCompleteMinor G (hadwiger G) := by
  unfold hadwiger
  have hne : {k | HasCompleteMinor G k}.Nonempty :=
    ⟨0, ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  have hbdd : BddAbove {k | HasCompleteMinor G k} := ⟨n, fun _ hm => minor_le hm⟩
  exact Nat.sSup_mem hne hbdd

private lemma hasCompleteMinor_of_le_hadwiger {n k : ℕ} {G : SimpleGraph (Fin n)}
    (h : k ≤ hadwiger G) : HasCompleteMinor G k :=
  hasCompleteMinor_mono h (hadwiger_mem_hasCompleteMinor G)

/-! ## Section 5: Lower tail (`hadwiger G < (1 - ε) a`) -/

private lemma not_connected_exists_cut {n : ℕ} (G : SimpleGraph (Fin n))
    {B : Finset (Fin n)} (hB : B.Nonempty)
    (hnc : ¬ (G.induce (B : Set (Fin n))).Connected) :
    ∃ S ∈ B.powerset, 1 ≤ S.card ∧ 2 * S.card ≤ B.card ∧
      ∀ u ∈ S, ∀ v ∈ B \ S, ¬ G.Adj u v := by
  classical
  obtain ⟨x₀, hx₀⟩ := hB
  let H := G.induce (B : Set (Fin n))
  let C : Finset (Fin n) := B.filter (fun y => ∃ hy : y ∈ B, H.Reachable ⟨x₀, hx₀⟩ ⟨y, hy⟩)
  have hCB : C ⊆ B := Finset.filter_subset _ _
  have hx₀C : x₀ ∈ C := Finset.mem_filter.mpr ⟨hx₀, hx₀, SimpleGraph.Reachable.refl _⟩
  have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x₀, hx₀C⟩
  have hnoedge : ∀ u ∈ C, ∀ v ∈ B \ C, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨huB, _, hreach⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvB, hvnotC⟩ := Finset.mem_sdiff.mp hv
    have hadjH : H.Adj ⟨u, huB⟩ ⟨v, hvB⟩ := hadj
    exact hvnotC (Finset.mem_filter.mpr ⟨hvB, hvB, hreach.trans hadjH.reachable⟩)
  have hBCpos : 1 ≤ (B \ C).card := by
    by_contra hlt
    have hempty : B \ C = ∅ := Finset.card_eq_zero.mp (by omega)
    have hBsub : B ⊆ C := Finset.sdiff_eq_empty_iff_subset.mp hempty
    apply hnc
    haveI : Nonempty {v : Fin n // v ∈ (B : Set (Fin n))} := ⟨⟨x₀, hx₀⟩⟩
    refine ⟨fun u v => ?_⟩
    have huC : u.1 ∈ C := hBsub u.2
    have hvC : v.1 ∈ C := hBsub v.2
    obtain ⟨_, _, hru⟩ := Finset.mem_filter.mp huC
    obtain ⟨_, _, hrv⟩ := Finset.mem_filter.mp hvC
    exact hru.symm.trans hrv
  have hsum : (B \ C).card + C.card = B.card := Finset.card_sdiff_add_card_eq_card hCB
  by_cases hle : 2 * C.card ≤ B.card
  · exact ⟨C, Finset.mem_powerset.mpr hCB, hCpos, hle, hnoedge⟩
  · refine ⟨B \ C, Finset.mem_powerset.mpr Finset.sdiff_subset, hBCpos, by omega, ?_⟩
    intro u hu v hv hadj
    have hvC : v ∈ C := by
      have hvB := (Finset.mem_sdiff.mp hv).1
      have hvnot := (Finset.mem_sdiff.mp hv).2
      by_contra hnotC
      exact hvnot (Finset.mem_sdiff.mpr ⟨hvB, hnotC⟩)
    exact hnoedge v hvC u hu hadj.symm

private lemma gProb_block_not_connected {n : ℕ} (B : Finset (Fin n)) (hB : 4 ≤ B.card) :
    gProb (fun G => ¬ (G.induce (B : Set (Fin n))).Connected) ≤
      ((B.card : ℝ) + 8) * (2 : ℝ)⁻¹ ^ (B.card - 1) := by
  classical
  let s := B.card
  let Cuts := B.powerset.filter (fun S => 1 ≤ S.card ∧ 2 * S.card ≤ s)
  have hsub : ∀ G : SimpleGraph (Fin n),
      ¬ (G.induce (B : Set (Fin n))).Connected →
      ∃ S ∈ Cuts, ∀ e ∈ crossEdges S (B \ S), e.1 ∉ G.edgeSet := by
    intro G hnc
    obtain ⟨S, hSp, hS1, hS2, hno⟩ := not_connected_exists_cut G (Finset.card_pos.mp (by omega)) hnc
    refine ⟨S, Finset.mem_filter.mpr ⟨hSp, hS1, hS2⟩, ?_⟩
    exact (noEdge_crossEdges_iff G Finset.disjoint_sdiff).mpr hno
  calc
    gProb (fun G => ¬ (G.induce (B : Set (Fin n))).Connected)
        ≤ gProb (fun G => ∃ S ∈ Cuts, ∀ e ∈ crossEdges S (B \ S), e.1 ∉ G.edgeSet) :=
      gProb_mono hsub
    _ ≤ ∑ S ∈ Cuts, gProb (fun G => ∀ e ∈ crossEdges S (B \ S), e.1 ∉ G.edgeSet) :=
      gProb_exists_le Cuts _
    _ = ∑ S ∈ Cuts, (2 : ℝ)⁻¹ ^ (S.card * (s - S.card)) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hSB : S ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hsdiff : (B \ S).card = s - S.card := by
        have := Finset.card_sdiff_add_card_eq_card hSB; omega
      rw [gProb_noEdge, card_crossEdges Finset.disjoint_sdiff, hsdiff]
    _ ≤ ((s : ℝ) + 8) * (2 : ℝ)⁻¹ ^ (s - 1) := by
      let C1 := Cuts.filter (fun S => S.card = 1)
      let C2 := Cuts.filter (fun S => S.card ≠ 1)
      rw [← Finset.sum_filter_add_sum_filter_not Cuts (fun S => S.card = 1)]
      have hC1 : ∑ S ∈ C1, (2 : ℝ)⁻¹ ^ (S.card * (s - S.card)) ≤
          (s : ℝ) * (2 : ℝ)⁻¹ ^ (s - 1) := by
        have h1 : ∀ S ∈ C1, (2 : ℝ)⁻¹ ^ (S.card * (s - S.card)) = (2 : ℝ)⁻¹ ^ (s - 1) := by
          intro S hS
          have hcard : S.card = 1 := (Finset.mem_filter.mp hS).2
          rw [hcard, one_mul]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsub1 : C1 ⊆ B.powersetCard 1 := by
          intro S hS
          exact Finset.mem_powersetCard.mpr
            ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1,
             (Finset.mem_filter.mp hS).2⟩
        have hle1 : C1.card ≤ (B.powersetCard 1).card := Finset.card_le_card hsub1
        rw [Finset.card_powersetCard, Nat.choose_one_right] at hle1
        exact_mod_cast hle1
      have hC2 : ∑ S ∈ C2, (2 : ℝ)⁻¹ ^ (S.card * (s - S.card)) ≤
          8 * (2 : ℝ)⁻¹ ^ (s - 1) := by
        have h2 : ∀ S ∈ C2, (2 : ℝ)⁻¹ ^ (S.card * (s - S.card)) ≤ (2 : ℝ)⁻¹ ^ (2 * (s - 2)) := by
          intro S hS
          have hCuts := (Finset.mem_filter.mp hS).1
          have hne1 : S.card ≠ 1 := (Finset.mem_filter.mp hS).2
          have hge1 : 1 ≤ S.card := (Finset.mem_filter.mp hCuts).2.1
          have hle2 : 2 * S.card ≤ s := (Finset.mem_filter.mp hCuts).2.2
          have hge2 : 2 ≤ S.card := by omega
          have hprod : 2 * (s - 2) ≤ S.card * (s - S.card) := by
            have hleS : S.card ≤ s := by omega
            have hle2s : 2 ≤ s := by omega
            have hge2_z : (2 : ℤ) ≤ S.card := by exact_mod_cast hge2
            have hle2_z : 2 * (S.card : ℤ) ≤ s := by exact_mod_cast hle2
            zify [hleS, hle2s]
            nlinarith
          exact pow_le_pow_of_le_one (by positivity) (by norm_num) hprod
        calc
          ∑ S ∈ C2, (2 : ℝ)⁻¹ ^ (S.card * (s - S.card))
              ≤ ∑ _S ∈ C2, (2 : ℝ)⁻¹ ^ (2 * (s - 2)) := Finset.sum_le_sum h2
          _ = (C2.card : ℝ) * (2 : ℝ)⁻¹ ^ (2 * (s - 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 ^ s : ℝ) * (2 : ℝ)⁻¹ ^ (2 * (s - 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hsub2 : C2 ⊆ B.powerset := fun S hS =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
            have hle2 : C2.card ≤ B.powerset.card := Finset.card_le_card hsub2
            rw [Finset.card_powerset] at hle2
            exact_mod_cast hle2
          _ = 8 * (2 : ℝ)⁻¹ ^ (s - 1) := by
            have h2pow : (2 : ℝ) ^ s = (2 : ℝ) ^ (s - 3) * (2 : ℝ) ^ 3 := by
              rw [← pow_add]; congr 1; omega
            have hinvpow : (2 : ℝ)⁻¹ ^ (2 * (s - 2)) = (2 : ℝ)⁻¹ ^ (s - 1) * (2 : ℝ)⁻¹ ^ (s - 3) := by
              rw [← pow_add]; congr 1; omega
            rw [h2pow, hinvpow]
            have hcancel : (2 : ℝ) ^ (s - 3) * (2 : ℝ)⁻¹ ^ (s - 3) = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
            calc
              (2 : ℝ) ^ (s - 3) * 2 ^ 3 * ((2 : ℝ)⁻¹ ^ (s - 1) * (2 : ℝ)⁻¹ ^ (s - 3))
                  = 2 ^ 3 * ((2 : ℝ) ^ (s - 3) * (2 : ℝ)⁻¹ ^ (s - 3)) * (2 : ℝ)⁻¹ ^ (s - 1) := by
                ring
              _ = 8 * (2 : ℝ)⁻¹ ^ (s - 1) := by rw [hcancel]; norm_num
      linarith

/-- Lower tail probability bound for fixed block size `s ≥ 4` and `m = n / s` blocks. -/
private lemma gProb_lower_tail_bound {n s : ℕ} (hs : 4 ≤ s) {δ : ℝ} (hδ : 0 < δ)
    (hm : 0 < n / s) :
    let m := n / s
    gProb (fun G : SimpleGraph (Fin n) => (hadwiger G : ℝ) < (1 - 2 * δ) * (m : ℝ)) ≤
      ((s : ℝ) + 8) / δ * (2 : ℝ)⁻¹ ^ (s - 1) +
        (m : ℝ) / δ * (2 : ℝ)⁻¹ ^ (s * s) := by
  classical
  intro m
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  -- Define `m` disjoint blocks of size `s` inside `Fin n`
  let B : Fin m → Finset (Fin n) := fun i =>
    Finset.univ.image (fun t : Fin s =>
      ⟨i.1 * s + t.1, by
        have h1 : (i.1 + 1) * s ≤ m * s := Nat.mul_le_mul_right s i.2
        have h2 : m * s ≤ n := Nat.div_mul_le_self n s
        nlinarith [t.2]⟩)
  have hB_card : ∀ i : Fin m, (B i).card = s := by
    intro i
    rw [Finset.card_image_of_injective]
    · exact Fintype.card_fin s
    · intro t₁ t₂ ht
      have hval : i.1 * s + t₁.1 = i.1 * s + t₂.1 := congrArg Fin.val ht
      exact Fin.ext (by omega)
  have hB_disj : ∀ i j : Fin m, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hvi
    obtain ⟨t₂, _, hval⟩ := Finset.mem_image.mp hvj
    have heq : j.1 * s + t₂.1 = i.1 * s + t₁.1 := congrArg Fin.val hval
    have hq1 : (j.1 * s + t₂.1) / s = j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < s),
          Nat.div_eq_of_lt t₂.2, zero_add]
    have hq2 : (i.1 * s + t₁.1) / s = i.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < s),
          Nat.div_eq_of_lt t₁.2, zero_add]
    exact hij (Fin.ext (by rw [← hq2, ← heq, hq1]))
  let Pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 < p.2)
  let E1 : Fin m → SimpleGraph (Fin n) → Prop :=
    fun i G => ¬ (G.induce (B i : Set (Fin n))).Connected
  let E2 : Fin m × Fin m → SimpleGraph (Fin n) → Prop :=
    fun p G => ∀ u ∈ B p.1, ∀ v ∈ B p.2, ¬ G.Adj u v
  let Bad1 : SimpleGraph (Fin n) → Prop :=
    fun G => δ * (m : ℝ) ≤ (((Finset.univ : Finset (Fin m)).filter (fun i => E1 i G)).card : ℝ)
  let Bad2 : SimpleGraph (Fin n) → Prop :=
    fun G => δ * (m : ℝ) ≤ ((Pairs.filter (fun p => E2 p G)).card : ℝ)
  have himp : ∀ G : SimpleGraph (Fin n),
      (hadwiger G : ℝ) < (1 - 2 * δ) * (m : ℝ) → Bad1 G ∨ Bad2 G := by
    intro G hlt
    by_contra hnot
    push_neg at hnot
    obtain ⟨h1, h2⟩ := hnot
    let B1set := (Finset.univ : Finset (Fin m)).filter (fun i => E1 i G)
    let B2set := (Pairs.filter (fun p => E2 p G)).image Prod.fst
    let Good := (Finset.univ : Finset (Fin m)) \ (B1set ∪ B2set)
    have hGood_minor : HasCompleteMinor G Good.card := by
      let e := Good.equivFin.symm
      refine ⟨fun k => B (e k).1, ?_, ?_⟩
      · intro k
        have hmem := (e k).2
        have hnot1 : (e k).1 ∉ B1set := fun h =>
          (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_left _ h)
        by_contra hnc
        exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩)
      · intro k₁ k₂ hne
        have hij : (e k₁).1 ≠ (e k₂).1 := fun h => hne (e.injective (Subtype.ext h))
        refine ⟨hB_disj _ _ hij, ?_⟩
        rcases lt_or_gt_of_ne hij with hlt' | hgt'
        · have hnot2 : (e k₁).1 ∉ B2set := fun h =>
            (Finset.mem_sdiff.mp (e k₁).2).2 (Finset.mem_union_right _ h)
          by_contra hno
          push_neg at hno
          apply hnot2
          exact Finset.mem_image.mpr ⟨((e k₁).1, (e k₂).1),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, hno⟩, rfl⟩
        · have hnot2 : (e k₂).1 ∉ B2set := fun h =>
            (Finset.mem_sdiff.mp (e k₂).2).2 (Finset.mem_union_right _ h)
          by_contra hno
          push_neg at hno
          apply hnot2
          exact Finset.mem_image.mpr ⟨((e k₂).1, (e k₁).1),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt'⟩,
              fun u hu v hv hadj => hno v hv u hu hadj.symm⟩, rfl⟩
    have hle_hadw : Good.card ≤ hadwiger G := hasCompleteMinor_le_hadwiger hGood_minor
    have hcard_union : (B1set ∪ B2set).card ≤ B1set.card + B2set.card := Finset.card_union_le _ _
    have hB2_le : B2set.card ≤ (Pairs.filter (fun p => E2 p G)).card := Finset.card_image_le
    have hGood_ge : (m : ℝ) - (B1set.card : ℝ) - ((Pairs.filter (fun p => E2 p G)).card : ℝ) ≤
        (Good.card : ℝ) := by
      have h1' : (B1set ∪ B2set).card + Good.card = m := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
      have hle_nat : (B1set ∪ B2set).card ≤ B1set.card + (Pairs.filter (fun p => E2 p G)).card :=
        hcard_union.trans (Nat.add_le_add_left hB2_le _)
      have : (m : ℝ) = ((B1set ∪ B2set).card : ℝ) + (Good.card : ℝ) := by exact_mod_cast h1'.symm
      have : ((B1set ∪ B2set).card : ℝ) ≤
          (B1set.card : ℝ) + ((Pairs.filter (fun p => E2 p G)).card : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    have hhadw_ge : (Good.card : ℝ) ≤ (hadwiger G : ℝ) := by exact_mod_cast hle_hadw
    dsimp only [Bad1, Bad2] at h1 h2
    linarith
  have hBad1 : gProb Bad1 ≤ ((s : ℝ) + 8) / δ * (2 : ℝ)⁻¹ ^ (s - 1) := by
    have hmk := gProb_markov (Finset.univ : Finset (Fin m)) E1 (mul_pos hδ hm_pos)
    have hsum : ∑ i : Fin m, gProb (E1 i) ≤ (m : ℝ) * (((s : ℝ) + 8) * (2 : ℝ)⁻¹ ^ (s - 1)) := by
      calc
        ∑ i : Fin m, gProb (E1 i)
            ≤ ∑ _i : Fin m, (((s : ℝ) + 8) * (2 : ℝ)⁻¹ ^ (s - 1)) := by
          apply Finset.sum_le_sum
          intro i _
          have h := gProb_block_not_connected (B i) (by rw [hB_card i]; exact hs)
          rwa [hB_card i] at h
        _ = (m : ℝ) * (((s : ℝ) + 8) * (2 : ℝ)⁻¹ ^ (s - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      gProb Bad1 ≤ (∑ i : Fin m, gProb (E1 i)) / (δ * (m : ℝ)) := hmk
      _ ≤ (m : ℝ) * (((s : ℝ) + 8) * (2 : ℝ)⁻¹ ^ (s - 1)) / (δ * (m : ℝ)) :=
        div_le_div_of_nonneg_right hsum (mul_pos hδ hm_pos).le
      _ = ((s : ℝ) + 8) / δ * (2 : ℝ)⁻¹ ^ (s - 1) := by
        rw [mul_comm δ (m : ℝ), mul_div_mul_left _ _ hm_pos.ne', mul_div_right_comm]
  have hBad2 : gProb Bad2 ≤ (m : ℝ) / δ * (2 : ℝ)⁻¹ ^ (s * s) := by
    have hmk := gProb_markov Pairs E2 (mul_pos hδ hm_pos)
    have hsum : ∑ p ∈ Pairs, gProb (E2 p) ≤ (m : ℝ) * (m : ℝ) * (2 : ℝ)⁻¹ ^ (s * s) := by
      have hterm : ∀ p ∈ Pairs, gProb (E2 p) = (2 : ℝ)⁻¹ ^ (s * s) := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hd := hB_disj p.1 p.2 (ne_of_lt hlt)
        have hiff : gProb (E2 p) = gProb (fun G => ∀ e ∈ crossEdges (B p.1) (B p.2), e.1 ∉ G.edgeSet) := by
          apply le_antisymm
          · exact gProb_mono (fun G h => (noEdge_crossEdges_iff G hd).mpr h)
          · exact gProb_mono (fun G h => (noEdge_crossEdges_iff G hd).mp h)
        rw [hiff, gProb_noEdge, card_crossEdges hd, hB_card p.1, hB_card p.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hle : Pairs.card ≤ m * m := by
        calc
          Pairs.card ≤ (Finset.univ : Finset (Fin m × Fin m)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = m * m := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact_mod_cast hle
    calc
      gProb Bad2 ≤ (∑ p ∈ Pairs, gProb (E2 p)) / (δ * (m : ℝ)) := hmk
      _ ≤ (m : ℝ) * (m : ℝ) * (2 : ℝ)⁻¹ ^ (s * s) / (δ * (m : ℝ)) :=
        div_le_div_of_nonneg_right hsum (mul_pos hδ hm_pos).le
      _ = (m : ℝ) / δ * (2 : ℝ)⁻¹ ^ (s * s) := by
        rw [mul_assoc, mul_comm δ (m : ℝ), mul_div_mul_left _ _ hm_pos.ne', mul_div_right_comm]
  exact (gProb_mono himp).trans ((gProb_or_le Bad1 Bad2).trans (add_le_add hBad1 hBad2))

/-! ## Section 6: Upper tail (`hadwiger G > (1 + ε) a`) -/

private lemma gProb_upper_tail_bound {n h L m : ℕ}
    (hSmall : ∀ bags : Fin h → Finset (Fin n),
      (∀ i j, i ≠ j → Disjoint (bags i) (bags j)) →
      m ≤ ((Finset.univ : Finset (Fin h)).filter (fun i => (bags i).card ≤ L)).card) :
    gProb (fun G : SimpleGraph (Fin n) => h ≤ hadwiger G) ≤
      ((m + 1 : ℝ) ^ n) * Real.exp (- ((m * (m - 1) / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (L * L)) := by
  classical
  let Col := Fin n → Option (Fin m)
  let Pairs := {p : Fin m × Fin m // p.1 < p.2}
  let bagOf : Col → Fin m → Finset (Fin n) :=
    fun c j => Finset.univ.filter (fun v => c v = some j)
  let Valid : Col → Prop := fun c => ∀ j : Fin m, (bagOf c j).card ≤ L
  let Ev : Col → SimpleGraph (Fin n) → Prop := fun c G =>
    Valid c ∧ ∀ p : Pairs, ∃ e ∈ crossEdges (bagOf c p.1.1) (bagOf c p.1.2), e.1 ∈ G.edgeSet
  have hdisj_bag : ∀ (c : Col) (i j : Fin m), i ≠ j → Disjoint (bagOf c i) (bagOf c j) := by
    intro c i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hi : c v = some i := (Finset.mem_filter.mp hvi).2
    have hj : c v = some j := (Finset.mem_filter.mp hvj).2
    exact hij (Option.some.inj (hi.symm.trans hj))
  have himp : ∀ G : SimpleGraph (Fin n), h ≤ hadwiger G → ∃ c ∈ (Finset.univ : Finset Col), Ev c G := by
    intro G hle
    obtain ⟨bags, _, hpair⟩ := hasCompleteMinor_of_le_hadwiger hle
    have hdisj_bags : ∀ i j, i ≠ j → Disjoint (bags i) (bags j) := fun i j hij => (hpair i j hij).1
    let Small := (Finset.univ : Finset (Fin h)).filter (fun i => (bags i).card ≤ L)
    have hm_le : m ≤ Small.card := hSmall bags hdisj_bags
    let idx : Fin m → Fin h := fun j => (Small.equivFin.symm (Fin.castLE hm_le j)).1
    have hidx_inj : Function.Injective idx := by
      intro j₁ j₂ heq
      have h1 : Small.equivFin.symm (Fin.castLE hm_le j₁) = Small.equivFin.symm (Fin.castLE hm_le j₂) :=
        Subtype.ext heq
      exact Fin.castLE_injective hm_le (Small.equivFin.symm.injective h1)
    have hidx_small : ∀ j : Fin m, (bags (idx j)).card ≤ L := fun j =>
      (Finset.mem_filter.mp (Small.equivFin.symm (Fin.castLE hm_le j)).2).2
    let c : Col := fun v =>
      if hex : ∃ j : Fin m, v ∈ bags (idx j) then some (Classical.choose hex) else none
    have hbag_eq : ∀ j : Fin m, bagOf c j = bags (idx j) := by
      intro j
      ext v
      simp only [bagOf, Finset.mem_filter, Finset.mem_univ, true_and, c]
      constructor
      · intro hcv
        by_cases hex : ∃ j' : Fin m, v ∈ bags (idx j')
        · rw [dif_pos hex] at hcv
          have hj := Option.some.inj hcv
          rw [← hj]
          exact Classical.choose_spec hex
        · rw [dif_neg hex] at hcv
          cases hcv
      · intro hv
        have hex : ∃ j' : Fin m, v ∈ bags (idx j') := ⟨j, hv⟩
        rw [dif_pos hex]
        congr 1
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj_bags _ _ (fun heq => hne (hidx_inj heq)))
          (Classical.choose_spec hex) hv
    refine ⟨c, Finset.mem_univ c, fun j => by rw [hbag_eq j]; exact hidx_small j, ?_⟩
    intro ⟨⟨j₁, j₂⟩, hlt⟩
    have hne : j₁ ≠ j₂ := ne_of_lt hlt
    rw [hbag_eq j₁, hbag_eq j₂,
        hasEdge_crossEdges_iff G (hdisj_bags _ _ (fun heq => hne (hidx_inj heq)))]
    exact (hpair _ _ (fun heq => hne (hidx_inj heq))).2
  have hcard_pairs : Fintype.card Pairs = m * (m - 1) / 2 := by
    have h1 : Fintype.card Pairs = ((Finset.univ : Finset (Fin m)).offDiag.filter (fun p => p.1 < p.2)).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
      exact ⟨fun h => ⟨ne_of_lt h, h⟩, fun h => h.2⟩
    have h2 : Fintype.card Pairs * 2 = m * (m - 1) := by
      have htot : (Finset.univ : Finset (Fin m)).offDiag.card = m * m - m := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      have hpart :
          ((Finset.univ : Finset (Fin m)).offDiag.filter (fun p => p.1 < p.2)).card +
          ((Finset.univ : Finset (Fin m)).offDiag.filter (fun p => ¬ p.1 < p.2)).card =
          (Finset.univ : Finset (Fin m)).offDiag.card :=
        card_filter_add_card_filter_not' _ _
      have hbij :
          ((Finset.univ : Finset (Fin m)).offDiag.filter (fun p => p.1 < p.2)).card =
          ((Finset.univ : Finset (Fin m)).offDiag.filter (fun p => ¬ p.1 < p.2)).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1.symm, not_lt.mpr (le_of_lt hp.2)⟩
        · intro p₁ _ p₂ _ heq
          exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
          have hgt : p.2 < p.1 := lt_of_le_of_ne (not_lt.mp hp.2) hp.1.symm
          exact ⟨(p.2, p.1), by
            simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
            exact ⟨hp.1.symm, hgt⟩, rfl⟩
      have hmul : m * m - m = m * (m - 1) := by
        cases m with
        | zero => simp
        | succ k => simp [Nat.mul_succ]
      omega
    omega
  have hterm : ∀ c : Col, gProb (Ev c) ≤
      Real.exp (- ((m * (m - 1) / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (L * L)) := by
    intro c
    by_cases hval : Valid c
    · have hle1 : gProb (Ev c) ≤
          gProb (fun G => ∀ p : Pairs,
            ∃ e ∈ crossEdges (bagOf c p.1.1) (bagOf c p.1.2), e.1 ∈ G.edgeSet) :=
        gProb_mono (fun G h => h.2)
      have hdisj_E : ∀ p₁ p₂ : Pairs, p₁ ≠ p₂ →
          Disjoint (crossEdges (bagOf c p₁.1.1) (bagOf c p₁.1.2))
            (crossEdges (bagOf c p₂.1.1) (bagOf c p₂.1.2)) := fun p₁ p₂ hne =>
        disjoint_crossEdges_of_pairwise (bagOf c) (hdisj_bag c) p₁.2 p₂.2
          (fun h => hne (Subtype.ext h))
      rw [gProb_all_hasEdge _ hdisj_E] at hle1
      have hprod : ∏ p : Pairs,
            (1 - (2 : ℝ)⁻¹ ^ (crossEdges (bagOf c p.1.1) (bagOf c p.1.2)).card) ≤
          ∏ _p : Pairs, Real.exp (- (2 : ℝ)⁻¹ ^ (L * L)) := by
        apply Finset.prod_le_prod
        · intro p _
          have h1 : (2 : ℝ)⁻¹ ^ (crossEdges (bagOf c p.1.1) (bagOf c p.1.2)).card ≤ 1 :=
            pow_le_one₀ (by positivity) (by norm_num)
          linarith
        · intro p _
          have hcd : (crossEdges (bagOf c p.1.1) (bagOf c p.1.2)).card =
              (bagOf c p.1.1).card * (bagOf c p.1.2).card :=
            card_crossEdges (hdisj_bag c p.1.1 p.1.2 (ne_of_lt p.2))
          have hL : (bagOf c p.1.1).card * (bagOf c p.1.2).card ≤ L * L :=
            Nat.mul_le_mul (hval p.1.1) (hval p.1.2)
          have hpow : (2 : ℝ)⁻¹ ^ (L * L) ≤
              (2 : ℝ)⁻¹ ^ (crossEdges (bagOf c p.1.1) (bagOf c p.1.2)).card := by
            rw [hcd]
            exact pow_le_pow_of_le_one (by positivity) (by norm_num) hL
          calc
            1 - (2 : ℝ)⁻¹ ^ (crossEdges (bagOf c p.1.1) (bagOf c p.1.2)).card
                ≤ 1 - (2 : ℝ)⁻¹ ^ (L * L) := by linarith
            _ ≤ Real.exp (- (2 : ℝ)⁻¹ ^ (L * L)) := by
              have := Real.add_one_le_exp (- (2 : ℝ)⁻¹ ^ (L * L))
              linarith
      calc
        gProb (Ev c) ≤ ∏ _p : Pairs, Real.exp (- (2 : ℝ)⁻¹ ^ (L * L)) := hle1.trans hprod
        _ = Real.exp (- ((m * (m - 1) / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (L * L)) := by
          rw [Finset.prod_const, Finset.card_univ, hcard_pairs, ← Real.exp_nat_mul]
          congr 1; ring
    · have hzero : gProb (Ev c) = 0 := by
        letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
        unfold gProb gCount
        haveI : IsEmpty {G : SimpleGraph (Fin n) // Ev c G} := ⟨fun ⟨_, h⟩ => hval h.1⟩
        simp [Fintype.card_eq_zero]
      rw [hzero]
      positivity
  calc
    gProb (fun G => h ≤ hadwiger G)
        ≤ gProb (fun G => ∃ c ∈ (Finset.univ : Finset Col), Ev c G) := gProb_mono himp
    _ ≤ ∑ c : Col, gProb (Ev c) := gProb_exists_le Finset.univ Ev
    _ ≤ ∑ _c : Col, Real.exp (- ((m * (m - 1) / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (L * L)) :=
      Finset.sum_le_sum (fun c _ => hterm c)
    _ = ((m + 1 : ℝ) ^ n) * Real.exp (- ((m * (m - 1) / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (L * L)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_option,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl

/-! ## Section 7: Asymptotic convergence for `0 < ε ≤ 1/2` -/

private lemma r_tendsto_atTop :
    Tendsto (fun n : ℕ => Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogb : Tendsto (fun n : ℕ => Real.logb 2 (max 3 (n : ℝ))) atTop atTop := by
    have hdiv : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.log 2) atTop atTop :=
      Tendsto.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hlog
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [max_eq_right h3, Real.logb]
  exact Filter.tendsto_atTop.mpr fun b => by
    filter_upwards [Filter.tendsto_atTop.mp hlogb (max b 0 ^ 2)] with n hn
    have hnn : 0 ≤ max b 0 := le_max_right b 0
    exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hn)

private lemma r_le_rpow_const {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop,
      Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) ≤
        Real.sqrt (1 / ((2 * α) * Real.log 2)) * (n : ℝ) ^ α := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [max_eq_right h3, Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1 : Real.log (n : ℝ) / Real.log 2 ≤ (1 / ((2 * α) * Real.log 2)) * (n : ℝ) ^ (2 * α) := by
    have hle := log_le_rpow_div hn_pos (show 0 < 2 * α by positivity)
    calc
      Real.log (n : ℝ) / Real.log 2 ≤ ((n : ℝ) ^ (2 * α) / (2 * α)) / Real.log 2 :=
        div_le_div_of_nonneg_right hle hlog2.le
      _ = (1 / ((2 * α) * Real.log 2)) * (n : ℝ) ^ (2 * α) := by ring
  have hsq : Real.sqrt ((n : ℝ) ^ (2 * α)) = (n : ℝ) ^ α := by
    rw [show (n : ℝ) ^ (2 * α) = ((n : ℝ) ^ α) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring]
    exact Real.sqrt_sq (Real.rpow_nonneg hn_pos.le α)
  calc
    Real.sqrt (Real.log (n : ℝ) / Real.log 2)
        ≤ Real.sqrt ((1 / ((2 * α) * Real.log 2)) * (n : ℝ) ^ (2 * α)) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (1 / ((2 * α) * Real.log 2)) * Real.sqrt ((n : ℝ) ^ (2 * α)) :=
      Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (1 / ((2 * α) * Real.log 2)) * (n : ℝ) ^ α := by rw [hsq]

private noncomputable def rfn (n : ℕ) : ℝ :=
  Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))

private noncomputable def afn (n : ℕ) : ℝ :=
  (n : ℝ) / rfn n

private lemma rfn_pos (n : ℕ) : 0 < rfn n :=
  Real.sqrt_pos_of_pos (Real.logb_pos (by norm_num : (1 : ℝ) < 2)
    (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (le_max_left _ _)))

private lemma rfn_sq {n : ℕ} (hn3 : 3 ≤ n) : (rfn n) ^ 2 = Real.logb 2 (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  dsimp only [rfn]
  rw [max_eq_right h3, Real.sq_sqrt (Real.logb_nonneg (by norm_num) (by linarith))]

private lemma a_tendsto_atTop : Tendsto afn atTop atTop := by
  have h1 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (1 / Real.log 2) ≤ afn n := by
    filter_upwards [r_le_rpow_const (show (0 : ℝ) < 1 / 2 by norm_num),
                    eventually_ge_atTop 1] with n hrle hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hsq : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hCpos : 0 < Real.sqrt (1 / Real.log 2) := Real.sqrt_pos_of_pos (by positivity)
    rw [div_le_iff₀ hCpos]
    have hrf : rfn n ≤ Real.sqrt (1 / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      simpa [rfn, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hrle
    dsimp only [afn]
    calc
      (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne', hsq]
      _ ≤ ((n : ℝ) / rfn n) * Real.sqrt (1 / Real.log 2) := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _), div_mul_eq_mul_div,
            div_mul_eq_mul_div, le_div_iff₀ (rfn_pos n)]
        nlinarith [hrf, hn_pos]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine tendsto_atTop_mono' atTop h1 ?_
  exact Tendsto.atTop_div_const (Real.sqrt_pos_of_pos (by positivity))
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)

private lemma lower_tail_T1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {n s : ℕ}
    (hr : 8 ≤ rfn n) (hs_ge : (1 + ε / 4) * rfn n ≤ (s : ℝ))
    (hs_le_r : (s : ℝ) ≤ (1 + ε / 3) * rfn n) (hs4 : 4 ≤ s) :
    (rfn n + 1) * (((s : ℝ) + 8) / (ε / 6) * (2 : ℝ)⁻¹ ^ (s - 1)) ≤
      ((1 / (Real.log 2) ^ 3) * (6 / ε) * 240) / rfn n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hs_ge_r : rfn n ≤ (s : ℝ) := by nlinarith [rfn_pos n]
  have hs_le_2r : (s : ℝ) ≤ 2 * rfn n := by nlinarith [rfn_pos n]
  have hpow_le : (2 : ℝ)⁻¹ ^ (s - 1) ≤ 12 / ((rfn n) ^ 3 * (Real.log 2) ^ 3) := by
    have hs1_eq : (2 : ℝ)⁻¹ ^ (s - 1) = 2 * (2 : ℝ)⁻¹ ^ s := by
      have hsub : s = (s - 1) + 1 := by omega
      conv_rhs => rw [hsub, pow_succ]
      ring
    rw [hs1_eq]
    have h2s : (rfn n * Real.log 2) ^ 3 / 6 ≤ (2 : ℝ) ^ s := by
      have h3f : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      have hexp : ((s : ℝ) * Real.log 2) ^ 3 / 6 ≤ Real.exp ((s : ℝ) * Real.log 2) := by
        rw [← h3f]
        exact pow_div_factorial_le_exp (show 0 ≤ (s : ℝ) * Real.log 2 by positivity) 3
      have h2eq : Real.exp ((s : ℝ) * Real.log 2) = (2 : ℝ) ^ s := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      rw [← h2eq]
      have hmono3 : (rfn n * Real.log 2) ^ 3 ≤ ((s : ℝ) * Real.log 2) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg (rfn_pos n).le hlog2.le) (by nlinarith) 3
      linarith
    rw [inv_pow, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by positivity) (mul_pos (pow_pos (rfn_pos n) 3) (pow_pos hlog2 3))]
    have h3 : (rfn n * Real.log 2) ^ 3 = (rfn n) ^ 3 * (Real.log 2) ^ 3 := mul_pow _ _ _
    nlinarith
  have hnum : (rfn n + 1) * ((s : ℝ) + 8) ≤ 20 * (rfn n) ^ 2 := by
    have : rfn n + 1 ≤ 2 * rfn n := by linarith
    have : (s : ℝ) + 8 ≤ 10 * rfn n := by linarith
    nlinarith
  have hdiv_eq : ((s : ℝ) + 8) / (ε / 6) = (6 / ε) * ((s : ℝ) + 8) := by ring
  rw [hdiv_eq]
  calc
    (rfn n + 1) * ((6 / ε) * ((s : ℝ) + 8) * (2 : ℝ)⁻¹ ^ (s - 1))
        = (6 / ε) * ((rfn n + 1) * ((s : ℝ) + 8)) * (2 : ℝ)⁻¹ ^ (s - 1) := by ring
    _ ≤ (6 / ε) * (20 * (rfn n) ^ 2) * (12 / ((rfn n) ^ 3 * (Real.log 2) ^ 3)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hnum (by positivity)
      · exact hpow_le
      · positivity
      · exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = (1 / (Real.log 2) ^ 3) * (6 / ε) * 240 / rfn n := by
      have hrne : rfn n ≠ 0 := (rfn_pos n).ne'
      have hlne : Real.log 2 ≠ 0 := hlog2.ne'
      field_simp [hrne, hlne, hε0.ne']
      try ring

private lemma lower_tail_T2 {ε : ℝ} (hε0 : 0 < ε) {n s m : ℕ}
    (hn3 : 3 ≤ n)
    (hr_pow : rfn n ≤ Real.sqrt (1 / ((2 * (ε / 8)) * Real.log 2)) * (n : ℝ) ^ (ε / 8))
    (hs_ge : (1 + ε / 4) * rfn n ≤ (s : ℝ))
    (hm_le_n : (m : ℝ) ≤ (n : ℝ)) :
    (rfn n + 1) * ((m : ℝ) / (ε / 6) * (2 : ℝ)⁻¹ ^ (s * s)) ≤
      ((6 / ε) * (Real.sqrt (1 / ((ε / 4) * Real.log 2)) + 1)) * (n : ℝ) ^ (-(3 * ε / 8)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hr_sq : (rfn n) ^ 2 = Real.logb 2 (n : ℝ) := rfn_sq hn3
  have hs2_ge : (1 + ε / 2) * Real.logb 2 (n : ℝ) ≤ ((s * s : ℕ) : ℝ) := by
    rw [Nat.cast_mul, ← hr_sq]
    have h1 : (1 + ε / 4) ^ 2 ≥ 1 + ε / 2 := by nlinarith
    have h2 : ((1 + ε / 4) * rfn n) ^ 2 ≤ (s : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (rfn_pos n).le) hs_ge 2
    have h3 : (1 + ε / 2) * (rfn n) ^ 2 ≤ (1 + ε / 4) ^ 2 * (rfn n) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    nlinarith [sq_nonneg (rfn n)]
  have hpow2 : (2 : ℝ)⁻¹ ^ (s * s) ≤ (n : ℝ) ^ (-(1 + ε / 2)) := by
    rw [← rpow_two_neg_eq_inv_pow]
    have h2log : (2 : ℝ) ^ (-(1 + ε / 2) * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ (-(1 + ε / 2)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    rw [← h2log]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 8) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hr1_le : rfn n + 1 ≤
      (Real.sqrt (1 / ((ε / 4) * Real.log 2)) + 1) * (n : ℝ) ^ (ε / 8) := by
    have h2eq : (2 : ℝ) * (ε / 8) = ε / 4 := by ring
    rw [h2eq] at hr_pow
    nlinarith
  have hprod_pow : (n : ℝ) ^ (ε / 8) * (n : ℝ) * (n : ℝ) ^ (-(1 + ε / 2)) =
      (n : ℝ) ^ (-(3 * ε / 8)) := by
    have h1 : (n : ℝ) ^ (ε / 8) * (n : ℝ) = (n : ℝ) ^ (ε / 8 + 1) := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    rw [h1, ← Real.rpow_add hn_pos]
    congr 1; ring
  have hdiv_eq : (m : ℝ) / (ε / 6) = (6 / ε) * (m : ℝ) := by ring
  rw [hdiv_eq]
  calc
    (rfn n + 1) * ((6 / ε) * (m : ℝ) * (2 : ℝ)⁻¹ ^ (s * s))
        ≤ ((Real.sqrt (1 / ((ε / 4) * Real.log 2)) + 1) * (n : ℝ) ^ (ε / 8)) *
            ((6 / ε) * (n : ℝ) * (n : ℝ) ^ (-(1 + ε / 2))) := by
      apply mul_le_mul hr1_le
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hm_le_n (by positivity))
          hpow2 (by positivity) (by positivity)
      · positivity
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le _)
    _ = (6 / ε) * (Real.sqrt (1 / ((ε / 4) * Real.log 2)) + 1) *
          ((n : ℝ) ^ (ε / 8) * (n : ℝ) * (n : ℝ) ^ (-(1 + ε / 2))) := by ring
    _ = (6 / ε) * (Real.sqrt (1 / ((ε / 4) * Real.log 2)) + 1) * (n : ℝ) ^ (-(3 * ε / 8)) := by
      rw [hprod_pow]

private lemma lower_tail_pointwise {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {n : ℕ}
    (hn3 : 3 ≤ n) (hr_big : max 8 (12 / ε) ≤ rfn n) (ha_big : max 12 (6 / ε) ≤ afn n)
    (hr_pow : rfn n ≤ Real.sqrt (1 / ((2 * (ε / 8)) * Real.log 2)) * (n : ℝ) ^ (ε / 8)) :
    (rfn n + 1) * gProb (fun G : SimpleGraph (Fin n) => (hadwiger G : ℝ) / afn n < 1 - ε) ≤
      ((1 / (Real.log 2) ^ 3) * (6 / ε) * 240) / rfn n +
        ((6 / ε) * (Real.sqrt (1 / ((ε / 4) * Real.log 2)) + 1)) * (n : ℝ) ^ (-(3 * ε / 8)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr : 8 ≤ rfn n := (le_max_left _ _).trans hr_big
  have hr_eps : 12 / ε ≤ rfn n := (le_max_right _ _).trans hr_big
  have ha_eps : 6 / ε ≤ afn n := (le_max_right _ _).trans ha_big
  have ha_pos : 0 < afn n := by linarith [show 0 < 6 / ε by positivity]
  let s : ℕ := ⌈(1 + ε / 4) * rfn n⌉₊
  have hs_ge : (1 + ε / 4) * rfn n ≤ (s : ℝ) := Nat.le_ceil _
  have hs_lt : (s : ℝ) < (1 + ε / 4) * rfn n + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) (rfn_pos n).le)
  have hs_le_r : (s : ℝ) ≤ (1 + ε / 3) * rfn n := by
    have : 1 ≤ (ε / 12) * rfn n := by
      have := (div_le_iff₀ hε0).mp hr_eps
      linarith
    linarith
  have hs4 : 4 ≤ s := by
    have : (4 : ℝ) ≤ (s : ℝ) := by nlinarith
    exact_mod_cast this
  let m : ℕ := n / s
  have hm_ge : (n : ℝ) / (s : ℝ) - 1 ≤ (m : ℝ) := by
    have hlt : (n : ℝ) / (s : ℝ) < (m : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < s)]
      have hnat : n < (n / s + 1) * s := by
        have hdm := Nat.div_add_mod n s
        have hml := Nat.mod_lt n (by omega : 0 < s)
        nlinarith
      exact_mod_cast hnat
    linarith
  have hm_ge_a : afn n / (1 + ε / 3) - 1 ≤ (m : ℝ) := by
    have h1 : afn n / (1 + ε / 3) ≤ (n : ℝ) / (s : ℝ) := by
      dsimp only [afn]
      rw [div_div]
      exact div_le_div_of_nonneg_left hn_pos.le (by positivity) (by rw [mul_comm]; exact hs_le_r)
    linarith
  have hm_pos_nat : 0 < m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by
      have ha12 : 12 ≤ afn n := (le_max_left _ _).trans ha_big
      have : 6 ≤ afn n / (1 + ε / 3) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
  have hcut : (1 - ε) * afn n ≤ (1 - 2 * (ε / 6)) * (m : ℝ) := by
    have h1 : (1 - ε / 3) * (afn n / (1 + ε / 3)) ≥ (1 - 2 * ε / 3) * afn n := by
      rw [ge_iff_le, mul_div_assoc', le_div_iff₀ (by positivity)]
      have hsq : (1 - 2 * ε / 3) * (1 + ε / 3) ≤ 1 - ε / 3 := by nlinarith
      nlinarith
    have h2 : (1 - ε / 3) * 1 ≤ (ε / 3) * afn n := by
      have := (div_le_iff₀ hε0).mp ha_eps
      nlinarith
    have h3 : (1 - 2 * (ε / 6)) * (m : ℝ) ≥ (1 - ε / 3) * (afn n / (1 + ε / 3) - 1) := by
      nlinarith
    linarith
  have hprob_le :
      gProb (fun G : SimpleGraph (Fin n) => (hadwiger G : ℝ) / afn n < 1 - ε) ≤
        ((s : ℝ) + 8) / (ε / 6) * (2 : ℝ)⁻¹ ^ (s - 1) +
          (m : ℝ) / (ε / 6) * (2 : ℝ)⁻¹ ^ (s * s) := by
    have hmono : gProb (fun G : SimpleGraph (Fin n) => (hadwiger G : ℝ) / afn n < 1 - ε) ≤
        gProb (fun G : SimpleGraph (Fin n) => (hadwiger G : ℝ) < (1 - 2 * (ε / 6)) * (m : ℝ)) := by
      apply gProb_mono
      intro G hG
      rw [div_lt_iff₀ ha_pos] at hG
      linarith
    exact hmono.trans (gProb_lower_tail_bound hs4 (by positivity : 0 < ε / 6) hm_pos_nat)
  have hT1 := lower_tail_T1 hε0 hε1 hr hs_ge hs_le_r hs4
  have hT2 := lower_tail_T2 hε0 hn3 hr_pow hs_ge (by exact_mod_cast Nat.div_le_self n s)
  calc
    (rfn n + 1) * gProb (fun G : SimpleGraph (Fin n) => (hadwiger G : ℝ) / afn n < 1 - ε)
        ≤ (rfn n + 1) * (((s : ℝ) + 8) / (ε / 6) * (2 : ℝ)⁻¹ ^ (s - 1) +
            (m : ℝ) / (ε / 6) * (2 : ℝ)⁻¹ ^ (s * s)) :=
      mul_le_mul_of_nonneg_left hprob_le (by linarith [rfn_pos n])
    _ = (rfn n + 1) * (((s : ℝ) + 8) / (ε / 6) * (2 : ℝ)⁻¹ ^ (s - 1)) +
          (rfn n + 1) * ((m : ℝ) / (ε / 6) * (2 : ℝ)⁻¹ ^ (s * s)) := by ring
    _ ≤ _ := add_le_add hT1 hT2

private lemma tendsto_lower_tail_of_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Tendsto (fun n : ℕ =>
      let r := Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))
      let a := (n : ℝ) / r
      (r + 1) * gProb (fun G : SimpleGraph (Fin n) => (hadwiger G : ℝ) / a < 1 - ε))
      atTop (𝓝 0) := by
  let C1 : ℝ := (1 / (Real.log 2) ^ 3) * (6 / ε) * 240
  let C2 : ℝ := (6 / ε) * (Real.sqrt (1 / ((ε / 4) * Real.log 2)) + 1)
  have hg1 : Tendsto (fun n => C1 / rfn n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop r_tendsto_atTop
  have hg2 : Tendsto (fun n : ℕ => C2 * (n : ℝ) ^ (-(3 * ε / 8))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(3 * ε / 8))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : 0 < 3 * ε / 8)).comp tendsto_natCast_atTop_atTop
    simpa using hpow.const_mul C2
  have hg : Tendsto (fun n => C1 / rfn n + C2 * (n : ℝ) ^ (-(3 * ε / 8))) atTop (𝓝 0) := by
    simpa using hg1.add hg2
  refine squeeze_zero'
    (Eventually.of_forall fun n => mul_nonneg (by have hr := rfn_pos n; dsimp only [rfn] at hr; linarith) (gProb_nonneg _)) ?_ hg
  filter_upwards [eventually_ge_atTop 3,
                  Filter.tendsto_atTop.mp r_tendsto_atTop (max 8 (12 / ε)),
                  Filter.tendsto_atTop.mp a_tendsto_atTop (max 12 (6 / ε)),
                  r_le_rpow_const (show (0 : ℝ) < ε / 8 by positivity)] with n hn3 hr_big ha_big hr_pow
  exact lower_tail_pointwise hε0 hε1 hn3 hr_big ha_big hr_pow

private lemma upper_tail_hdom {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log ((n : ℝ) + 1) + 1 ≤ (ε ^ 2 / 36) * (n : ℝ) ^ (ε / 4) / (rfn n) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let η : ℝ := ε / 4
  let α : ℝ := η / 4
  have hη0 : 0 < η := by positivity
  have hα0 : 0 < α := by positivity
  have hpow_atTop : Tendsto (fun n : ℕ => (n : ℝ) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp tendsto_natCast_atTop_atTop
  let K : ℝ := (36 / ε ^ 2) * (1 / (α * Real.log 2)) * ((2 : ℝ) ^ α / α + 1)
  filter_upwards [eventually_ge_atTop 3,
                  Filter.tendsto_atTop.mp hpow_atTop K] with n hn3 hK
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hr_sq : (rfn n) ^ 2 = Real.log (n : ℝ) / Real.log 2 := by
    rw [rfn_sq hn3, Real.logb]
  have hr_sq_le : (rfn n) ^ 2 ≤ (1 / (α * Real.log 2)) * (n : ℝ) ^ α := by
    rw [hr_sq]
    have hle := log_le_rpow_div hn_pos hα0
    calc
      Real.log (n : ℝ) / Real.log 2 ≤ ((n : ℝ) ^ α / α) / Real.log 2 :=
        div_le_div_of_nonneg_right hle hlog2.le
      _ = (1 / (α * Real.log 2)) * (n : ℝ) ^ α := by ring
  have hlog_le : Real.log ((n : ℝ) + 1) + 1 ≤ ((2 : ℝ) ^ α / α + 1) * (n : ℝ) ^ α := by
    have h1 : Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ α / α :=
      log_le_rpow_div (by positivity) hα0
    have h2 : ((n : ℝ) + 1) ^ α ≤ (2 * (n : ℝ)) ^ α :=
      Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn_pos.le] at h2
    have h3' : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow (by linarith) hα0.le
    calc
      Real.log ((n : ℝ) + 1) + 1 ≤ (2 : ℝ) ^ α * (n : ℝ) ^ α / α + 1 := by
        have := div_le_div_of_nonneg_right h2 hα0.le
        linarith
      _ ≤ ((2 : ℝ) ^ α / α) * (n : ℝ) ^ α + 1 * (n : ℝ) ^ α := by
        have hdiv : (2 : ℝ) ^ α * (n : ℝ) ^ α / α = ((2 : ℝ) ^ α / α) * (n : ℝ) ^ α := by ring
        linarith
      _ = ((2 : ℝ) ^ α / α + 1) * (n : ℝ) ^ α := by ring
  have hr_sq_pos : 0 < (rfn n) ^ 2 := sq_pos_of_pos (rfn_pos n)
  rw [le_div_iff₀ hr_sq_pos]
  have hprod_pow : (n : ℝ) ^ α * (n : ℝ) ^ α * (n : ℝ) ^ (η / 2) = (n : ℝ) ^ η := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1; dsimp only [α]; ring
  calc
    (Real.log ((n : ℝ) + 1) + 1) * (rfn n) ^ 2
        ≤ (((2 : ℝ) ^ α / α + 1) * (n : ℝ) ^ α) * ((1 / (α * Real.log 2)) * (n : ℝ) ^ α) :=
      mul_le_mul hlog_le hr_sq_le hr_sq_pos.le (by positivity)
    _ = (ε ^ 2 / 36) * (K * ((n : ℝ) ^ α * (n : ℝ) ^ α)) := by
      dsimp only [K]
      have hne1 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε0.ne'
      have hne2 : α ≠ 0 := hα0.ne'
      have hne3 : Real.log 2 ≠ 0 := hlog2.ne'
      field_simp [hne1, hne2, hne3]
      try ring
    _ ≤ (ε ^ 2 / 36) * ((n : ℝ) ^ (η / 2) * ((n : ℝ) ^ α * (n : ℝ) ^ α)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right hK (by positivity)
    _ = (ε ^ 2 / 36) * (n : ℝ) ^ η := by
      congr 1; rw [← hprod_pow]; ring

private lemma upper_tail_pigeonhole {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {n : ℕ}
    (hn3 : 3 ≤ n) (ha_pos : 0 < afn n) :
    let h : ℕ := ⌊(1 + ε) * afn n⌋₊ + 1
    let L : ℕ := ⌊(1 - ε / 4) * rfn n⌋₊
    let m : ℕ := ⌊(ε / 2) * afn n⌋₊
    ∀ bags : Fin h → Finset (Fin n),
      (∀ i j, i ≠ j → Disjoint (bags i) (bags j)) →
      m ≤ ((Finset.univ : Finset (Fin h)).filter (fun i => (bags i).card ≤ L)).card := by
  intro h L m bags hdisj
  let η : ℝ := ε / 4
  have hη_le : η ≤ 1 / 8 := by dsimp only [η]; linarith
  let Small := (Finset.univ : Finset (Fin h)).filter (fun i => (bags i).card ≤ L)
  let Large := (Finset.univ : Finset (Fin h)).filter (fun i => ¬ (bags i).card ≤ L)
  have hsum_card : Small.card + Large.card = h := by
    have hcard := card_filter_add_card_filter_not'
      (Finset.univ : Finset (Fin h)) (fun i => (bags i).card ≤ L)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hLarge_le : Large.card * (L + 1) ≤ n := by
    calc
      Large.card * (L + 1)
          = ∑ _i ∈ Large, (L + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Large, (bags i).card := by
        apply Finset.sum_le_sum
        intro i hi
        have hgt := (Finset.mem_filter.mp hi).2
        omega
      _ = (Large.biUnion bags).card :=
        (Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by rw [Finset.card_univ, Fintype.card_fin]
  have hL1_gt : (1 - η) * rfn n < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLarge_real : (Large.card : ℝ) ≤ afn n / (1 - η) := by
    have h1 : (Large.card : ℝ) * ((1 - η) * rfn n) ≤ (n : ℝ) := by
      have hnat : (Large.card : ℝ) * ((L : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hLarge_le
      nlinarith [Nat.cast_nonneg (α := ℝ) Large.card]
    dsimp only [afn]
    rw [div_div, mul_comm (rfn n) (1 - η), le_div_iff₀ (mul_pos (by linarith) (rfn_pos n))]
    exact h1
  have hinv_le : afn n / (1 - η) ≤ (1 + ε / 2) * afn n := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - η)]
    dsimp only [η]
    have hprod : 1 ≤ (1 + ε / 2) * (1 - ε / 4) := by nlinarith
    nlinarith
  have hh_gt : (1 + ε) * afn n < (h : ℝ) := by
    dsimp only [h]; push_cast; exact Nat.lt_floor_add_one _
  have hSmall_gt : (ε / 2) * afn n < (Small.card : ℝ) := by
    have hsumR : (Small.card : ℝ) + (Large.card : ℝ) = (h : ℝ) := by exact_mod_cast hsum_card
    linarith
  have hm_le : (m : ℝ) ≤ (ε / 2) * afn n := Nat.floor_le (by positivity)
  have : (m : ℝ) < (Small.card : ℝ) := lt_of_le_of_lt hm_le hSmall_gt
  exact_mod_cast this.le

private lemma upper_tail_exponent {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {n : ℕ}
    (hn3 : 3 ≤ n)
    (hdom_n : Real.log ((n : ℝ) + 1) + 1 ≤ (ε ^ 2 / 36) * (n : ℝ) ^ (ε / 4) / (rfn n) ^ 2)
    (ha_big : 12 / ε ≤ afn n) :
    let L : ℕ := ⌊(1 - ε / 4) * rfn n⌋₊
    let m : ℕ := ⌊(ε / 2) * afn n⌋₊
    (n : ℝ) * (Real.log ((n : ℝ) + 1) + 1) ≤
      ((m * (m - 1) / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (L * L) := by
  intro L m
  let η : ℝ := ε / 4
  have hη0 : 0 < η := by positivity
  have hη_le : η ≤ 1 / 8 := by dsimp only [η]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have ha_pos : 0 < afn n := by linarith [show 0 < 12 / ε by positivity]
  have hm_ge : (ε / 3) * afn n ≤ (m : ℝ) := by
    have hgt : (ε / 2) * afn n - 1 < (m : ℝ) := by
      have := Nat.lt_floor_add_one ((ε / 2) * afn n)
      linarith
    have h1 : 1 ≤ (ε / 6) * afn n := by
      have := (div_le_iff₀ hε0).mp ha_big
      linarith
    linarith
  have hm_ge_4 : 4 ≤ m := by
    have : (4 : ℝ) ≤ (m : ℝ) := by
      have := (div_le_iff₀ hε0).mp ha_big
      nlinarith
    exact_mod_cast this
  have hpairs_ge : (ε ^ 2 / 36) * (n : ℝ) ^ 2 / (rfn n) ^ 2 ≤ ((m * (m - 1) / 2 : ℕ) : ℝ) := by
    have hdiv_ge : (m : ℝ) ^ 2 / 4 ≤ ((m * (m - 1) / 2 : ℕ) : ℝ) := by
      have hnat : m * m ≤ 4 * (m * (m - 1) / 2) := by
        have h2div : 2 ∣ m * (m - 1) := by
          rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨k * (m - 1), by rw [hk]; ring⟩
          · refine ⟨m * k, ?_⟩
            have hm1 : m - 1 = 2 * k := by omega
            rw [hm1]; ring
        have hmul2 : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' h2div
        have : 4 * (m * (m - 1) / 2) = 2 * (m * (m - 1)) := by omega
        rw [this]
        have hm1 : 2 * (m - 1) ≥ m := by omega
        calc
          m * m ≤ m * (2 * (m - 1)) := Nat.mul_le_mul_left m hm1
          _ = 2 * (m * (m - 1)) := by ring
      have : (m : ℝ) ^ 2 ≤ 4 * ((m * (m - 1) / 2 : ℕ) : ℝ) := by
        rw [sq]; exact_mod_cast hnat
      linarith
    have hm2 : (ε ^ 2 / 9) * (afn n) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have : (ε / 3) * afn n ≤ (m : ℝ) := hm_ge
      nlinarith [mul_nonneg (by positivity : 0 ≤ ε / 3) ha_pos.le]
    have ha2 : (afn n) ^ 2 = (n : ℝ) ^ 2 / (rfn n) ^ 2 := by dsimp only [afn]; rw [div_pow]
    rw [ha2] at hm2
    have heq : (ε ^ 2 / 36) * (n : ℝ) ^ 2 / (rfn n) ^ 2 =
        ((ε ^ 2 / 9) * ((n : ℝ) ^ 2 / (rfn n) ^ 2)) / 4 := by ring
    linarith
  have hL_pow : (n : ℝ) ^ (-((1 - η) ^ 2)) ≤ (2 : ℝ)⁻¹ ^ (L * L) := by
    rw [← rpow_two_neg_eq_inv_pow]
    have hr_sq : (rfn n) ^ 2 = Real.logb 2 (n : ℝ) := rfn_sq hn3
    have hL_le : (L : ℝ) ≤ (1 - η) * rfn n :=
      Nat.floor_le (mul_nonneg (by linarith) (rfn_pos n).le)
    have hL2 : ((L * L : ℕ) : ℝ) ≤ (1 - η) ^ 2 * Real.logb 2 (n : ℝ) := by
      rw [Nat.cast_mul, ← hr_sq]
      have : (L : ℝ) * (L : ℝ) ≤ ((1 - η) * rfn n) * ((1 - η) * rfn n) :=
        mul_le_mul hL_le hL_le (Nat.cast_nonneg _) (mul_nonneg (by linarith) (rfn_pos n).le)
      linarith
    have h2log : (2 : ℝ) ^ (-((1 - η) ^ 2) * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ (-((1 - η) ^ 2)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    rw [← h2log]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hpow_eta : (n : ℝ) * (n : ℝ) ^ η ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-((1 - η) ^ 2)) := by
    have h1 : (n : ℝ) * (n : ℝ) ^ η = (n : ℝ) ^ (1 + η) := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    have h2 : (n : ℝ) ^ 2 * (n : ℝ) ^ (-((1 - η) ^ 2)) = (n : ℝ) ^ (2 - (1 - η) ^ 2) := by
      rw [show (2 : ℝ) - (1 - η) ^ 2 = 2 + -((1 - η) ^ 2) by ring, Real.rpow_add hn_pos]
      congr 1
      rw [← Real.rpow_natCast]
      norm_num
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  calc
    (n : ℝ) * (Real.log ((n : ℝ) + 1) + 1)
        ≤ (n : ℝ) * ((ε ^ 2 / 36) * (n : ℝ) ^ η / (rfn n) ^ 2) :=
      mul_le_mul_of_nonneg_left hdom_n hn_pos.le
    _ = (ε ^ 2 / 36) / (rfn n) ^ 2 * ((n : ℝ) * (n : ℝ) ^ η) := by ring
    _ ≤ (ε ^ 2 / 36) / (rfn n) ^ 2 * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-((1 - η) ^ 2))) :=
      mul_le_mul_of_nonneg_left hpow_eta (by positivity)
    _ = ((ε ^ 2 / 36) * (n : ℝ) ^ 2 / (rfn n) ^ 2) * (n : ℝ) ^ (-((1 - η) ^ 2)) := by ring
    _ ≤ ((m * (m - 1) / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (L * L) :=
      mul_le_mul hpairs_ge hL_pow (by positivity) (by positivity)

private lemma upper_tail_pointwise {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {n : ℕ}
    (hn3 : 3 ≤ n)
    (hdom_n : Real.log ((n : ℝ) + 1) + 1 ≤ (ε ^ 2 / 36) * (n : ℝ) ^ (ε / 4) / (rfn n) ^ 2)
    (ha_big : 12 / ε ≤ afn n) (hr_big : 2 ≤ rfn n) :
    (rfn n + 1) * gProb (fun G : SimpleGraph (Fin n) => 1 + ε < (hadwiger G : ℝ) / afn n) ≤
      4 / (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have ha_pos : 0 < afn n := by linarith [show 0 < 12 / ε by positivity]
  let h : ℕ := ⌊(1 + ε) * afn n⌋₊ + 1
  let L : ℕ := ⌊(1 - ε / 4) * rfn n⌋₊
  let m : ℕ := ⌊(ε / 2) * afn n⌋₊
  have hprob_le :
      gProb (fun G : SimpleGraph (Fin n) => 1 + ε < (hadwiger G : ℝ) / afn n) ≤
        ((m + 1 : ℝ) ^ n) * Real.exp (- ((m * (m - 1) / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (L * L)) := by
    have hmono : gProb (fun G : SimpleGraph (Fin n) => 1 + ε < (hadwiger G : ℝ) / afn n) ≤
        gProb (fun G : SimpleGraph (Fin n) => h ≤ hadwiger G) := by
      apply gProb_mono
      intro G hG
      rw [lt_div_iff₀ ha_pos] at hG
      have hfl : ⌊(1 + ε) * afn n⌋₊ < hadwiger G := (Nat.floor_lt (by positivity)).mpr hG
      dsimp only [h]; omega
    exact hmono.trans (gProb_upper_tail_bound (upper_tail_pigeonhole hε0 hε1 hn3 ha_pos))
  have hm_le_n : m ≤ n := by
    have hm_le_a : (m : ℝ) ≤ afn n := by
      have := Nat.floor_le (a := (ε / 2) * afn n) (by positivity)
      nlinarith
    have ha_le_n : afn n ≤ (n : ℝ) := by
      dsimp only [afn]
      exact div_le_self hn_pos.le (by linarith)
    exact_mod_cast hm_le_a.trans ha_le_n
  have hm1_pow : ((m + 1 : ℝ) ^ n) ≤ Real.exp ((n : ℝ) * Real.log ((n : ℝ) + 1)) := by
    have hle : (m + 1 : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm_le_n 1) n
    calc
      (m + 1 : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n := hle
      _ = Real.exp ((n : ℝ) * Real.log ((n : ℝ) + 1)) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by positivity), Real.rpow_natCast]
  have hexp_term := upper_tail_exponent hε0 hε1 hn3 hdom_n ha_big
  have hprob_exp :
      gProb (fun G : SimpleGraph (Fin n) => 1 + ε < (hadwiger G : ℝ) / afn n) ≤
        Real.exp (- (n : ℝ)) := by
    calc
      gProb (fun G : SimpleGraph (Fin n) => 1 + ε < (hadwiger G : ℝ) / afn n)
          ≤ Real.exp ((n : ℝ) * Real.log ((n : ℝ) + 1)) *
              Real.exp (- ((m * (m - 1) / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (L * L)) :=
        hprob_le.trans (mul_le_mul_of_nonneg_right hm1_pow (Real.exp_pos _).le)
      _ = Real.exp ((n : ℝ) * Real.log ((n : ℝ) + 1) -
            ((m * (m - 1) / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (L * L)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (- (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hr1_le_2n : rfn n + 1 ≤ 2 * (n : ℝ) := by
    have hsq : (rfn n) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [rfn_sq hn3, Real.logb]
      have h1 : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have hinv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
        rw [Real.log_inv] at hinv
        linarith
      have h3' : Real.log (n : ℝ) / Real.log 2 ≤ 2 * (n : ℝ) := by
        rw [div_le_iff₀ hlog2]; nlinarith
      nlinarith
    have hr_le_n : rfn n ≤ (n : ℝ) := by nlinarith [rfn_pos n]
    linarith
  have hexp_inv : Real.exp (- (n : ℝ)) ≤ 2 / (n : ℝ) ^ 2 := by
    have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    have h2 : (n : ℝ) ^ 2 / 2 ≤ Real.exp (n : ℝ) := by
      rw [← h2f]
      exact pow_div_factorial_le_exp hn_pos.le 2
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  calc
    (rfn n + 1) * gProb (fun G : SimpleGraph (Fin n) => 1 + ε < (hadwiger G : ℝ) / afn n)
        ≤ (2 * (n : ℝ)) * (2 / (n : ℝ) ^ 2) :=
      mul_le_mul hr1_le_2n (hprob_exp.trans hexp_inv) (gProb_nonneg _) (by positivity)
    _ = 4 / (n : ℝ) := by
      have hne2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_pos.ne'
      field_simp [hn_pos.ne', hne2]
      try ring

private lemma tendsto_upper_tail_of_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Tendsto (fun n : ℕ =>
      let r := Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))
      let a := (n : ℝ) / r
      (r + 1) * gProb (fun G : SimpleGraph (Fin n) => 1 + ε < (hadwiger G : ℝ) / a))
      atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => (4 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero'
    (Eventually.of_forall fun n => mul_nonneg (by have hr := rfn_pos n; dsimp only [rfn] at hr; linarith) (gProb_nonneg _)) ?_ hg
  filter_upwards [eventually_ge_atTop 3,
                  upper_tail_hdom hε0,
                  Filter.tendsto_atTop.mp a_tendsto_atTop (12 / ε),
                  Filter.tendsto_atTop.mp r_tendsto_atTop 2] with n hn3 hdom_n ha_big hr_big
  exact upper_tail_pointwise hε0 hε1 hn3 hdom_n ha_big hr_big

end OMA.P_mo_378950_R1_H2

theorem OMA.solution : OMA.R_mo_378950_R1.H2 := by
  classical
  intro ε hε
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hlo := OMA.P_mo_378950_R1_H2.tendsto_lower_tail_of_small hε'0 hε'1
  have hhi := OMA.P_mo_378950_R1_H2.tendsto_upper_tail_of_small hε'0 hε'1
  have hsum : Tendsto (fun n : ℕ =>
      let r := Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))
      let a := (n : ℝ) / r
      (r + 1) * OMA.P_mo_378950_R1_H2.gProb (fun G : SimpleGraph (Fin n) => (OMA.S_mo_378950.hadwiger G : ℝ) / a < 1 - ε') +
      (r + 1) * OMA.P_mo_378950_R1_H2.gProb (fun G : SimpleGraph (Fin n) => 1 + ε' < (OMA.S_mo_378950.hadwiger G : ℝ) / a))
      atTop (𝓝 0) := by
    simpa using hlo.add hhi
  refine squeeze_zero ?_ ?_ hsum
  · intro n
    letI := Fintype.ofFinite (SimpleGraph (Fin n))
    have hr : 0 < Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) :=
      Real.sqrt_pos_of_pos (Real.logb_pos (by norm_num : (1 : ℝ) < 2)
        (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (le_max_left _ _)))
    apply mul_nonneg (by linarith)
    apply div_nonneg (Finset.sum_nonneg fun G _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  · intro n
    letI := Fintype.ofFinite (SimpleGraph (Fin n))
    let r := Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))
    let a := (n : ℝ) / r
    have hr : 0 < r :=
      Real.sqrt_pos_of_pos (Real.logb_pos (by norm_num : (1 : ℝ) < 2)
        (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (le_max_left _ _)))
    change (r + 1) * ((∑ G : SimpleGraph (Fin n),
        if ε < |(OMA.S_mo_378950.hadwiger G : ℝ) / a - 1| then (1 : ℝ) else 0) /
          (Fintype.card (SimpleGraph (Fin n)) : ℝ)) ≤ _
    rw [OMA.P_mo_378950_R1_H2.sum_ite_div_eq_gProb]
    have hsub : OMA.P_mo_378950_R1_H2.gProb
        (fun G : SimpleGraph (Fin n) => ε < |(OMA.S_mo_378950.hadwiger G : ℝ) / a - 1|) ≤
        OMA.P_mo_378950_R1_H2.gProb
          (fun G : SimpleGraph (Fin n) => (OMA.S_mo_378950.hadwiger G : ℝ) / a < 1 - ε') +
        OMA.P_mo_378950_R1_H2.gProb
          (fun G : SimpleGraph (Fin n) => 1 + ε' < (OMA.S_mo_378950.hadwiger G : ℝ) / a) := by
      refine (OMA.P_mo_378950_R1_H2.gProb_mono fun G hG => ?_).trans
        (OMA.P_mo_378950_R1_H2.gProb_or_le _ _)
      have hG' : ε' < |(OMA.S_mo_378950.hadwiger G : ℝ) / a - 1| := lt_of_le_of_lt hε'le hG
      rcases lt_abs.mp hG' with hpos | hneg
      · right; linarith
      · left; linarith
    calc
      (r + 1) * OMA.P_mo_378950_R1_H2.gProb
          (fun G : SimpleGraph (Fin n) => ε < |(OMA.S_mo_378950.hadwiger G : ℝ) / a - 1|)
          ≤ (r + 1) * (OMA.P_mo_378950_R1_H2.gProb
              (fun G : SimpleGraph (Fin n) => (OMA.S_mo_378950.hadwiger G : ℝ) / a < 1 - ε') +
            OMA.P_mo_378950_R1_H2.gProb
              (fun G : SimpleGraph (Fin n) => 1 + ε' < (OMA.S_mo_378950.hadwiger G : ℝ) / a)) :=
        mul_le_mul_of_nonneg_left hsub (by linarith)
      _ = _ := by ring
