import OMAReductions.R_mo_275054_R1

-- Credit: @josephabickel

namespace MO275054H2

open OMA.S_mo_275054

lemma commute_of_prime_pow_orders {G : Type} [Group G] [Fintype G] [Group.IsNilpotent G]
    {x y : G} {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hx : orderOf x = p ^ a) (hy : orderOf y = q ^ b) :
    Commute x y := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hpx : IsPGroup p (Subgroup.zpowers x) := by
    refine IsPGroup.of_card (n := a) ?_
    rw [Nat.card_zpowers, hx]
  have hqy : IsPGroup q (Subgroup.zpowers y) := by
    refine IsPGroup.of_card (n := b) ?_
    rw [Nat.card_zpowers, hy]
  obtain ⟨P, hPx⟩ := hpx.exists_le_sylow
  obtain ⟨Q, hQy⟩ := hqy.exists_le_sylow
  have hxP : x ∈ (P : Subgroup G) := hPx (Subgroup.mem_zpowers x)
  have hyQ : y ∈ (Q : Subgroup G) := hQy (Subgroup.mem_zpowers y)
  have hPnorm : (P : Subgroup G).Normal := inferInstance
  have hQnorm : (Q : Subgroup G).Normal := inferInstance
  set c : G := x * y * x⁻¹ * y⁻¹
  have hcP : c ∈ (P : Subgroup G) := by
    have h1 : y * x⁻¹ * y⁻¹ ∈ (P : Subgroup G) :=
      hPnorm.conj_mem x⁻¹ (P.inv_mem hxP) y
    have h2 : x * (y * x⁻¹ * y⁻¹) ∈ (P : Subgroup G) := P.mul_mem hxP h1
    simpa [c, mul_assoc] using h2
  have hcQ : c ∈ (Q : Subgroup G) := by
    have h1 : x * y * x⁻¹ ∈ (Q : Subgroup G) :=
      hQnorm.conj_mem y hyQ x
    have h2 : (x * y * x⁻¹) * y⁻¹ ∈ (Q : Subgroup G) := Q.mul_mem h1 (Q.inv_mem hyQ)
    simpa [c, mul_assoc] using h2
  obtain ⟨i, hi⟩ := P.isPGroup'.exists_orderOf_eq_pow ⟨c, hcP⟩
  obtain ⟨j, hj⟩ := Q.isPGroup'.exists_orderOf_eq_pow ⟨c, hcQ⟩
  have hi' : orderOf c = p ^ i := by simpa [Subgroup.orderOf_mk] using hi
  have hj' : orderOf c = q ^ j := by simpa [Subgroup.orderOf_mk] using hj
  have hcop : Nat.Coprime (p ^ i) (q ^ j) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow i j
  have hord1 : orderOf c = 1 := by
    have h1 : (orderOf c).gcd (orderOf c) = 1 :=
      (congrArg₂ Nat.gcd hi' hj').trans hcop
    simpa using h1
  have hc1 : c = 1 := orderOf_eq_one_iff.mp hord1
  change x * y = y * x
  have hxy : x * y * x⁻¹ * y⁻¹ * (y * x) = 1 * (y * x) := congrArg (· * (y * x)) hc1
  simpa [c, mul_assoc] using hxy

lemma exists_orderOf_eq_exponent_of_nilpotent (G : Type) [Group G] [Fintype G]
    [Group.IsNilpotent G] :
    ∃ x : G, orderOf x = Monoid.exponent G := by
  classical
  set e := Monoid.exponent G
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have he_dvd : e ∣ Fintype.card G := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro g
    exact pow_card_eq_one (x := g)
  have he_ne : e ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos he_dvd hcard_pos)
  have hprime_elem : ∀ p ∈ e.primeFactors, ∃ x : G, orderOf x = p ^ (e.factorization p) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ e := Nat.dvd_of_mem_primeFactors hp
    set k := e.factorization p
    have hk_pos : 0 < k := hp_prime.factorization_pos_of_dvd he_ne hp_dvd
    have hex_g : ∃ g : G, p ^ k ∣ orderOf g := by
      by_contra hno
      push Not at hno
      have hdvd_ep : ∀ g : G, orderOf g ∣ e / p := by
        intro g
        have hg_pos : 0 < orderOf g := orderOf_pos g
        have hg_dvd : orderOf g ∣ e := Monoid.order_dvd_exponent g
        have hep_ne : e / p ≠ 0 := by
          have : p ≤ e := Nat.le_of_dvd (Nat.pos_of_ne_zero he_ne) hp_dvd
          exact ne_of_gt (Nat.div_pos this hp_prime.pos)
        rw [← Nat.factorization_le_iff_dvd (ne_of_gt hg_pos) hep_ne]
        intro q
        rw [Nat.factorization_div hp_dvd, Finsupp.tsub_apply, hp_prime.factorization]
        by_cases hqp : q = p
        · subst hqp
          simp only [Finsupp.single_eq_same]
          have hlt : (orderOf g).factorization q < k := by
            by_contra hge
            push Not at hge
            exact hno g ((hp_prime.pow_dvd_iff_le_factorization (ne_of_gt hg_pos)).mpr hge)
          omega
        · simp only [Finsupp.single_apply, if_neg (Ne.symm hqp), tsub_zero]
          exact (Nat.factorization_le_iff_dvd (ne_of_gt hg_pos) he_ne).mpr hg_dvd q
      have he_dvd_ep : e ∣ e / p := by
        apply Monoid.exponent_dvd_of_forall_pow_eq_one
        intro g
        exact orderOf_dvd_iff_pow_eq_one.mp (hdvd_ep g)
      have hep_pos : 0 < e / p :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he_ne) hp_dvd) hp_prime.pos
      have hle : e ≤ e / p := Nat.le_of_dvd hep_pos he_dvd_ep
      have hlt : e / p < e := Nat.div_lt_self (Nat.pos_of_ne_zero he_ne) hp_prime.one_lt
      omega
    obtain ⟨g, hg⟩ := hex_g
    have hdiv_pos : 0 < orderOf g / p ^ k :=
      Nat.div_pos (Nat.le_of_dvd (orderOf_pos g) hg) (pow_pos hp_prime.pos k)
    refine ⟨g ^ (orderOf g / p ^ k), ?_⟩
    rw [orderOf_pow_of_dvd (ne_of_gt hdiv_pos) (Nat.div_dvd_of_dvd hg)]
    exact Nat.div_div_self hg (ne_of_gt (orderOf_pos g))
  choose f hf using hprime_elem
  have hprod : ∀ s : Finset ℕ, s ⊆ e.primeFactors →
      ∃ y : G, orderOf y = ∏ p ∈ s, p ^ (e.factorization p) ∧
        ∀ (q : ℕ) (hq : q ∈ e.primeFactors), q ∉ s → Commute (f q hq) y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1, by simp, fun q hq _ => Commute.one_right _⟩
    | @insert p s hps ih =>
      intro hs
      have hp_mem : p ∈ e.primeFactors := hs (Finset.mem_insert_self p s)
      have hs_sub : s ⊆ e.primeFactors :=
        fun r hr => hs (Finset.mem_insert_of_mem hr)
      obtain ⟨y, hy_ord, hy_comm⟩ := ih hs_sub
      have hcomm_py : Commute (f p hp_mem) y := hy_comm p hp_mem hps
      have hcop : Nat.Coprime (orderOf (f p hp_mem)) (orderOf y) := by
        rw [hf p hp_mem, hy_ord]
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (hs_sub hr)
        have hne : p ≠ r := fun h => hps (h ▸ hr)
        exact ((Nat.coprime_primes hp_pr hr_pr).mpr hne).pow _ _
      refine ⟨f p hp_mem * y, ?_, ?_⟩
      · rw [hcomm_py.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hf p hp_mem, hy_ord,
          Finset.prod_insert hps]
      · intro q hq hq_not
        have hqp : q ≠ p := fun h => hq_not (h ▸ Finset.mem_insert_self p s)
        have hqs : q ∉ s := fun h => hq_not (Finset.mem_insert_of_mem h)
        have hcomm_qp : Commute (f q hq) (f p hp_mem) :=
          commute_of_prime_pow_orders (Nat.prime_of_mem_primeFactors hq)
            (Nat.prime_of_mem_primeFactors hp_mem) hqp (hf q hq) (hf p hp_mem)
        exact hcomm_qp.mul_right (hy_comm q hq hqs)
  obtain ⟨x, hx, _⟩ := hprod e.primeFactors (Finset.Subset.refl _)
  refine ⟨x, ?_⟩
  rw [hx, ← Nat.support_factorization e]
  exact Nat.prod_factorization_pow_eq_self he_ne

lemma card_divisors_le_two_mul_sqrt (m : ℕ) (hm : 0 < m) :
    m.divisors.card ≤ 2 * Nat.sqrt m := by
  let A := m.divisors.filter (fun d => d ≤ Nat.sqrt m)
  let B := m.divisors.filter (fun d => ¬ (d ≤ Nat.sqrt m))
  have hsplit : A.card + B.card = m.divisors.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    ext d
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hA : A.card ≤ Nat.sqrt m := by
    have hsub : A ⊆ Finset.Icc 1 (Nat.sqrt m) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  have hB : B.card ≤ Nat.sqrt m := by
    have hmaps : ∀ d ∈ B, m / d ∈ Finset.Icc 1 (Nat.sqrt m) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd.1
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd.1
      have hd_le : d ≤ m := Nat.le_of_dvd hm hd_dvd
      have hdiv_pos : 1 ≤ m / d := Nat.div_pos hd_le hd_pos
      have hdiv_le : m / d ≤ Nat.sqrt m := by
        by_contra hgt
        push Not at hgt
        have h1 : Nat.sqrt m + 1 ≤ d := by omega
        have h2 : Nat.sqrt m + 1 ≤ m / d := by omega
        have hmul : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ d * (m / d) :=
          Nat.mul_le_mul h1 h2
        rw [Nat.mul_div_cancel' hd_dvd] at hmul
        have hlt := Nat.lt_succ_sqrt m
        nlinarith
      exact Finset.mem_Icc.mpr ⟨hdiv_pos, hdiv_le⟩
    have hinj : Set.InjOn (fun d => m / d) (B : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
      have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁.1) (ne_of_gt hm)
      have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂.1) (ne_of_gt hm)
      dsimp only at heq
      rw [← h1, heq, h2]
    have hcard := Finset.card_le_card_of_injOn (fun d => m / d) hmaps hinj
    simpa [Nat.card_Icc] using hcard
  omega

end MO275054H2

theorem OMA.solution : OMA.R_mo_275054_R1.H2 := by
  intro ε hε
  refine ⟨Nat.ceil ((2 / ε) ^ 2) + 1, ?_⟩
  intro n hn h8 G _ _ hnil _ hwithin
  obtain ⟨x, hx⟩ := @MO275054H2.exists_orderOf_eq_exponent_of_nilpotent G _ _ hnil
  have he_le : Monoid.exponent G ≤ n := by
    rw [← hx]
    exact (Finset.mem_Icc.mp (hwithin x)).2
  have he_pos : 0 < Monoid.exponent G := by
    rw [← hx]
    exact orderOf_pos x
  have hsub : OMA.S_mo_275054.elementOrderSpectrum G ⊆ (Monoid.exponent G).divisors := by
    intro d hd
    rw [OMA.S_mo_275054.elementOrderSpectrum, Finset.mem_image] at hd
    obtain ⟨g, _, rfl⟩ := hd
    exact Nat.mem_divisors.mpr ⟨Monoid.order_dvd_exponent g, ne_of_gt he_pos⟩
  have hcard_le : (OMA.S_mo_275054.elementOrderSpectrum G).card ≤ 2 * Nat.sqrt n := by
    calc (OMA.S_mo_275054.elementOrderSpectrum G).card
        ≤ (Monoid.exponent G).divisors.card := Finset.card_le_card hsub
      _ ≤ 2 * Nat.sqrt (Monoid.exponent G) :=
          MO275054H2.card_divisors_le_two_mul_sqrt (Monoid.exponent G) he_pos
      _ ≤ 2 * Nat.sqrt n := Nat.mul_le_mul_left 2 (Nat.sqrt_le_sqrt he_le)
  have hcardR : ((OMA.S_mo_275054.elementOrderSpectrum G).card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
    exact_mod_cast hcard_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_sq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hnat : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hnat' : ((Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hceil : (2 / ε) ^ 2 < (n : ℝ) := by
    have h1 : (Nat.ceil ((2 / ε) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (2 / ε) ^ 2 ≤ (Nat.ceil ((2 / ε) ^ 2) : ℝ) := Nat.le_ceil _
    linarith
  have h4n : 4 * (n : ℝ) < (ε * (n : ℝ)) ^ 2 := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hmul : (2 / ε) ^ 2 * ε ^ 2 < (n : ℝ) * ε ^ 2 :=
      mul_lt_mul_of_pos_right hceil hε2
    have hsimp : (2 / ε) ^ 2 * ε ^ 2 = 4 := by
      field_simp
      ring
    rw [hsimp] at hmul
    nlinarith
  have hnum : 2 * (Nat.sqrt n : ℝ) < ε * (n : ℝ) := by
    have hsq : (2 * (Nat.sqrt n : ℝ)) ^ 2 < (ε * (n : ℝ)) ^ 2 := by nlinarith
    have hnonneg : 0 ≤ 2 * (Nat.sqrt n : ℝ) := by positivity
    have hεn : 0 ≤ ε * (n : ℝ) := by positivity
    nlinarith
  rw [OMA.S_mo_275054.elementOrderDensity, div_lt_iff₀ hn_pos]
  linarith
