import OMAReductions.R_mo_331481_R1

-- Step mo-331481.R1.H4: hypothesis H4 of reduction mo-331481.R1
-- Credit: @josephabickel

namespace MO331481H4

open OMA.S_mo_331481

lemma mem_primaryPart_iff {A : Type*} [AddCommGroup A] (l : ℕ) (x : A) :
    x ∈ primaryPart A l ↔ ∃ n : ℕ, (l : ℤ) ^ n • x = 0 := by
  have hdir : Directed (· ≤ ·) (fun n : ℕ => AddSubgroup.torsionBy A ((l : ℤ) ^ n)) := by
    intro m n
    refine ⟨max m n, ?_, ?_⟩
    · intro y hy
      change (l : ℤ) ^ max m n • y = 0
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left m n)
      rw [hk, pow_add, mul_comm, mul_smul]
      change (l : ℤ) ^ k • ((l : ℤ) ^ m • y) = 0
      rw [show (l : ℤ) ^ m • y = 0 from hy, smul_zero]
    · intro y hy
      change (l : ℤ) ^ max m n • y = 0
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_right m n)
      rw [hk, pow_add, mul_comm, mul_smul]
      change (l : ℤ) ^ k • ((l : ℤ) ^ n • y) = 0
      rw [show (l : ℤ) ^ n • y = 0 from hy, smul_zero]
  unfold primaryPart
  rw [AddSubgroup.mem_iSup_of_directed hdir]
  rfl

/-- Multiplication by `(l : ℤ) ^ N` on `primaryPart A l`. -/
def mulPowHom {A : Type*} [AddCommGroup A] (l N : ℕ) :
    primaryPart A l →+ primaryPart A l :=
  (l : ℤ) ^ N • AddMonoidHom.id (primaryPart A l)

/-- The divisible part `D = l^N • primaryPart A l`. -/
def divSubgroup {A : Type*} [AddCommGroup A] (l N : ℕ) : AddSubgroup (primaryPart A l) :=
  (mulPowHom l N).range

/-- Quotient map `ℚ →+ ℚ / ℤ`. -/
abbrev qmk : ℚ →+ (ℚ ⧸ (Int.castAddHom ℚ).range) :=
  QuotientAddGroup.mk' (Int.castAddHom ℚ).range

lemma qmk_eq_zero (q : ℚ) : qmk q = 0 ↔ q ∈ (Int.castAddHom ℚ).range :=
  QuotientAddGroup.eq_zero_iff q

/-- `ZMod l`-module structure on any `l`-torsion `AddCommGroup` for prime `l`. -/
def zmodModuleOfTorsion {G : Type*} [AddCommGroup G] {l : ℕ} (hl : l.Prime)
    (htor : ∀ x : G, (l : ℤ) • x = 0) : Module (ZMod l) G where
  smul c x := c.val • x
  one_smul x := by
    have : Fact (1 < l) := ⟨hl.one_lt⟩
    change (1 : ZMod l).val • x = x
    rw [ZMod.val_one, one_nsmul]
  mul_smul c d x := by
    have hnat : l • x = 0 := by simpa [← natCast_zsmul] using htor x
    have hmod : ∀ n : ℕ, (n % l) • x = n • x := by
      intro n
      have hdiv := Nat.div_add_mod n l
      calc (n % l) • x = (l * (n / l)) • x + (n % l) • x := by
            rw [mul_comm, mul_nsmul', hnat, smul_zero, zero_add]
        _ = (l * (n / l) + n % l) • x := (add_nsmul x _ _).symm
        _ = n • x := by rw [hdiv]
    change (c * d).val • x = c.val • (d.val • x)
    have : NeZero l := ⟨hl.ne_zero⟩
    rw [ZMod.val_mul, hmod, mul_nsmul']
  smul_zero c := nsmul_zero c.val
  smul_add c x y := nsmul_add x y c.val
  add_smul c d x := by
    have hnat : l • x = 0 := by simpa [← natCast_zsmul] using htor x
    have hmod : ∀ n : ℕ, (n % l) • x = n • x := by
      intro n
      have hdiv := Nat.div_add_mod n l
      calc (n % l) • x = (l * (n / l)) • x + (n % l) • x := by
            rw [mul_comm, mul_nsmul', hnat, smul_zero, zero_add]
        _ = (l * (n / l) + n % l) • x := (add_nsmul x _ _).symm
        _ = n • x := by rw [hdiv]
    change (c + d).val • x = c.val • x + d.val • x
    have : NeZero l := ⟨hl.ne_zero⟩
    rw [ZMod.val_add, hmod, add_nsmul]
  zero_smul x := by change (0 : ZMod l).val • x = 0; simp

/-- Integer scalar multiplication matches `(a : ZMod l).val • x` on `l`-torsion. -/
lemma zmod_val_nsmul_eq_zsmul {G : Type*} [AddCommGroup G] (l : ℕ) [NeZero l]
    (htor : ∀ x : G, (l : ℤ) • x = 0) (a : ℤ) (x : G) :
    (a : ZMod l).val • x = a • x := by
  rw [← natCast_zsmul]
  have hdvd : (l : ℤ) ∣ (((a : ZMod l).val : ℤ) - a) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨k, hk⟩ := hdvd
  have hsub : (((a : ZMod l).val : ℤ) - a) • x = 0 := by
    rw [hk, mul_comm, mul_smul, htor x, smul_zero]
  rw [sub_smul, sub_eq_zero] at hsub
  exact hsub

/-- Cardinality of the `l^m`-torsion of `PruferGroup l` is `l ^ m`. -/
lemma prufer_torsion_card {l : ℕ} (hl : l.Prime) (m : ℕ) :
    Nat.card (AddSubgroup.torsionBy (PruferGroup l) ((l : ℤ) ^ m)) = l ^ m := by
  have hpos : 0 < l ^ m := pow_pos hl.pos m
  have : NeZero (l ^ m) := ⟨hpos.ne'⟩
  have hmem : ∀ a : ℕ, qmk ((a : ℚ) / (l ^ m : ℚ)) ∈ PruferGroup l := by
    intro a
    rw [mem_primaryPart_iff]
    refine ⟨m, ?_⟩
    rw [← map_zsmul, qmk_eq_zero]
    refine ⟨(a : ℤ), ?_⟩
    change ((a : ℤ) : ℚ) = (l : ℤ) ^ m • ((a : ℚ) / (l ^ m : ℚ))
    rw [zsmul_eq_mul]
    have hl0 : (l : ℚ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hl.ne_zero)
    push_cast
    field_simp [hl0]
  let f : ZMod (l ^ m) → AddSubgroup.torsionBy (PruferGroup l) ((l : ℤ) ^ m) := fun c =>
    ⟨⟨qmk ((c.val : ℚ) / (l ^ m : ℚ)), hmem c.val⟩, by
      change (l : ℤ) ^ m • (⟨qmk ((c.val : ℚ) / (l ^ m : ℚ)), hmem c.val⟩ : PruferGroup l) = 0
      apply Subtype.ext
      change (l : ℤ) ^ m • qmk ((c.val : ℚ) / (l ^ m : ℚ)) = 0
      rw [← map_zsmul, qmk_eq_zero]
      refine ⟨(c.val : ℤ), ?_⟩
      change ((c.val : ℤ) : ℚ) = (l : ℤ) ^ m • ((c.val : ℚ) / (l ^ m : ℚ))
      rw [zsmul_eq_mul]
      have hl0 : (l : ℚ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hl.ne_zero)
      push_cast
      field_simp [hl0]⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ h
      have h1 : qmk ((c₁.val : ℚ) / (l ^ m : ℚ)) = qmk ((c₂.val : ℚ) / (l ^ m : ℚ)) := by
        simpa [f] using congrArg (fun x => x.1.1) h
      have hsub : qmk (((c₁.val : ℚ) - (c₂.val : ℚ)) / (l ^ m : ℚ)) = 0 := by
        rw [sub_div, map_sub, h1, sub_self]
      rw [qmk_eq_zero] at hsub
      obtain ⟨k, hk⟩ := hsub
      change ((k : ℤ) : ℚ) = ((c₁.val : ℚ) - (c₂.val : ℚ)) / (l ^ m : ℚ) at hk
      have hl0 : (l : ℚ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hl.ne_zero)
      have hq : (c₁.val : ℚ) - (c₂.val : ℚ) = (k : ℚ) * (l ^ m : ℚ) := by
        field_simp [hl0] at hk; linarith
      have hz : (c₁.val : ℤ) - (c₂.val : ℤ) = k * (l ^ m : ℤ) := by exact_mod_cast hq
      have hc1 : c₁.val < l ^ m := c₁.val_lt
      have hc2 : c₂.val < l ^ m := c₂.val_lt
      have hk0 : k = 0 := by nlinarith
      rw [hk0, zero_mul] at hz
      have hval : c₁.val = c₂.val := by omega
      exact ZMod.val_injective (l ^ m) hval
    · rintro ⟨⟨x, hxP⟩, hxm⟩
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      have h0 : (l : ℤ) ^ m • qmk q = 0 := congrArg Subtype.val hxm
      rw [← map_zsmul, qmk_eq_zero] at h0
      obtain ⟨a, ha⟩ := h0
      change ((a : ℤ) : ℚ) = (l : ℤ) ^ m • q at ha
      rw [zsmul_eq_mul] at ha
      have hl0 : (l : ℚ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hl.ne_zero)
      have hq_eq : q = (a : ℚ) / (l ^ m : ℚ) := by
        push_cast at ha
        field_simp [hl0]
        linarith
      let c : ZMod (l ^ m) := (a : ZMod (l ^ m))
      refine ⟨c, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change qmk ((c.val : ℚ) / (l ^ m : ℚ)) = qmk q
      rw [hq_eq, ← sub_eq_zero, ← map_sub, ← sub_div, qmk_eq_zero]
      have hdvd : ((l ^ m : ℕ) : ℤ) ∣ ((c.val : ℤ) - a) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((c.val : ℤ) - a) (l ^ m)).mp (by push_cast; simp [c])
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t, ?_⟩
      change (t : ℚ) = ((c.val : ℚ) - (a : ℚ)) / (l ^ m : ℚ)
      have htq : (c.val : ℚ) - (a : ℚ) = (l ^ m : ℚ) * (t : ℚ) := by exact_mod_cast ht
      rw [htq]
      field_simp [hl0]
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, ZMod.card]

/-- Lagrange card formula for a surjective `AddMonoidHom`. -/
lemma nat_card_eq_mul_ker {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) (hsurj : Function.Surjective φ) :
    Nat.card G = Nat.card H * Nat.card φ.ker := by
  have h1 : φ.ker.index * Nat.card φ.ker = Nat.card G := φ.ker.index_mul_card
  have h2 : φ.ker.index = Nat.card H := by
    rw [AddSubgroup.index]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  rw [← h1, h2]

lemma torsion_card_mul_pow {A : Type*} [AddCommGroup A] {l r N : ℕ}
    (hN : ∀ n ≥ N, 0 < Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n)) ∧
      Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ (n + 1))) =
        l ^ r * Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n))) :
    ∀ m : ℕ, Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ (N + m))) =
      l ^ (r * m) * Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ N)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, (hN (N + m) (Nat.le_add_right N m)).2, ih, ← mul_assoc, ← pow_add]
    congr 2
    ring

lemma divSubgroup_torsion_card {A : Type*} [AddCommGroup A] {l r N : ℕ}
    (hN : ∀ n ≥ N, 0 < Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n)) ∧
      Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ (n + 1))) =
        l ^ r * Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n))) (m : ℕ) :
    Nat.card (AddSubgroup.torsionBy (divSubgroup (A := A) l N) ((l : ℤ) ^ m)) = l ^ (r * m) := by
  let D := divSubgroup (A := A) l N
  let T (k : ℕ) := AddSubgroup.torsionBy A ((l : ℤ) ^ k)
  let Dm := AddSubgroup.torsionBy D ((l : ℤ) ^ m)
  let ψ : T (N + m) →+ Dm :=
    { toFun := fun y =>
        let hyP : y.1 ∈ primaryPart A l := (mem_primaryPart_iff l y.1).mpr ⟨N + m, y.2⟩
        let d : D := ⟨mulPowHom l N ⟨y.1, hyP⟩, ⟨⟨y.1, hyP⟩, rfl⟩⟩
        ⟨d, by
          change (l : ℤ) ^ m • d = 0
          apply Subtype.ext
          apply Subtype.ext
          change (l : ℤ) ^ m • ((l : ℤ) ^ N • y.1) = 0
          rw [← mul_smul, ← pow_add, add_comm]
          exact y.2⟩
      map_zero' := by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simp [mulPowHom]
      map_add' := fun x y => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        change (l : ℤ) ^ N • (x.1 + y.1) = (l : ℤ) ^ N • x.1 + (l : ℤ) ^ N • y.1
        exact smul_add _ _ _ }
  have hsurj : Function.Surjective ψ := by
    rintro ⟨⟨x, ⟨y, hy⟩⟩, hxm⟩
    have hy_tor : (l : ℤ) ^ (N + m) • y.1 = 0 := by
      have hx_eq : (l : ℤ) ^ N • y.1 = x.1 := congrArg Subtype.val hy
      have hxm' : (l : ℤ) ^ m • x.1 = 0 := congrArg (fun z : D => z.1.1) hxm
      rw [add_comm, pow_add, mul_smul, hx_eq, hxm']
    refine ⟨⟨y.1, hy_tor⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Subtype.val hy
  have hker : Nonempty (ψ.ker ≃ T N) := by
    refine ⟨{
      toFun := fun y => ⟨y.1.1, by
        have h : (l : ℤ) ^ N • y.1.1 = 0 := congrArg (fun z : Dm => z.1.1.1) y.2
        exact h⟩
      invFun := fun y => ⟨⟨y.1, by
        change (l : ℤ) ^ (N + m) • y.1 = 0
        rw [add_comm, pow_add, mul_smul, show (l : ℤ) ^ N • y.1 = 0 from y.2, smul_zero]⟩, by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        change (l : ℤ) ^ N • y.1 = 0
        exact y.2⟩
      left_inv := fun y => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun y => by apply Subtype.ext; rfl
    }⟩
  have hcard := nat_card_eq_mul_ker ψ hsurj
  rw [Nat.card_congr hker.some, torsion_card_mul_pow hN m] at hcard
  have hposN : 0 < Nat.card (T N) := (hN N le_rfl).1
  exact (Nat.eq_of_mul_eq_mul_right hposN hcard).symm

lemma divSubgroup_surj_mul_l {A : Type*} [AddCommGroup A] {l r N : ℕ} (hl : l.Prime)
    (hN : ∀ n ≥ N, 0 < Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n)) ∧
      Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ (n + 1))) =
        l ^ r * Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n))) (m : ℕ) :
    ∀ d : AddSubgroup.torsionBy (divSubgroup (A := A) l N) ((l : ℤ) ^ m),
      ∃ d' : AddSubgroup.torsionBy (divSubgroup (A := A) l N) ((l : ℤ) ^ (m + 1)),
        (l : ℤ) • d'.1 = d.1 := by
  let D := divSubgroup (A := A) l N
  let Dm := AddSubgroup.torsionBy D ((l : ℤ) ^ m)
  let Dm1 := AddSubgroup.torsionBy D ((l : ℤ) ^ (m + 1))
  let D1 := AddSubgroup.torsionBy D ((l : ℤ) ^ 1)
  let μ : Dm1 →+ Dm :=
    { toFun := fun d => ⟨(l : ℤ) • d.1, by
        change (l : ℤ) ^ m • ((l : ℤ) • d.1) = 0
        rw [← mul_smul, ← pow_succ]
        exact d.2⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun x y => by apply Subtype.ext; exact smul_add _ _ _ }
  have hker : Nonempty (μ.ker ≃ D1) := by
    refine ⟨{
      toFun := fun d => ⟨d.1.1, by
        have h : (l : ℤ) • d.1.1 = 0 := congrArg Subtype.val d.2
        change (l : ℤ) ^ 1 • d.1.1 = 0
        rw [pow_one]
        exact h⟩
      invFun := fun d => ⟨⟨d.1, by
        change (l : ℤ) ^ (m + 1) • d.1 = 0
        have h1 : (l : ℤ) • d.1 = 0 := by
          calc (l : ℤ) • d.1 = (l : ℤ) ^ 1 • d.1 := by rw [pow_one]
            _ = 0 := d.2
        rw [pow_succ, mul_smul, h1, smul_zero]⟩, by
        apply Subtype.ext
        calc (l : ℤ) • d.1 = (l : ℤ) ^ 1 • d.1 := by rw [pow_one]
          _ = 0 := d.2⟩
      left_inv := fun d => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun d => by apply Subtype.ext; rfl
    }⟩
  have hcard_range : Nat.card μ.range = l ^ (r * m) := by
    have hsurj : Function.Surjective μ.rangeRestrict := μ.rangeRestrict_surjective
    have hker_eq : μ.rangeRestrict.ker = μ.ker := by
      ext x
      change μ.rangeRestrict x = 0 ↔ μ x = 0
      exact Subtype.ext_iff
    have h1 := nat_card_eq_mul_ker μ.rangeRestrict hsurj
    rw [hker_eq, Nat.card_congr hker.some, divSubgroup_torsion_card hN (m + 1),
      divSubgroup_torsion_card hN 1] at h1
    simp only [mul_one] at h1
    have hlpos : 0 < l ^ r := pow_pos hl.pos r
    have hpow : l ^ (r * (m + 1)) = l ^ (r * m) * l ^ r := by
      rw [mul_add, mul_one, pow_add]
    rw [hpow] at h1
    exact (Nat.eq_of_mul_eq_mul_right hlpos h1).symm
  have hcard_Dm : Nat.card Dm = l ^ (r * m) := divSubgroup_torsion_card hN m
  have : Finite Dm := Nat.finite_of_card_ne_zero (by rw [hcard_Dm]; exact (pow_pos hl.pos _).ne')
  have hinj : Function.Injective (Subtype.val : μ.range → Dm) := Subtype.val_injective
  have hsurj_val : Function.Surjective (Subtype.val : μ.range → Dm) := by
    let : Fintype Dm := Fintype.ofFinite Dm
    let : Fintype μ.range := Fintype.ofFinite μ.range
    have hfc : Fintype.card μ.range = Fintype.card Dm := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_range, hcard_Dm]
    exact ((Fintype.bijective_iff_injective_and_card (Subtype.val : μ.range → Dm)).mpr
      ⟨hinj, hfc⟩).2
  intro d
  obtain ⟨⟨_, ⟨d', hd'⟩⟩, hval⟩ := hsurj_val d
  refine ⟨d', ?_⟩
  have := congrArg Subtype.val (hd'.trans hval)
  exact this

lemma divSubgroup_surj_mul_pow {A : Type*} [AddCommGroup A] {l r N : ℕ} (hl : l.Prime)
    (hN : ∀ n ≥ N, 0 < Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n)) ∧
      Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ (n + 1))) =
        l ^ r * Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n))) :
    ∀ (k m : ℕ) (d : AddSubgroup.torsionBy (divSubgroup (A := A) l N) ((l : ℤ) ^ m)),
      ∃ d' : AddSubgroup.torsionBy (divSubgroup (A := A) l N) ((l : ℤ) ^ (m + k)),
        (l : ℤ) ^ k • d'.1 = d.1 := by
  intro k
  induction k with
  | zero => intro m d; exact ⟨d, by simp⟩
  | succ k ih =>
    intro m d
    obtain ⟨d1, hd1⟩ := ih m d
    obtain ⟨d2, hd2⟩ := divSubgroup_surj_mul_l hl hN (m + k) d1
    refine ⟨d2, ?_⟩
    rw [pow_succ, mul_smul, hd2, hd1]

lemma finite_quotient_divSubgroup {A : Type*} [AddCommGroup A] {l r N : ℕ} (hl : l.Prime)
    (hN : ∀ n ≥ N, 0 < Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n)) ∧
      Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ (n + 1))) =
        l ^ r * Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n))) :
    Finite (primaryPart A l ⧸ divSubgroup (A := A) l N) := by
  let T := AddSubgroup.torsionBy A ((l : ℤ) ^ N)
  have : Finite T := Nat.finite_of_card_ne_zero (hN N le_rfl).1.ne'
  let qmap : T → (primaryPart A l ⧸ divSubgroup (A := A) l N) := fun y =>
    QuotientAddGroup.mk ⟨y.1, (mem_primaryPart_iff l y.1).mpr ⟨N, y.2⟩⟩
  have hsurj : Function.Surjective qmap := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨m, hm⟩ := (mem_primaryPart_iff l x.1).mp x.2
    let d : divSubgroup (A := A) l N := ⟨mulPowHom l N x, ⟨x, rfl⟩⟩
    have hd_tor : (l : ℤ) ^ m • d = 0 := by
      apply Subtype.ext; apply Subtype.ext
      change (l : ℤ) ^ m • ((l : ℤ) ^ N • x.1) = 0
      rw [← mul_smul, mul_comm, mul_smul, hm, smul_zero]
    obtain ⟨d', hd'⟩ := divSubgroup_surj_mul_pow hl hN N m ⟨d, hd_tor⟩
    have hdiff : (l : ℤ) ^ N • (x.1 - d'.1.1.1) = 0 := by
      have hd'eq : (l : ℤ) ^ N • d'.1.1.1 = (l : ℤ) ^ N • x.1 :=
        congrArg (fun z : divSubgroup (A := A) l N => z.1.1) hd'
      rw [smul_sub, hd'eq, sub_self]
    refine ⟨⟨x.1 - d'.1.1.1, hdiff⟩, ?_⟩
    dsimp [qmap]
    rw [QuotientAddGroup.eq]
    have hdiff_mem : x.1 - d'.1.1.1 ∈ primaryPart A l :=
      (mem_primaryPart_iff l _).mpr ⟨N, hdiff⟩
    have hneg : -(⟨x.1 - d'.1.1.1, hdiff_mem⟩ : primaryPart A l) + x = d'.1.1 := by
      apply Subtype.ext
      change -(x.1 - d'.1.1.1) + x.1 = d'.1.1.1
      abel
    rw [hneg]
    exact d'.1.2
  exact Finite.of_surjective qmap hsurj

noncomputable def towerAux {A : Type*} [AddCommGroup A] {l r N : ℕ} (hl : l.Prime)
    (hN : ∀ n ≥ N, 0 < Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n)) ∧
      Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ (n + 1))) =
        l ^ r * Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n)))
    (x1 : AddSubgroup.torsionBy (divSubgroup (A := A) l N) ((l : ℤ) ^ 1)) :
    ∀ m : ℕ, AddSubgroup.torsionBy (divSubgroup (A := A) l N) ((l : ℤ) ^ m)
  | 0 => 0
  | 1 => x1
  | m + 2 => Classical.choose (divSubgroup_surj_mul_l hl hN (m + 1) (towerAux hl hN x1 (m + 1)))

lemma towerAux_step {A : Type*} [AddCommGroup A] {l r N : ℕ} (hl : l.Prime)
    (hN : ∀ n ≥ N, 0 < Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n)) ∧
      Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ (n + 1))) =
        l ^ r * Nat.card (AddSubgroup.torsionBy A ((l : ℤ) ^ n)))
    (x1 : AddSubgroup.torsionBy (divSubgroup (A := A) l N) ((l : ℤ) ^ 1)) :
    ∀ m : ℕ, (l : ℤ) • (towerAux hl hN x1 (m + 1)).1 = (towerAux hl hN x1 m).1
  | 0 => (congrArg (fun k : ℤ => k • x1.1) (pow_one (l : ℤ))).symm.trans x1.2
  | m + 1 => Classical.choose_spec (divSubgroup_surj_mul_l hl hN (m + 1) (towerAux hl hN x1 (m + 1)))

end MO331481H4

theorem OMA.solution : OMA.R_mo_331481_R1.H4 := by
  classical
  intro A _ l r hl ⟨N, hN⟩
  let D := MO331481H4.divSubgroup (A := A) l N
  refine ⟨D, MO331481H4.finite_quotient_divSubgroup hl hN, ?_⟩
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  let D1 := AddSubgroup.torsionBy D ((l : ℤ) ^ 1)
  have htor1 : ∀ x : D1, (l : ℤ) • x = 0 := fun x => by
    apply Subtype.ext
    calc (l : ℤ) • x.1 = (l : ℤ) ^ 1 • x.1 := by rw [pow_one]
      _ = 0 := x.2
  let : Module (ZMod l) D1 := MO331481H4.zmodModuleOfTorsion hl htor1
  have hcard1 : Nat.card D1 = l ^ r := by
    have h := MO331481H4.divSubgroup_torsion_card hN 1
    rw [mul_one] at h
    exact h
  have : Finite D1 := Nat.finite_of_card_ne_zero (by rw [hcard1]; exact (pow_pos hl.pos r).ne')
  have : Module.Finite (ZMod l) D1 := Module.Finite.of_finite
  let b0 := Module.finBasis (ZMod l) D1
  have hfinrank : Module.finrank (ZMod l) D1 = r := by
    have h1 : Nat.card D1 = l ^ Module.finrank (ZMod l) D1 := by
      have he := Nat.card_congr b0.equivFun.toEquiv
      rw [he, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.pow_right_injective hl.two_le (h1.symm.trans hcard1)
  let b : Module.Basis (Fin r) (ZMod l) D1 := b0.reindex (finCongr hfinrank)
  let g (i : Fin r) (m : ℕ) : D := (MO331481H4.towerAux hl hN (b i) m).1
  have hg_tor (i : Fin r) (m : ℕ) : (l : ℤ) ^ m • g i m = 0 :=
    (MO331481H4.towerAux hl hN (b i) m).2
  have hg_step (i : Fin r) (m : ℕ) : (l : ℤ) • g i (m + 1) = g i m :=
    MO331481H4.towerAux_step hl hN (b i) m
  have hg_pow (i : Fin r) : ∀ (k m : ℕ), (l : ℤ) ^ k • g i (m + k) = g i m := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [pow_succ, mul_smul, ← add_assoc, hg_step i (m + k), ih m]
  have hrep : ∀ x : OMA.S_mo_331481.PruferGroup l,
      ∃ m : ℕ, ∃ a : ℤ, x.1 = MO331481H4.qmk ((a : ℚ) / (l ^ m : ℚ)) := by
    intro x
    obtain ⟨m, hm⟩ := (MO331481H4.mem_primaryPart_iff l x.1).mp x.2
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk'_surjective _ x.1
    rw [← hq, ← map_zsmul] at hm
    change MO331481H4.qmk ((l : ℤ) ^ m • q) = 0 at hm
    rw [MO331481H4.qmk_eq_zero] at hm
    obtain ⟨a, ha⟩ := hm
    change ((a : ℤ) : ℚ) = (l : ℤ) ^ m • q at ha
    rw [zsmul_eq_mul] at ha
    have hl0 : (l : ℚ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hl.ne_zero)
    refine ⟨m, a, ?_⟩
    rw [← hq]
    congr 1
    push_cast at ha
    field_simp [hl0]
    linarith
  have hwelldef (i : Fin r) {m₁ m₂ : ℕ} {a₁ a₂ : ℤ}
      (heq : MO331481H4.qmk ((a₁ : ℚ) / (l ^ m₁ : ℚ)) = MO331481H4.qmk ((a₂ : ℚ) / (l ^ m₂ : ℚ))) :
      a₁ • g i m₁ = a₂ • g i m₂ := by
    have haux : ∀ {n₁ n₂ : ℕ} {b₁ b₂ : ℤ}, n₁ ≤ n₂ →
        MO331481H4.qmk ((b₁ : ℚ) / (l ^ n₁ : ℚ)) = MO331481H4.qmk ((b₂ : ℚ) / (l ^ n₂ : ℚ)) →
        b₁ • g i n₁ = b₂ • g i n₂ := by
      intro n₁ n₂ b₁ b₂ hle h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      have hsub : MO331481H4.qmk ((b₁ : ℚ) / (l ^ n₁ : ℚ) - (b₂ : ℚ) / (l ^ (n₁ + k) : ℚ)) = 0 := by
        rw [map_sub, h, sub_self]
      rw [MO331481H4.qmk_eq_zero] at hsub
      obtain ⟨c, hc⟩ := hsub
      change (c : ℚ) = (b₁ : ℚ) / (l ^ n₁ : ℚ) - (b₂ : ℚ) / (l ^ (n₁ + k) : ℚ) at hc
      have hl1 : (l : ℚ) ^ n₁ ≠ 0 := pow_ne_zero n₁ (by exact_mod_cast hl.ne_zero)
      have hl2 : (l : ℚ) ^ (n₁ + k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hl.ne_zero)
      have hq : (b₁ : ℚ) * (l : ℚ) ^ k - (b₂ : ℚ) = (c : ℚ) * (l : ℚ) ^ (n₁ + k) := by
        rw [pow_add] at hc hl2 ⊢
        field_simp [hl1, pow_ne_zero k (by exact_mod_cast hl.ne_zero : (l : ℚ) ≠ 0)] at hc
        rw [← mul_assoc]
        exact hc.symm
      have hz : b₁ * (l : ℤ) ^ k - b₂ = c * (l : ℤ) ^ (n₁ + k) := by exact_mod_cast hq
      have h1 : b₁ • g i n₁ = (b₁ * (l : ℤ) ^ k) • g i (n₁ + k) := by
        rw [← hg_pow i k n₁, mul_smul]
      rw [h1, show b₁ * (l : ℤ) ^ k = b₂ + c * (l : ℤ) ^ (n₁ + k) by linarith,
        add_smul, mul_smul, hg_tor i (n₁ + k), smul_zero, add_zero]
    rcases le_total m₁ m₂ with hle | hle
    · exact haux hle heq
    · exact (haux hle heq.symm).symm
  let Φi (i : Fin r) : OMA.S_mo_331481.PruferGroup l →+ D :=
    { toFun := fun x =>
        let m := Classical.choose (hrep x)
        let a := Classical.choose (Classical.choose_spec (hrep x))
        a • g i m
      map_zero' := by
        have h0 : MO331481H4.qmk ((0 : ℤ) / (l ^ 0 : ℚ)) = (0 : OMA.S_mo_331481.PruferGroup l).1 := by
          simp [MO331481H4.qmk]
        have hspec := Classical.choose_spec (Classical.choose_spec (hrep 0))
        rw [hwelldef i (hspec.symm.trans h0.symm)]
        simp
      map_add' := fun x y => by
        set mx := Classical.choose (hrep x)
        set ax := Classical.choose (Classical.choose_spec (hrep x))
        have hx : x.1 = MO331481H4.qmk ((ax : ℚ) / (l ^ mx : ℚ)) :=
          Classical.choose_spec (Classical.choose_spec (hrep x))
        set my := Classical.choose (hrep y)
        set ay := Classical.choose (Classical.choose_spec (hrep y))
        have hy : y.1 = MO331481H4.qmk ((ay : ℚ) / (l ^ my : ℚ)) :=
          Classical.choose_spec (Classical.choose_spec (hrep y))
        let M := max mx my
        obtain ⟨kx, hkx⟩ := Nat.exists_eq_add_of_le (le_max_left mx my)
        obtain ⟨ky, hky⟩ := Nat.exists_eq_add_of_le (le_max_right mx my)
        have hxy : (x + y).1 =
            MO331481H4.qmk (((ax * (l : ℤ) ^ kx + ay * (l : ℤ) ^ ky : ℤ) : ℚ) / (l ^ M : ℚ)) := by
          change x.1 + y.1 = _
          rw [hx, hy, ← map_add]
          congr 1
          have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
          dsimp only [M]
          push_cast
          rw [← mul_div_mul_right (ax : ℚ) ((l : ℚ) ^ mx) (pow_ne_zero kx hl0),
            ← mul_div_mul_right (ay : ℚ) ((l : ℚ) ^ my) (pow_ne_zero ky hl0),
            ← pow_add, ← hkx, ← pow_add, ← hky, ← add_div]
        have hspec := Classical.choose_spec (Classical.choose_spec (hrep (x + y)))
        rw [hwelldef i (hspec.symm.trans hxy)]
        rw [add_smul, mul_smul, mul_smul]
        have hx' : (l : ℤ) ^ kx • g i M = g i mx := by dsimp only [M]; rw [hkx]; exact hg_pow i kx mx
        have hy' : (l : ℤ) ^ ky • g i M = g i my := by dsimp only [M]; rw [hky]; exact hg_pow i ky my
        rw [hx', hy'] }
  have hΦi_eval (i : Fin r) (x : OMA.S_mo_331481.PruferGroup l) (m : ℕ) (a : ℤ)
      (hx : x.1 = MO331481H4.qmk ((a : ℚ) / (l ^ m : ℚ))) : Φi i x = a • g i m :=
    hwelldef i ((Classical.choose_spec (Classical.choose_spec (hrep x))).symm.trans hx)
  let Φ : (Fin r → OMA.S_mo_331481.PruferGroup l) →+ D :=
    { toFun := fun v => ∑ i : Fin r, Φi i (v i)
      map_zero' := by simp
      map_add' := fun u v => by simp [Finset.sum_add_distrib] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hex_tor : ∃ m : ℕ, (l : ℤ) ^ m • v = 0 := by
      have hex_i : ∀ i : Fin r, ∃ m : ℕ, (l : ℤ) ^ m • v i = 0 := by
        intro i
        obtain ⟨m, hm⟩ := (MO331481H4.mem_primaryPart_iff l (v i).1).mp (v i).2
        exact ⟨m, Subtype.ext hm⟩
      choose mf hmf using hex_i
      refine ⟨Finset.univ.sup mf, ?_⟩
      ext i
      have hle : mf i ≤ Finset.univ.sup mf := Finset.le_sup (Finset.mem_univ i)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      change (l : ℤ) ^ (Finset.univ.sup mf) • (v i).1 = 0
      rw [hk, add_comm, pow_add, mul_smul]
      have hmi : (l : ℤ) ^ (mf i) • (v i).1 = 0 := congrArg Subtype.val (hmf i)
      rw [hmi, smul_zero]
    let m := Nat.find hex_tor
    have hm_spec : (l : ℤ) ^ m • v = 0 := Nat.find_spec hex_tor
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero, one_smul] at hm_spec
      exact hv0 hm_spec
    let w := (l : ℤ) ^ (m - 1) • v
    have hw_ne : w ≠ 0 := by
      have hlt : m - 1 < m := by omega
      exact Nat.find_min hex_tor hlt
    have hw_tor : (l : ℤ) • w = 0 := by
      dsimp [w]
      rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hm_pos]
      exact hm_spec
    have hΦw : Φ w = 0 := by
      dsimp [w]
      rw [map_zsmul, hv, smul_zero]
    have hw_rep : ∀ i : Fin r, ∃ a : ℤ, (w i).1 = MO331481H4.qmk ((a : ℚ) / (l : ℚ)) := by
      intro i
      obtain ⟨q, hq⟩ := QuotientAddGroup.mk'_surjective _ (w i).1
      have h0 : (l : ℤ) • MO331481H4.qmk q = 0 := by
        rw [hq]
        exact congrArg (fun u : Fin r → OMA.S_mo_331481.PruferGroup l => (u i).1) hw_tor
      rw [← map_zsmul, MO331481H4.qmk_eq_zero] at h0
      obtain ⟨a, ha⟩ := h0
      change (a : ℚ) = (l : ℤ) • q at ha
      rw [zsmul_eq_mul] at ha
      have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
      refine ⟨a, ?_⟩
      rw [← hq]
      congr 1
      push_cast at ha
      field_simp [hl0]
      linarith
    choose aw haw using hw_rep
    have hsum1 : ∑ i : Fin r, ((aw i : ZMod l) • b i) = 0 := by
      apply Subtype.ext
      have hval : (∑ i : Fin r, ((aw i : ZMod l) • b i) : D1).1 = ∑ i : Fin r, Φi i (w i) := by
        change D1.subtype (∑ i : Fin r, ((aw i : ZMod l) • b i)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hΦi_eval i (w i) 1 (aw i) (by simpa using haw i)]
        have hzm : ((aw i : ZMod l) • b i) = (aw i) • b i :=
          MO331481H4.zmod_val_nsmul_eq_zsmul l htor1 (aw i) (b i)
        have hzm' := congrArg Subtype.val hzm
        simpa [g, MO331481H4.towerAux] using hzm'
      rw [hval]
      exact hΦw
    have hall0 : ∀ i : Fin r, (aw i : ZMod l) = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (aw i : ZMod l)) hsum1
    apply hw_ne
    funext i
    apply Subtype.ext
    change (w i).1 = 0
    rw [haw i, MO331481H4.qmk_eq_zero]
    have hdvd : (l : ℤ) ∣ aw i := (ZMod.intCast_zmod_eq_zero_iff_dvd (aw i) l).mp (hall0 i)
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, ?_⟩
    change (c : ℚ) = (aw i : ℚ) / (l : ℚ)
    have hcq : (aw i : ℚ) = (l : ℚ) * (c : ℚ) := by exact_mod_cast hc
    have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
    rw [hcq]
    field_simp [hl0]
  have hΦ_surj : Function.Surjective Φ := by
    intro d
    obtain ⟨m, hm⟩ := (MO331481H4.mem_primaryPart_iff l d.1.1).mp d.1.2
    let Pm := AddSubgroup.torsionBy (Fin r → OMA.S_mo_331481.PruferGroup l) ((l : ℤ) ^ m)
    let Dm := AddSubgroup.torsionBy D ((l : ℤ) ^ m)
    let Φm : Pm → Dm := fun v => ⟨Φ v.1, by
      change (l : ℤ) ^ m • Φ v.1 = 0
      rw [← map_zsmul, show (l : ℤ) ^ m • v.1 = 0 from v.2, map_zero]⟩
    have hΦm_inj : Function.Injective Φm := fun u v h => by
      apply Subtype.ext
      exact hΦ_inj (congrArg Subtype.val h)
    have hcard_Dm : Nat.card Dm = l ^ (r * m) := MO331481H4.divSubgroup_torsion_card hN m
    have hcard_Pm : Nat.card Pm = l ^ (r * m) := by
      let Tm := AddSubgroup.torsionBy (OMA.S_mo_331481.PruferGroup l) ((l : ℤ) ^ m)
      have hcard_Tm : Nat.card Tm = l ^ m := MO331481H4.prufer_torsion_card hl m
      have : Finite Tm := Nat.finite_of_card_ne_zero (by rw [hcard_Tm]; exact (pow_pos hl.pos m).ne')
      let : Fintype Tm := Fintype.ofFinite Tm
      let e : Pm ≃ (Fin r → Tm) :=
        { toFun := fun v i => ⟨v.1 i, congrFun v.2 i⟩
          invFun := fun f => ⟨fun i => (f i).1, funext fun i => (f i).2⟩
          left_inv := fun v => by apply Subtype.ext; rfl
          right_inv := fun f => by funext i; apply Subtype.ext; rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, hcard_Tm, ← pow_mul, mul_comm]
    have : Finite Dm := Nat.finite_of_card_ne_zero (by rw [hcard_Dm]; exact (pow_pos hl.pos _).ne')
    have : Finite Pm := Nat.finite_of_card_ne_zero (by rw [hcard_Pm]; exact (pow_pos hl.pos _).ne')
    let : Fintype Dm := Fintype.ofFinite Dm
    let : Fintype Pm := Fintype.ofFinite Pm
    have hfc : Fintype.card Pm = Fintype.card Dm := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_Pm, hcard_Dm]
    have hΦm_surj : Function.Surjective Φm :=
      ((Fintype.bijective_iff_injective_and_card Φm).mpr ⟨hΦm_inj, hfc⟩).2
    have hd_mem : d ∈ Dm := by
      change (l : ℤ) ^ m • d = 0
      apply Subtype.ext; apply Subtype.ext
      exact hm
    obtain ⟨v, hv⟩ := hΦm_surj ⟨d, hd_mem⟩
    exact ⟨v.1, congrArg Subtype.val hv⟩
  exact ⟨(AddEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm⟩
