import OMAReductions.R_oeis_a074386_R1

/-!
# Reduction oeis-a074386.R1.H2.R1: two prime powers with the same prime `σ`, of a special shape

The step `H2` says: if `p ≠ q` are primes and `σ(p^v) = σ(q^w) = r` is prime (`v, w ≥ 1`), then
`p^v q^w = 400`. For a prime power `q^a` with `σ(q^a)` prime, write
`S(n) = 1 + q + ... + q^(n-1)`, so `σ(q^a) = S(a + 1)`.

* If `a + 1 = c * d` with `c, d ≥ 2`, then `S(c * d) = S(c) * (1 + q^c + ... + q^(c(d-1)))` is
  composite. So `a + 1` is prime.
* If `a ≥ 2` and `q ≡ 1 (mod a + 1)`, then `a + 1 ∣ S(a + 1)` and `S(a + 1) > a + 1`.
* `σ(q) = q + 1` is prime only for `q = 2`. So an odd prime needs `a ≥ 2`.

What is left: one prime is `2` (H1, the Mersenne case `σ(q^v) = 2^(w+1) - 1`), or both primes are
odd with the constraints above (H2). The pair `(p, q)` is symmetric, so H1 assumes the odd prime
comes first.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a074386_R1_H2_R1

open ArithmeticFunction

/-- One of the primes is `2`. -/
def H1 : Prop :=
  ∀ q v w : ℕ, q.Prime → q ≠ 2 → 2 ≤ v → (v + 1).Prime → q % (v + 1) ≠ 1 → 1 ≤ w →
    (w + 1).Prime → (sigma 1 (q ^ v)).Prime → sigma 1 (q ^ v) = sigma 1 (2 ^ w) →
    q ^ v * 2 ^ w = 400

/-- Two distinct odd primes. -/
def H2 : Prop :=
  ∀ p q v w : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ≠ q → 2 ≤ v → 2 ≤ w →
    (v + 1).Prime → (w + 1).Prime → p % (v + 1) ≠ 1 → q % (w + 1) ≠ 1 →
    (sigma 1 (p ^ v)).Prime → sigma 1 (p ^ v) = sigma 1 (q ^ w) → p ^ v * q ^ w = 400

lemma geom_mul (q a b : ℕ) : ∑ i ∈ Finset.range (a * b), q ^ i =
    (∑ i ∈ Finset.range a, q ^ i) * ∑ j ∈ Finset.range b, (q ^ a) ^ j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [pow_add, ← pow_mul]
    ring

lemma two_le_geom (q n : ℕ) (hq : 1 ≤ q) (hn : 2 ≤ n) : 2 ≤ ∑ i ∈ Finset.range n, q ^ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have : 1 ≤ q ^ (m + 1) := Nat.one_le_pow _ _ hq
  have : 1 ≤ q ^ m := Nat.one_le_pow _ _ hq
  have : q ^ m ≤ ∑ i ∈ Finset.range m, q ^ i + q ^ m := Nat.le_add_left _ _
  omega

lemma composite_case (q e : ℕ) (hq : 2 ≤ q) (he : 2 ≤ e) (hp : ¬ (e + 1).Prime) :
    ¬ (∑ i ∈ Finset.range (e + 1), q ^ i).Prime := by
  have h2 : 2 ≤ e + 1 := by omega
  set a := (e + 1).minFac with ha
  have ha2 : 2 ≤ a := (Nat.minFac_prime (by omega)).two_le
  have halt : a < e + 1 := (Nat.not_prime_iff_minFac_lt h2).1 hp
  obtain ⟨b, hb⟩ := Nat.minFac_dvd (e + 1)
  rw [← ha] at hb
  have hb2 : 2 ≤ b := by
    by_contra hc
    interval_cases b <;> omega
  rw [hb, geom_mul]
  apply Nat.not_prime_mul
  · have := two_le_geom q a (by omega) ha2
    omega
  · have := two_le_geom (q ^ a) b (Nat.one_le_pow _ _ (by omega)) hb2
    omega

lemma one_mod_case (q p : ℕ) (hp : p.Prime) (hqp : q % p = 1) (hq : 2 ≤ q) :
    ¬ (∑ i ∈ Finset.range p, q ^ i).Prime := by
  have hdvd : p ∣ ∑ i ∈ Finset.range p, q ^ i := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hq1 : (q : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, hqp, Nat.cast_one]
    push_cast
    simp [hq1]
  have hqgt : p < q := by
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.mp hc) with h | h
    · rw [Nat.mod_eq_of_lt h] at hqp
      omega
    · subst h
      simp at hqp
  intro hS
  have hp2 := hp.two_le
  rcases hS.eq_one_or_self_of_dvd p hdvd with h | h
  · omega
  · have : 1 + q ≤ ∑ i ∈ Finset.range p, q ^ i := by
      obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have : q ≤ q ^ (m + 1) := by
        calc q = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
      have : q ^ m ≤ ∑ i ∈ Finset.range m, q ^ i + q ^ m := Nat.le_add_left _ _
      omega
    omega

/-- Shape of a prime power `q^a` with `σ(q^a)` prime. -/
lemma shape (q a : ℕ) (hq : q.Prime) (ha : 1 ≤ a) (hs : (sigma 1 (q ^ a)).Prime) :
    (q = 2 ∨ 2 ≤ a) ∧ (a + 1).Prime ∧ (2 ≤ a → q % (a + 1) ≠ 1) := by
  have hq2 := hq.two_le
  have hsig : sigma 1 (q ^ a) = ∑ i ∈ Finset.range (a + 1), q ^ i :=
    sigma_one_apply_prime_pow hq
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    have hq2' : q ≠ 2 := fun h => hc (Or.inl h)
    have ha1 : a = 1 := by
      by_contra h
      exact hc (Or.inr (by omega))
    subst ha1
    rw [hsig] at hs
    simp [Finset.sum_range_succ] at hs
    rcases hq.eq_two_or_odd with h | h
    · exact hq2' h
    · have : 2 ∣ 1 + q := by omega
      rcases hs.eq_one_or_self_of_dvd 2 this with h' | h'
      · omega
      · omega
  · by_contra hc
    rcases Nat.lt_or_ge a 2 with h | h
    · have : a = 1 := by omega
      subst this
      exact hc Nat.prime_two
    · rw [hsig] at hs
      exact composite_case q a hq2 h hc hs
  · intro h hm
    rw [hsig] at hs
    have hp : (a + 1).Prime := by
      by_contra hc
      exact composite_case q a hq2 h hc hs
    exact one_mod_case q (a + 1) hp hm hq2 hs

theorem main : H1 → H2 → OMA.R_oeis_a074386_R1.H2 := by
  intro h1 h2 p q v w r hp hq hpq hv hw hr hsp hsq
  have hP : (sigma 1 (p ^ v)).Prime := hsp ▸ hr
  have hQ : (sigma 1 (q ^ w)).Prime := hsq ▸ hr
  have heq : sigma 1 (p ^ v) = sigma 1 (q ^ w) := hsp.trans hsq.symm
  obtain ⟨hpa, hvp, hpm⟩ := shape p v hp hv hP
  obtain ⟨hqa, hwp, hqm⟩ := shape q w hq hw hQ
  by_cases hp2 : p = 2
  · subst hp2
    have hq2 : q ≠ 2 := fun h => hpq h.symm
    have hw2 : 2 ≤ w := hqa.resolve_left hq2
    rw [mul_comm]
    exact h1 q w v hq hq2 hw2 hwp (hqm hw2) hv hvp hQ heq.symm
  · have hv2 : 2 ≤ v := hpa.resolve_left hp2
    by_cases hq2 : q = 2
    · subst hq2
      exact h1 p v w hp hp2 hv2 hvp (hpm hv2) hw hwp hP heq
    · have hw2 : 2 ≤ w := hqa.resolve_left hq2
      exact h2 p q v w hp hq hp2 hq2 hpq hv2 hw2 hvp hwp (hpm hv2) (hqm hw2) hP heq

end OMA.R_oeis_a074386_R1_H2_R1
