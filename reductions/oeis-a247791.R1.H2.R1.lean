import OMAReductions.R_oeis_a247791_R1

/-!
# Reduction oeis-a247791.R1.H2.R1: `σ(2q - 1)` is a prime power of a special shape

The step `H2` treats a prime `q` with `2q - 1` a square and `X = σ(σ(2q - 1))` prime, and asks
that `X = 2^m - 1`. Write `Y = σ(2q - 1)`.

* `σ(Y)` prime forces `Y = r^e` to be a prime power with `e ≥ 1`, since `σ` is multiplicative.
* If `r = 2`, then `X = σ(2^e) = 2^(e+1) - 1`, and we are done.
* If `r` is odd: `σ(r) = r + 1` is even, so `e ≥ 2`. Write `S(n) = 1 + r + ... + r^(n-1)`, so
  `X = S(e + 1)`. If `e + 1 = c * d` with `c, d ≥ 2`, then `S(c * d)` factors, so `e + 1` is
  prime. If moreover `r ≡ 1 (mod e + 1)`, then `e + 1 ∣ S(e + 1)` and `S(e + 1) > e + 1`.

What is left is `r` odd, `e + 1` prime and `r % (e + 1) ≠ 1`. We split it into `e = 2` (H1) and
`e ≥ 4` (H2). The case `e = 3` cannot occur, since `4` is not prime.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a247791_R1_H2_R1

open ArithmeticFunction

/-- `σ(2q - 1) = r^2` with `r` an odd prime and `r % 3 ≠ 1`. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → IsSquare (2 * q - 1) → r.Prime → r ≠ 2 → r % 3 ≠ 1 →
    sigma 1 (2 * q - 1) = r ^ 2 → (sigma 1 (r ^ 2)).Prime → ∃ m : ℕ, sigma 1 (r ^ 2) = 2 ^ m - 1

/-- `σ(2q - 1) = r^e` with `r` an odd prime, `e ≥ 4`, `e + 1` prime and `r % (e + 1) ≠ 1`. -/
def H2 : Prop :=
  ∀ q r e : ℕ, q.Prime → IsSquare (2 * q - 1) → r.Prime → r ≠ 2 → 4 ≤ e → (e + 1).Prime →
    r % (e + 1) ≠ 1 → sigma 1 (2 * q - 1) = r ^ e → (sigma 1 (r ^ e)).Prime →
    ∃ m : ℕ, sigma 1 (r ^ e) = 2 ^ m - 1

lemma sigma_eq_one' {m : ℕ} (h : sigma 1 m = 1) : m = 1 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · rw [sigma_one_apply] at h
      simp at h
    · rfl
  · exfalso
    have h1 : 1 ∈ m.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hm
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
    have := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) h1
    omega

lemma ppow_of_sigma_prime {n : ℕ} (hs : (sigma 1 n).Prime) :
    ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ n = p ^ e := by
  have hn : n ≠ 0 := by
    rintro rfl
    rw [sigma_one_apply] at hs
    simp at hs
    exact Nat.not_prime_zero hs
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [sigma_one_apply] at hs
    simp at hs
    exact Nat.not_prime_one hs
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn n.minFac hp.one_lt.ne'
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exfalso
      rw [h, pow_zero, one_mul] at hnm
      exact hm (hnm ▸ Nat.minFac_dvd n)
    · exact h
  have hcop : Nat.Coprime (n.minFac ^ e) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop] at hs
  rcases Nat.prime_mul_iff.1 hs with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨n.minFac, e, hp, he, by rw [sigma_eq_one' h, mul_one] at hnm; exact hnm⟩
  · exfalso
    have h1 := sigma_eq_one' h
    have : n.minFac ^ e ≥ n.minFac ^ 1 := Nat.pow_le_pow_right hp.pos he
    have := hp.two_le
    rw [pow_one] at *
    omega


lemma sigma_two_pow (e : ℕ) : sigma 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih]
    ring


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

theorem main : H1 → H2 → OMA.R_oeis_a247791_R1.H2 := by
  intro h1 h2 q hq hsq hX
  simp only [← sigma_one_apply] at hX ⊢
  obtain ⟨r, e, hr, he, hre⟩ := ppow_of_sigma_prime hX
  rw [hre] at hX ⊢
  obtain ⟨hre2, hep, hrm⟩ := shape r e hr he hX
  by_cases hr2 : r = 2
  · subst hr2
    exact ⟨e + 1, by have := sigma_two_pow e; omega⟩
  · have he2 : 2 ≤ e := hre2.resolve_left hr2
    rcases (by omega : e = 2 ∨ e = 3 ∨ 4 ≤ e) with h | h | h
    · subst h
      exact h1 q r hq hsq hr hr2 (hrm le_rfl) hre hX
    · subst h
      exact absurd hep (by norm_num)
    · exact h2 q r e hq hsq hr hr2 h hep (hrm he2) hre hX

end OMA.R_oeis_a247791_R1_H2_R1
