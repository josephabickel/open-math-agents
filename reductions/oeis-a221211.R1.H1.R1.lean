import OMAReductions.R_oeis_a221211_R1

/-!
# Reduction oeis-a221211.R1.H1.R1: prime exponents, Euler's factor, and a small sieve

The step `H1` asks that only finitely many `k ≡ 7 (mod 12)` make both the Mersenne number
`2^k - 1` and `2^k + 3` prime.

* If `2^k - 1` is prime then `k` is prime (`Nat.prime_of_pow_sub_one_prime`), so every composite
  exponent is eliminated.
* `k ≡ 7 (mod 12)` gives `k ≡ 3 (mod 4)`. If `q = 2k + 1` is also prime then `q ≡ 7 (mod 8)`,
  so `2` is a square modulo `q` and Euler's criterion gives `2^k ≡ 1 (mod q)`, i.e.
  `q ∣ 2^k - 1` with `q < 2^k - 1`: a contradiction (Euler's factor of Mersenne numbers).
  So `2k + 1` is composite.
* A sieve on `2^k + 3` (orders of `2` are `10, 48, 28, 52`):
  `11 ∣ 2^k + 3` when `k % 10 = 3`, `97 ∣ 2^k + 3` when `k % 48 = 43`,
  `29 ∣ 2^k + 3` when `k % 28 = 19`, `53 ∣ 2^k + 3` when `k % 52 = 43`.
  Within `k ≡ 7 (mod 12)` these are `k % 5 = 3`, `k % 16 = 11`, `k % 7 = 5`, `k % 13 = 4`.

The exponents `k ≤ 6` are set aside (`k = 7` gives the pair `127, 131` and stays in `H2`).
The remainder is split by `k mod 5 ∈ {1, 2, 4}` (`k mod 5 = 0` would force `k = 5`).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a221211_R1_H1_R1

/-- Prime exponents `k ≡ 7 (mod 12)`, `k ≡ 1 (mod 5)`, with `2k + 1` composite, passing the sieve. -/
def H1 : Prop :=
  {k : ℕ | (k.Prime ∧ k % 12 = 7 ∧ k % 5 = 1 ∧ ¬ (2 * k + 1).Prime ∧
      (k % 16 ≠ 11 ∧ k % 7 ≠ 5 ∧ k % 13 ≠ 4)) ∧
    (2 ^ k - 1).Prime ∧ (2 ^ k + 3).Prime}.Finite

/-- Prime exponents `k ≡ 7 (mod 12)`, `k ≡ 2 (mod 5)`, with `2k + 1` composite, passing the sieve. -/
def H2 : Prop :=
  {k : ℕ | (k.Prime ∧ k % 12 = 7 ∧ k % 5 = 2 ∧ ¬ (2 * k + 1).Prime ∧
      (k % 16 ≠ 11 ∧ k % 7 ≠ 5 ∧ k % 13 ≠ 4)) ∧
    (2 ^ k - 1).Prime ∧ (2 ^ k + 3).Prime}.Finite

/-- Prime exponents `k ≡ 7 (mod 12)`, `k ≡ 4 (mod 5)`, with `2k + 1` composite, passing the sieve. -/
def H3 : Prop :=
  {k : ℕ | (k.Prime ∧ k % 12 = 7 ∧ k % 5 = 4 ∧ ¬ (2 * k + 1).Prime ∧
      (k % 16 ≠ 11 ∧ k % 7 ≠ 5 ∧ k % 13 ≠ 4)) ∧
    (2 ^ k - 1).Prime ∧ (2 ^ k + 3).Prime}.Finite

lemma pow_mod_of {p o : ℕ} (h0 : 2 ^ o ≡ 1 [MOD p]) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % o) % p := by
  have h := (h0.pow (k / o)).mul_right (2 ^ (k % o))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma not_prime_of_dvd {n p : ℕ} (hn : n.Prime) (hd : p ∣ n) (h1 : 1 < p) (h2 : p < n) :
    False := by
  rcases hn.eq_one_or_self_of_dvd p hd with h | h <;> omega

/-- Euler: if `k ≡ 3 (mod 4)` and `q = 2k + 1` is prime, then `q ∣ 2^k - 1`. -/
lemma euler_factor {k : ℕ} (hk : k % 4 = 3) (hq : (2 * k + 1).Prime) :
    (2 * k + 1) ∣ 2 ^ k - 1 := by
  have := Fact.mk hq
  have h2 : 2 * k + 1 ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod (2 * k + 1)) :=
    (ZMod.exists_sq_eq_two_iff h2).2 (Or.inr (by omega))
  have hne : (2 : ZMod (2 * k + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * k + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have he := (ZMod.euler_criterion (2 * k + 1) hne).1 hsq
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv] at he
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]
  push_cast
  rw [he, sub_self]

lemma lin_bound (k : ℕ) (hk : 5 ≤ k) : 2 * k + 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a221211_R1.H1 := by
  intro h1 h2 h3
  refine ((Set.finite_le_nat 6).union (h1.union (h2.union h3))).subset ?_
  intro k hk
  obtain ⟨hr, hp, hq⟩ := hk
  by_cases hk6 : k ≤ 6
  · exact Or.inl hk6
  right
  have hkp : k.Prime := (Nat.prime_of_pow_sub_one_prime (by omega) hp).2
  have hbig : 128 ≤ 2 ^ k :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ k))
  have hlin : 2 * k + 1 < 2 ^ k - 1 := by
    have := lin_bound k (by omega)
    omega
  have m11 := pow_mod_of (p := 11) (o := 10) (by norm_num [Nat.ModEq]) k
  have m97 := pow_mod_of (p := 97) (o := 48) (by norm_num [Nat.ModEq]) k
  have m29 := pow_mod_of (p := 29) (o := 28) (by norm_num [Nat.ModEq]) k
  have m53 := pow_mod_of (p := 53) (o := 52) (by norm_num [Nat.ModEq]) k
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ k := ⟨_, rfl⟩
  have hq' := hq
  rw [← hX] at hq' hbig m11 m97 m29 m53
  have h5 : k % 5 ≠ 3 := by
    intro h
    rw [show k % 10 = 3 by omega] at m11; norm_num at m11
    exact not_prime_of_dvd hq' (p := 11) (by omega) (by norm_num) (by omega)
  have hS : k % 16 ≠ 11 ∧ k % 7 ≠ 5 ∧ k % 13 ≠ 4 := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [show k % 48 = 43 by omega] at m97; norm_num at m97
      exact not_prime_of_dvd hq' (p := 97) (by omega) (by norm_num) (by omega)
    · rw [show k % 28 = 19 by omega] at m29; norm_num at m29
      exact not_prime_of_dvd hq' (p := 29) (by omega) (by norm_num) (by omega)
    · rw [show k % 52 = 43 by omega] at m53; norm_num at m53
      exact not_prime_of_dvd hq' (p := 53) (by omega) (by norm_num) (by omega)
  have hE : ¬ (2 * k + 1).Prime := fun h2k =>
    not_prime_of_dvd hp (euler_factor (by omega) h2k) (by omega) hlin
  have h50 : k % 5 ≠ 0 := by
    intro h
    have h5d : 5 ∣ k := Nat.dvd_of_mod_eq_zero h
    rcases hkp.eq_one_or_self_of_dvd 5 h5d with h' | h' <;> omega
  rcases (by omega : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 4) with h | h | h
  · exact Or.inl ⟨⟨hkp, hr, h, hE, hS⟩, hp, hq⟩
  · exact Or.inr (Or.inl ⟨⟨hkp, hr, h, hE, hS⟩, hp, hq⟩)
  · exact Or.inr (Or.inr ⟨⟨hkp, hr, h, hE, hS⟩, hp, hq⟩)

end OMA.R_oeis_a221211_R1_H1_R1
