import OMAReductions.R_oeis_a220951_R1

/-!
# Reduction oeis-a220951.R1.H1.R1: prime exponents, Euler's factor, and a small sieve

The step `H1` asks that only finitely many `k ≡ 5, 11 (mod 12)` make both the Mersenne number
`2^k - 1` and `2^k + 5` prime.

* If `2^k - 1` is prime then `k` is prime (`Nat.prime_of_pow_sub_one_prime`).
* For `k ≡ 11 (mod 12)` we have `k ≡ 3 (mod 4)`. If `q = 2k + 1` is also prime then
  `q ≡ 7 (mod 8)`, `2` is a square modulo `q`, and Euler's criterion gives `q ∣ 2^k - 1`
  with `q < 2^k - 1`. So `2k + 1` is composite.
* A sieve on `2^k + 5` (the order of `2` modulo `p` in brackets):
  `11 ∣ 2^k + 5` when `k % 10 = 9` [10], `23` when `k % 11 = 6` [11],
  `37` when `k % 36 = 5` [36], `41` when `k % 20 = 17` [20],
  `59` when `k % 58 = 35` [58], `103` when `k % 51 = 29` [51].
  For odd `k` these are `k % 5 = 4`, `k % 11 = 6`, `k % 29 = 6`; for `k ≡ 5 (mod 12)` also
  `k % 36 = 5` and `k % 5 = 2`; for `k ≡ 11 (mod 12)` also `k % 17 = 12`.

The exponents `k ≤ 6` are set aside (`k = 5` gives the pair `31, 37`).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a220951_R1_H1_R1

/-- Prime exponents `k ≡ 5 (mod 12)` passing the sieve. -/
def H1 : Prop :=
  {k : ℕ | (k.Prime ∧ k % 12 = 5 ∧
      (k % 36 ≠ 5 ∧ k % 5 ≠ 2 ∧ k % 5 ≠ 4 ∧ k % 11 ≠ 6 ∧ k % 29 ≠ 6)) ∧
    (2 ^ k - 1).Prime ∧ (2 ^ k + 5).Prime}.Finite

/-- Prime exponents `k ≡ 11 (mod 12)` with `2k + 1` composite, passing the sieve. -/
def H2 : Prop :=
  {k : ℕ | (k.Prime ∧ k % 12 = 11 ∧ ¬ (2 * k + 1).Prime ∧
      (k % 5 ≠ 4 ∧ k % 11 ≠ 6 ∧ k % 29 ≠ 6 ∧ k % 17 ≠ 12)) ∧
    (2 ^ k - 1).Prime ∧ (2 ^ k + 5).Prime}.Finite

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

theorem main : H1 → H2 → OMA.R_oeis_a220951_R1.H1 := by
  intro h1 h2
  refine ((Set.finite_le_nat 6).union (h1.union h2)).subset ?_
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
  have m23 := pow_mod_of (p := 23) (o := 11) (by norm_num [Nat.ModEq]) k
  have m37 := pow_mod_of (p := 37) (o := 36) (by norm_num [Nat.ModEq]) k
  have m41 := pow_mod_of (p := 41) (o := 20) (by norm_num [Nat.ModEq]) k
  have m59 := pow_mod_of (p := 59) (o := 58) (by norm_num [Nat.ModEq]) k
  have m103 := pow_mod_of (p := 103) (o := 51) (by norm_num [Nat.ModEq]) k
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ k := ⟨_, rfl⟩
  have hq' := hq
  rw [← hX] at hq' hbig m11 m23 m37 m41 m59 m103
  have hodd : k % 2 = 1 := by omega
  have s11 : k % 5 ≠ 4 := fun h => by
    rw [show k % 10 = 9 by omega] at m11; norm_num at m11
    exact not_prime_of_dvd hq' (p := 11) (by omega) (by norm_num) (by omega)
  have s23 : k % 11 ≠ 6 := fun h => by
    rw [h] at m23; norm_num at m23
    exact not_prime_of_dvd hq' (p := 23) (by omega) (by norm_num) (by omega)
  have s59 : k % 29 ≠ 6 := fun h => by
    rw [show k % 58 = 35 by omega] at m59; norm_num at m59
    exact not_prime_of_dvd hq' (p := 59) (by omega) (by norm_num) (by omega)
  rcases hr with h | h
  · have s37 : k % 36 ≠ 5 := fun h' => by
      rw [h'] at m37; norm_num at m37
      exact not_prime_of_dvd hq' (p := 37) (by omega) (by norm_num) (by omega)
    have s41 : k % 5 ≠ 2 := fun h' => by
      rw [show k % 20 = 17 by omega] at m41; norm_num at m41
      exact not_prime_of_dvd hq' (p := 41) (by omega) (by norm_num) (by omega)
    exact Or.inl ⟨⟨hkp, h, s37, s41, s11, s23, s59⟩, hp, hq⟩
  · have s103 : k % 17 ≠ 12 := fun h' => by
      rw [show k % 51 = 29 by omega] at m103; norm_num at m103
      exact not_prime_of_dvd hq' (p := 103) (by omega) (by norm_num) (by omega)
    have hE : ¬ (2 * k + 1).Prime := fun h2k =>
      not_prime_of_dvd hp (euler_factor (by omega) h2k) (by omega) hlin
    exact Or.inr ⟨⟨hkp, h, hE, s11, s23, s59, s103⟩, hp, hq⟩

end OMA.R_oeis_a220951_R1_H1_R1
