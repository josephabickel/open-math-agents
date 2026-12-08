import OMAReductions.R_oeis_a281369_R1

-- Step oeis-a281369.R1.H3: hypothesis H3 of reduction oeis-a281369.R1
-- Credit: @josephabickel
-- H3 := (∀ n : ℕ, 1 ≤ n → 1 ≤ t n) ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → t i = t j → i = j

namespace OeisA281369H3

open OMA.S_oeis_a281369

private lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma prime_sq_not_dvd_prod_primes :
    ∀ (s : Finset ℕ), (∀ q ∈ s, q.Prime) → ∀ p : ℕ, p.Prime → ¬ (p * p ∣ ∏ q ∈ s, q) := by
  intro s hs p hp hpp
  have hp_dvd : p ∣ ∏ q ∈ s, q := dvd_trans ⟨p, rfl⟩ hpp
  obtain ⟨q, hqs, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hp_dvd
  have hq : q.Prime := hs q hqs
  have hpeq : p = q := ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)
  subst hpeq
  have hmul : ∏ r ∈ s, r = p * ∏ r ∈ s.erase p, r := (Finset.mul_prod_erase s id hqs).symm
  rw [hmul] at hpp
  have hp_dvd_rest : p ∣ ∏ r ∈ s.erase p, r := (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
  obtain ⟨r, hrs, hpr⟩ := (hp.prime.dvd_finsetProd_iff id).mp hp_dvd_rest
  have hr_mem : r ∈ s := Finset.mem_of_mem_erase hrs
  have hr_ne : r ≠ p := (Finset.mem_erase.mp hrs).1
  have hpeqr : p = r := (Nat.prime_dvd_prime_iff_eq hp (hs r hr_mem)).mp hpr
  exact hr_ne hpeqr.symm

private lemma coprime_gcd_div_rad (a b : ℕ) :
    Nat.Coprime (Nat.gcd (rad a) (rad b)) (rad a / Nat.gcd (rad a) (rad b)) := by
  set w := Nat.gcd (rad a) (rad b)
  set m := rad a / w
  have hw_dvd : w ∣ rad a := Nat.gcd_dvd_left _ _
  have hwm : w * m = rad a := Nat.mul_div_cancel' hw_dvd
  by_contra hnc
  have hne : Nat.gcd w m ≠ 1 := hnc
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpw : p ∣ w := dvd_trans hpd (Nat.gcd_dvd_left w m)
  have hpm : p ∣ m := dvd_trans hpd (Nat.gcd_dvd_right w m)
  have hpp : p * p ∣ rad a := by
    rw [← hwm]
    exact mul_dvd_mul hpw hpm
  exact prime_sq_not_dvd_prod_primes a.primeFactors
    (fun q hq => Nat.prime_of_mem_primeFactors hq) p hp hpp

private lemma le_foldr_max (l : List ℕ) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hxt
    · exact le_max_left _ _
    · exact (ih x hxt).trans (le_max_right _ _)

private lemma coprime_mul_add_one (w c : ℕ) : Nat.Coprime w (w * c + 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h1 : Nat.gcd w (w * c + 1) ∣ w := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd w (w * c + 1) ∣ w * c + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd w (w * c + 1) ∣ w * c := dvd_mul_of_dvd_left h1 c
  exact (Nat.dvd_add_right h3).mp h2

private lemma next_set_nonempty (l : List ℕ) :
    {k | 0 < k ∧
      (rad (l.getD 0 1) / Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) ∣ k ∧
      k ∉ l ∧
      Nat.Coprime (Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) k}.Nonempty := by
  set w := Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))
  set m := rad (l.getD 0 1) / w
  have hrpos : 0 < rad (l.getD 0 1) := rad_pos _
  have hwpos : 0 < w := Nat.gcd_pos_of_pos_left _ hrpos
  have hwm : w * m = rad (l.getD 0 1) := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hwm
    exact (Nat.ne_of_gt hrpos) hwm.symm
  have hcop_wm : Nat.Coprime w m := coprime_gcd_div_rad _ _
  set M := l.foldr max 0
  refine ⟨m * (w * (M + 1) + 1), ?_, ⟨w * (M + 1) + 1, rfl⟩, ?_, ?_⟩
  · exact Nat.mul_pos hmpos (by omega)
  · intro hmem
    have hle : m * (w * (M + 1) + 1) ≤ M := le_foldr_max l _ hmem
    have h1 : 1 * (1 * (M + 1) + 1) ≤ m * (w * (M + 1) + 1) := by
      apply Nat.mul_le_mul hmpos
      have : 1 * (M + 1) ≤ w * (M + 1) := Nat.mul_le_mul_right (M + 1) hwpos
      omega
    omega
  · exact hcop_wm.mul_right (coprime_mul_add_one w (M + 1))

private lemma next_pos (l : List ℕ) : 1 ≤ next l := by
  unfold next
  exact (Nat.sInf_mem (next_set_nonempty l)).1

private lemma next_not_mem (l : List ℕ) : next l ∉ l := by
  unfold next
  exact (Nat.sInf_mem (next_set_nonempty l)).2.2.1

private lemma terms_props : ∀ k : ℕ,
    (terms k).length = k + 2 ∧ (∀ x ∈ terms k, 1 ≤ x) ∧ (terms k).Nodup := by
  intro k
  induction k with
  | zero =>
    refine ⟨rfl, ?_, by decide⟩
    intro x hx
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  | succ k ih =>
    rcases ih with ⟨hlen, hpos, hnodup⟩
    refine ⟨by simp [terms, hlen], ?_, ?_⟩
    · intro x hx
      simp only [terms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact next_pos (terms k)
      · exact hpos x hx
    · exact List.nodup_cons.mpr ⟨next_not_mem (terms k), hnodup⟩

private lemma reverse_getD_succ (k idx : ℕ) (hidx : idx < (terms k).length) :
    (terms (k + 1)).reverse.getD idx 0 = (terms k).reverse.getD idx 0 := by
  have hrev : (terms (k + 1)).reverse = (terms k).reverse ++ [next (terms k)] := by
    simp [terms]
  rw [hrev, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have hlt : idx < (terms k).reverse.length := by simpa using hidx
  rw [List.getElem?_append_left hlt]

private lemma reverse_getD_le (i j idx : ℕ) (hij : i ≤ j) (hidx : idx < (terms i).length) :
    (terms j).reverse.getD idx 0 = (terms i).reverse.getD idx 0 := by
  induction hij with
  | refl => rfl
  | @step m hm ih =>
    have hlt : idx < (terms m).length := by
      have h1 := (terms_props i).1
      have h2 := (terms_props m).1
      have hle : i ≤ m := hm
      omega
    rw [reverse_getD_succ m idx hlt, ih]

private lemma t_eq_getElem (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    t n = (terms m).reverse[n - 1]'(by have := (terms_props m).1; simp [this]; omega) := by
  unfold t
  have hlt_n : n - 1 < (terms n).length := by have := (terms_props n).1; omega
  have hlt_m : n - 1 < (terms m).reverse.length := by have := (terms_props m).1; simp [this]; omega
  rw [← reverse_getD_le n m (n - 1) hnm hlt_n]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, Option.getD_some]

end OeisA281369H3

theorem OMA.solution : OMA.R_oeis_a281369_R1.H3 := by
  constructor
  · intro n hn
    rw [OeisA281369H3.t_eq_getElem n n hn le_rfl]
    have hmem : (OMA.S_oeis_a281369.terms n).reverse[n - 1]'(by
        have := (OeisA281369H3.terms_props n).1; simp [this]; omega) ∈
        (OMA.S_oeis_a281369.terms n).reverse := List.getElem_mem _
    exact (OeisA281369H3.terms_props n).2.1 _ (List.mem_reverse.mp hmem)
  · intro i j hi hj heq
    set m := max i j
    have him : i ≤ m := le_max_left i j
    have hjm : j ≤ m := le_max_right i j
    rw [OeisA281369H3.t_eq_getElem i m hi him, OeisA281369H3.t_eq_getElem j m hj hjm] at heq
    have hnodup : (OMA.S_oeis_a281369.terms m).reverse.Nodup :=
      List.nodup_reverse.mpr (OeisA281369H3.terms_props m).2.2
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
