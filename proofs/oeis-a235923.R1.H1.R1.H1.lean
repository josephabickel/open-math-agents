import OMAReductions.R_oeis_a235923_R1_H1_R1
import Mathlib.NumberTheory.Bertrand

-- Step oeis-a235923.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a235923.R1.H1.R1
-- Credit: @josephabickel

namespace OMA.P_oeis_a235923_R1_H1_R1_H1

open Nat

private lemma pow_four_le_two_pow : ∀ r : ℕ, 17 ≤ r → (r + 1) ^ 4 ≤ 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
      have hsq : 4 * (k + 2) ^ 2 ≤ 5 * (k + 1) ^ 2 := by nlinarith
      have h4 : (4 * (k + 2) ^ 2) ^ 2 ≤ (5 * (k + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hsq 2
      have h16 : 16 * (k + 2) ^ 4 ≤ 25 * (k + 1) ^ 4 := by
        have hl : (4 * (k + 2) ^ 2) ^ 2 = 16 * (k + 2) ^ 4 := by ring
        have hr : (5 * (k + 1) ^ 2) ^ 2 = 25 * (k + 1) ^ 4 := by ring
        omega
      omega
    calc
      (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma centralBinom_le_with_count (n : ℕ) (hn : 2 < n) :
    centralBinom n ≤
      (2 * n) ^ (sqrt (2 * n) + ((Finset.Ioc n (2 * n)).filter Nat.Prime).card) *
        4 ^ (2 * n / 3) := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt hn
  have n2_pos : 1 ≤ 2 * n := Nat.mul_pos (by decide) n_pos
  let f (x : ℕ) : ℕ := x ^ (centralBinom n).factorization x
  have hcb : centralBinom n =
      ∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, f p := by
    rw [← n.prod_pow_factorization_centralBinom]
    symm
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
  let P := (Finset.range (2 * n + 1)).filter Nat.Prime
  let P_hi := (Finset.Ioc n (2 * n)).filter Nat.Prime
  let P_lo := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  have hsub_disj : Disjoint P_lo P_hi := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp1).1
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hsplit : ∏ p ∈ P, f p = (∏ p ∈ P_lo, f p) * (∏ p ∈ P_hi, f p) := by
    rw [← Finset.prod_union hsub_disj]
    symm
    refine Finset.prod_subset (fun p hp => ?_) (fun p hp hnot => ?_)
    · rcases Finset.mem_union.mp hp with h | h
      · obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), hpr⟩
      · obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hr).2; omega), hpr⟩
    · obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
      have hp_le : p ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hnot_lo : ¬ p ≤ 2 * n / 3 := fun h =>
        hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩))
      have hnot_hi : ¬ n < p := fun h =>
        hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h, hp_le⟩, hpr⟩))
      dsimp only [f]
      have h2n3 : 2 * n < 3 * p := by omega
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn (by omega) h2n3, pow_zero]
  have hlo : ∏ p ∈ P_lo, f p ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not P_lo (· ≤ sqrt (2 * n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (Nat.mul_pos (by decide) n_pos)
      have hcard : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right n2_pos ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        refine (Nat.pow_le_pow_right (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  have hhi : ∏ p ∈ P_hi, f p ≤ (2 * n) ^ P_hi.card := by
    refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact Nat.pow_factorization_choose_le (Nat.mul_pos (by decide) n_pos)
    rw [Finset.prod_const]
  calc
    centralBinom n = (∏ p ∈ P_lo, f p) * (∏ p ∈ P_hi, f p) := hcb.trans hsplit
    _ ≤ ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3)) * (2 * n) ^ P_hi.card :=
      Nat.mul_le_mul hlo hhi
    _ = (2 * n) ^ (sqrt (2 * n) + P_hi.card) * 4 ^ (2 * n / 3) := by
      rw [pow_add]; ring

private lemma count_Ioc_le_diff (x : ℕ) :
    ((Finset.Ioc (x / 2) (2 * (x / 2))).filter Nat.Prime).card ≤
      Nat.primeCounting x - Nat.primeCounting (x / 2) := by
  let n := x / 2
  have h2n : 2 * n ≤ x := by omega
  have hmono : Nat.primeCounting (2 * n) ≤ Nat.primeCounting x := Nat.monotone_primeCounting h2n
  have hpc : ∀ m : ℕ, Nat.primeCounting m = ((Finset.range (m + 1)).filter Nat.Prime).card := by
    intro m
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have heq : ((Finset.range (2 * n + 1)).filter Nat.Prime) =
      ((Finset.range (n + 1)).filter Nat.Prime) ∪ ((Finset.Ioc n (2 * n)).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : p ≤ n
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h3⟩
  have hdisj : Disjoint ((Finset.range (n + 1)).filter Nat.Prime)
      ((Finset.Ioc n (2 * n)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have a := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hcard : Nat.primeCounting (2 * n) =
      Nat.primeCounting n + ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
    rw [hpc (2 * n), hpc n, heq, Finset.card_union_of_disjoint hdisj]
  dsimp only [n] at hcard hmono
  omega

end OMA.P_oeis_a235923_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a235923_R1_H1_R1.H1 := by
  refine ⟨2 ^ 21, fun x hx => ?_⟩
  let n := x / 2
  have hn : 2 ^ 20 ≤ n := by omega
  have hn2 : 2 < n := by omega
  let c := ((Finset.Ioc n (2 * n)).filter Nat.Prime).card
  have hcD : c ≤ Nat.primeCounting x - Nat.primeCounting (x / 2) :=
    OMA.P_oeis_a235923_R1_H1_R1_H1.count_Ioc_le_diff x
  by_contra! hlt
  have hc_sq : c ^ 2 < x := lt_of_le_of_lt (Nat.pow_le_pow_left hcD 2) hlt
  have hc_le_s : c ≤ Nat.sqrt (2 * n) := by
    have : c * c ≤ 2 * n := by
      have hx2 : x ≤ 2 * n + 1 := by omega
      nlinarith
    exact Nat.le_sqrt.mpr this
  let s := Nat.sqrt (2 * n)
  have hs_lo : 1024 ≤ s := by
    apply Nat.le_sqrt.mpr
    have : 1024 * 1024 = 2 ^ 20 := by norm_num
    omega
  have hs_sq : s ^ 2 ≤ 2 * n := by
    have := Nat.sqrt_le (2 * n)
    nlinarith
  have h2n_lt : 2 * n + 1 ≤ (s + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt (2 * n)
    nlinarith
  have hcb_lo : 4 ^ n ≤ (2 * n + 1) * Nat.centralBinom n :=
    (Nat.four_pow_lt_mul_centralBinom n (by omega)).le.trans
      (Nat.mul_le_mul_right _ (by omega))
  have hcb_hi := OMA.P_oeis_a235923_R1_H1_R1_H1.centralBinom_le_with_count n hn2
  have h4_le : 4 ^ n ≤ (2 * n + 1) ^ (1 + s + c) * 4 ^ (2 * n / 3) := by
    calc
      4 ^ n ≤ (2 * n + 1) * Nat.centralBinom n := hcb_lo
      _ ≤ (2 * n + 1) * ((2 * n) ^ (s + c) * 4 ^ (2 * n / 3)) := Nat.mul_le_mul_left _ hcb_hi
      _ ≤ (2 * n + 1) * ((2 * n + 1) ^ (s + c) * 4 ^ (2 * n / 3)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = (2 * n + 1) ^ (1 + s + c) * 4 ^ (2 * n / 3) := by
        rw [show 1 + s + c = (s + c) + 1 by omega, pow_succ]; ring
  have h4_cancel : 4 ^ (n / 3) ≤ (2 * n + 1) ^ (1 + s + c) := by
    have hsplit : n / 3 + 2 * n / 3 ≤ n := by omega
    have hmul : 4 ^ (n / 3) * 4 ^ (2 * n / 3) ≤ (2 * n + 1) ^ (1 + s + c) * 4 ^ (2 * n / 3) := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) hsplit).trans h4_le
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hpow1 : (2 * n + 1) ^ (1 + s + c) ≤ (s + 1) ^ (4 * (s + 1)) := by
    calc
      (2 * n + 1) ^ (1 + s + c) ≤ ((s + 1) ^ 2) ^ (1 + s + c) := Nat.pow_le_pow_left h2n_lt _
      _ = (s + 1) ^ (2 * (1 + s + c)) := by rw [← pow_mul]
      _ ≤ (s + 1) ^ (4 * (s + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  let r := s / 32
  have hr17 : 17 ≤ r := by omega
  have hs_r : s + 1 ≤ 32 * (r + 1) := by omega
  have hr_pow : (r + 1) ^ 4 ≤ 2 ^ r := OMA.P_oeis_a235923_R1_H1_R1_H1.pow_four_le_two_pow r hr17
  have h4s : (s + 1) ^ 4 ≤ 2 ^ (r + 20) := by
    calc
      (s + 1) ^ 4 ≤ (32 * (r + 1)) ^ 4 := Nat.pow_le_pow_left hs_r 4
      _ = 2 ^ 20 * (r + 1) ^ 4 := by ring
      _ ≤ 2 ^ 20 * 2 ^ r := Nat.mul_le_mul_left _ hr_pow
      _ = 2 ^ (r + 20) := by rw [← pow_add, add_comm]
  have hpow2 : (s + 1) ^ (4 * (s + 1)) ≤ 2 ^ ((r + 20) * (s + 1)) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left h4s (s + 1)
  have hexp_lt : (r + 20) * (s + 1) < 2 * (n / 3) := by
    have hr_le : 32 * r ≤ s := by omega
    have hn_lo : s ^ 2 ≤ 2 * n := hs_sq
    have hdiv3 : n ≤ 3 * (n / 3) + 2 := by omega
    have h1 : 96 * ((r + 20) * (s + 1)) ≤ 3 * (s + 640) * (s + 1) := by nlinarith
    have h2 : 3 * (s + 640) * (s + 1) + 128 < 32 * s ^ 2 := by nlinarith
    have h3 : 32 * s ^ 2 ≤ 64 * n := by nlinarith
    have h4 : 64 * n ≤ 96 * (2 * (n / 3)) + 128 := by omega
    omega
  have h4_eq : 4 ^ (n / 3) = 2 ^ (2 * (n / 3)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hlt2 : 2 ^ ((r + 20) * (s + 1)) < 2 ^ (2 * (n / 3)) :=
    Nat.pow_lt_pow_right (by decide) hexp_lt
  omega
