import OMAReductions.R_mo_417378_R2

-- Step mo-417378.R2.H3: hypothesis H3 of reduction mo-417378.R2
-- Credit: @josephabickel

namespace MO417378H3

open OMA.S_mo_417378
open scoped BigOperators

lemma card_ordered_pairs_of_card_three {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3) :
    (Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ e.1 ∈ s ∧ e.2 ∈ s).card = 3 := by
  rw [Finset.card_eq_three] at hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
  have h1 : ∀ u v : Fin n, (u < v ∧ u ∈ ({a, b, c} : Finset (Fin n)) ∧ v ∈ ({a, b, c} : Finset (Fin n))) ↔
      ((u = min a b ∧ v = max a b) ∨ (u = min a c ∧ v = max a c) ∨ (u = min b c ∧ v = max b c)) := by
    intro u v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨huv, hu, hv⟩
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd huv (lt_irrefl _)
      · left; exact ⟨(min_eq_left huv.le).symm, (max_eq_right huv.le).symm⟩
      · right; left; exact ⟨(min_eq_left huv.le).symm, (max_eq_right huv.le).symm⟩
      · left; exact ⟨(min_eq_right huv.le).symm, (max_eq_left huv.le).symm⟩
      · exact absurd huv (lt_irrefl _)
      · right; right; exact ⟨(min_eq_left huv.le).symm, (max_eq_right huv.le).symm⟩
      · right; left; exact ⟨(min_eq_right huv.le).symm, (max_eq_left huv.le).symm⟩
      · right; right; exact ⟨(min_eq_right huv.le).symm, (max_eq_left huv.le).symm⟩
      · exact absurd huv (lt_irrefl _)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rcases lt_or_gt_of_ne hab with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact ⟨h, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · rw [min_eq_right h.le, max_eq_left h.le]; exact ⟨h, Or.inr (Or.inl rfl), Or.inl rfl⟩
      · rcases lt_or_gt_of_ne hac with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact ⟨h, Or.inl rfl, Or.inr (Or.inr rfl)⟩
        · rw [min_eq_right h.le, max_eq_left h.le]; exact ⟨h, Or.inr (Or.inr rfl), Or.inl rfl⟩
      · rcases lt_or_gt_of_ne hbc with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact ⟨h, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · rw [min_eq_right h.le, max_eq_left h.le]; exact ⟨h, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  have hset : (Finset.univ.filter fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ e.1 ∈ ({a, b, c} : Finset (Fin n)) ∧ e.2 ∈ ({a, b, c} : Finset (Fin n))) =
      {(min a b, max a b), (min a c, max a c), (min b c, max b c)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h1 u v
  rw [hset, Finset.card_eq_three]
  refine ⟨(min a b, max a b), (min a c, max a c), (min b c, max b c), ?_, ?_, ?_, rfl⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2
    · rw [min_eq_left h1.le, max_eq_right h1.le, min_eq_left h2.le, max_eq_right h2.le] at h
      exact hbc h.2
    · rw [min_eq_left h1.le, max_eq_right h1.le, min_eq_right h2.le, max_eq_left h2.le] at h
      exact hac h.1
    · rw [min_eq_right h1.le, max_eq_left h1.le, min_eq_left h2.le, max_eq_right h2.le] at h
      exact hab h.1.symm
    · rw [min_eq_right h1.le, max_eq_left h1.le, min_eq_right h2.le, max_eq_left h2.le] at h
      exact hbc h.1
  · intro h
    simp only [Prod.mk.injEq] at h
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2
    · rw [min_eq_left h1.le, max_eq_right h1.le, min_eq_left h2.le, max_eq_right h2.le] at h
      exact hab h.1
    · rw [min_eq_left h1.le, max_eq_right h1.le, min_eq_right h2.le, max_eq_left h2.le] at h
      exact hac h.1
    · rw [min_eq_right h1.le, max_eq_left h1.le, min_eq_left h2.le, max_eq_right h2.le] at h
      exact hac h.2
    · rw [min_eq_right h1.le, max_eq_left h1.le, min_eq_right h2.le, max_eq_left h2.le] at h
      exact hbc h.1
  · intro h
    simp only [Prod.mk.injEq] at h
    rcases lt_or_gt_of_ne hac with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2
    · rw [min_eq_left h1.le, max_eq_right h1.le, min_eq_left h2.le, max_eq_right h2.le] at h
      exact hab h.1
    · rw [min_eq_left h1.le, max_eq_right h1.le, min_eq_right h2.le, max_eq_left h2.le] at h
      exact hac h.1
    · rw [min_eq_right h1.le, max_eq_left h1.le, min_eq_left h2.le, max_eq_right h2.le] at h
      exact hbc h.1.symm
    · rw [min_eq_right h1.le, max_eq_left h1.le, min_eq_right h2.le, max_eq_left h2.le] at h
      exact hab h.2

lemma card_cut_pairs_of_card_three {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3)
    (side : Fin n → Bool) :
    (Finset.univ.filter fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ e.1 ∈ s ∧ e.2 ∈ s ∧ side e.1 ≠ side e.2).card ≤ 2 := by
  have htot := card_ordered_pairs_of_card_three s hs
  rw [Finset.card_eq_three] at hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
  let all := Finset.univ.filter fun e : Fin n × Fin n =>
    e.1 < e.2 ∧ e.1 ∈ ({a, b, c} : Finset (Fin n)) ∧ e.2 ∈ ({a, b, c} : Finset (Fin n))
  let cut := Finset.univ.filter fun e : Fin n × Fin n =>
    e.1 < e.2 ∧ e.1 ∈ ({a, b, c} : Finset (Fin n)) ∧ e.2 ∈ ({a, b, c} : Finset (Fin n)) ∧
      side e.1 ≠ side e.2
  -- There is at least one monochromatic pair in `all \ cut`
  have hex : ∃ e ∈ all, e ∉ cut := by
    have hmono : (side a = side b) ∨ (side a = side c) ∨ (side b = side c) := by
      cases side a <;> cases side b <;> cases side c <;> simp
    rcases hmono with h | h | h
    · rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨(a, b), by simp [all, hlt], by simp [cut, h]⟩
      · exact ⟨(b, a), by simp [all, hlt], by simp [cut, h]⟩
    · rcases lt_or_gt_of_ne hac with hlt | hlt
      · exact ⟨(a, c), by simp [all, hlt], by simp [cut, h]⟩
      · exact ⟨(c, a), by simp [all, hlt], by simp [cut, h]⟩
    · rcases lt_or_gt_of_ne hbc with hlt | hlt
      · exact ⟨(b, c), by simp [all, hlt], by simp [cut, h]⟩
      · exact ⟨(c, b), by simp [all, hlt], by simp [cut, h]⟩
  obtain ⟨e₀, he₀_all, he₀_not⟩ := hex
  have hssub : cut ⊂ all := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => he₀_not (heq ▸ he₀_all)⟩
    intro e he
    simp only [cut, all, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨he.1, he.2.1, he.2.2.1⟩
  have hlt : cut.card < all.card := Finset.card_lt_card hssub
  change cut.card ≤ 2
  have hall3 : all.card = 3 := htot
  omega

end MO417378H3

theorem OMA.solution : OMA.R_mo_417378_R2.H3 := by
  classical
  intro n G hTri side
  obtain ⟨m, faces, hfaces, hedge⟩ := hTri
  -- Double count total edge-face incidences: 2 * (edges G).card = 3 * m
  have htotal : 2 * (OMA.S_mo_417378.edges G).card = 3 * m := by
    have hlhs : ∑ e ∈ OMA.S_mo_417378.edges G,
        ∑ f : Fin m, (if e.1 ∈ faces f ∧ e.2 ∈ faces f then (1 : ℕ) else 0) =
        2 * (OMA.S_mo_417378.edges G).card := by
      have h1 : ∀ e ∈ OMA.S_mo_417378.edges G,
          (∑ f : Fin m, if e.1 ∈ faces f ∧ e.2 ∈ faces f then (1 : ℕ) else 0) = 2 := by
        intro e he
        have hadj : G.Adj e.1 e.2 := by
          simp only [OMA.S_mo_417378.edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact he.2
        rw [Finset.sum_boole (R := ℕ)]
        simpa using hedge e.1 e.2 hadj
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
    have hrhs : ∑ f : Fin m,
        ∑ e ∈ OMA.S_mo_417378.edges G, (if e.1 ∈ faces f ∧ e.2 ∈ faces f then (1 : ℕ) else 0) =
        3 * m := by
      have h1 : ∀ f : Fin m,
          (∑ e ∈ OMA.S_mo_417378.edges G, if e.1 ∈ faces f ∧ e.2 ∈ faces f then (1 : ℕ) else 0) = 3 := by
        intro f
        rw [Finset.sum_boole (R := ℕ)]
        have hflt : (OMA.S_mo_417378.edges G).filter (fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f) =
            Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ e.1 ∈ faces f ∧ e.2 ∈ faces f) := by
          ext e
          simp only [OMA.S_mo_417378.edges, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hlt, _⟩, hu, hv⟩; exact ⟨hlt, hu, hv⟩
          · rintro ⟨hlt, hu, hv⟩
            exact ⟨⟨hlt, (hfaces f).2 e.1 hu e.2 hv (ne_of_lt hlt)⟩, hu, hv⟩
        simpa [hflt] using MO417378H3.card_ordered_pairs_of_card_three (faces f) (hfaces f).1
      rw [Finset.sum_congr rfl (fun f _ => h1 f), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [← hlhs, Finset.sum_comm, hrhs]
  -- Double count cut-edge-face incidences: 2 * cutSize G side ≤ 2 * m
  have hcut : 2 * OMA.S_mo_417378.cutSize G side ≤ 2 * m := by
    let cutEdges := (OMA.S_mo_417378.edges G).filter (fun e => side e.1 ≠ side e.2)
    have hlhs : ∑ e ∈ cutEdges,
        ∑ f : Fin m, (if e.1 ∈ faces f ∧ e.2 ∈ faces f then (1 : ℕ) else 0) =
        2 * OMA.S_mo_417378.cutSize G side := by
      have h1 : ∀ e ∈ cutEdges,
          (∑ f : Fin m, if e.1 ∈ faces f ∧ e.2 ∈ faces f then (1 : ℕ) else 0) = 2 := by
        intro e he
        have hadj : G.Adj e.1 e.2 := by
          simp only [cutEdges, OMA.S_mo_417378.edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact he.1.2
        rw [Finset.sum_boole (R := ℕ)]
        simpa using hedge e.1 e.2 hadj
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    have hrhs : ∑ f : Fin m,
        ∑ e ∈ cutEdges, (if e.1 ∈ faces f ∧ e.2 ∈ faces f then (1 : ℕ) else 0) ≤ 2 * m := by
      have h1 : ∀ f : Fin m,
          (∑ e ∈ cutEdges, if e.1 ∈ faces f ∧ e.2 ∈ faces f then (1 : ℕ) else 0) ≤ 2 := by
        intro f
        rw [Finset.sum_boole (R := ℕ)]
        have hflt : cutEdges.filter (fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f) =
            Finset.univ.filter (fun e : Fin n × Fin n =>
              e.1 < e.2 ∧ e.1 ∈ faces f ∧ e.2 ∈ faces f ∧ side e.1 ≠ side e.2) := by
          ext e
          simp only [cutEdges, OMA.S_mo_417378.edges, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨⟨hlt, _⟩, hside⟩, hu, hv⟩; exact ⟨hlt, hu, hv, hside⟩
          · rintro ⟨hlt, hu, hv, hside⟩
            exact ⟨⟨⟨hlt, (hfaces f).2 e.1 hu e.2 hv (ne_of_lt hlt)⟩, hside⟩, hu, hv⟩
        simpa [hflt] using MO417378H3.card_cut_pairs_of_card_three (faces f) (hfaces f).1 side
      calc ∑ f : Fin m, ∑ e ∈ cutEdges, (if e.1 ∈ faces f ∧ e.2 ∈ faces f then (1 : ℕ) else 0)
          ≤ ∑ _f : Fin m, (2 : ℕ) := Finset.sum_le_sum (fun f _ => h1 f)
        _ = 2 * m := by simp [mul_comm]
    rw [← hlhs, Finset.sum_comm]
    exact hrhs
  omega
