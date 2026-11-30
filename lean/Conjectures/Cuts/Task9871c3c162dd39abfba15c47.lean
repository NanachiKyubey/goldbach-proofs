import Mathlib

theorem Conjectures.Cuts.Task9871c3c162dd39abfba15c47 : (∀ (x1 x2 : ℕ) (x3 : Finset (ℕ × ℕ)), x1 ≤ x2 → (∀ x5 ∈ x3, x5.1 < x2 ∧ x5.2 < x2) → (∀ x6 ∈ x3, ∀ x8 ∈ x3, ∀ x10 ∈ x3, x6 ≠ x8 → x6 ≠ x10 → x8 ≠ x10 → ((↑x8.1 : ℤ) - (↑x6.1 : ℤ)) * ((↑x10.2 : ℤ) - (↑x6.2 : ℤ)) ≠ ((↑x8.2 : ℤ) - (↑x6.2 : ℤ)) * ((↑x10.1 : ℤ) - (↑x6.1 : ℤ))) → ∃ x7 ⊆ x3, (∀ x8 ∈ x7, x8.1 < x1 ∧ x8.2 < x1) ∧ x3.card ≤ x7.card + (4 : ℕ) * (x2 - x1)) := by
  intro m n S hmn hbound hcap
  refine ⟨S.filter (fun x => x.1 < m ∧ x.2 < m), Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact hx.2
  · have hsplit := Finset.card_filter_add_card_filter_not
      (fun x : ℕ × ℕ => x.1 < m ∧ x.2 < m) (s := S)
    have hcolfib : ∀ c ∈ Finset.Ico m n, (S.filter (fun x => x.1 = c)).card ≤ 2 := by
      intro c _
      by_contra hlt
      push_neg at hlt
      rw [Finset.two_lt_card_iff] at hlt
      obtain ⟨a, b, e, ha, hb, he, hab, hae, hbe⟩ := hlt
      rw [Finset.mem_filter] at ha hb he
      have hne := hcap a ha.1 b hb.1 e he.1 hab hae hbe
      apply hne
      rw [ha.2, hb.2, he.2]
      ring
    have hrowfib : ∀ c ∈ Finset.Ico m n, (S.filter (fun x => x.2 = c)).card ≤ 2 := by
      intro c _
      by_contra hlt
      push_neg at hlt
      rw [Finset.two_lt_card_iff] at hlt
      obtain ⟨a, b, e, ha, hb, he, hab, hae, hbe⟩ := hlt
      rw [Finset.mem_filter] at ha hb he
      have hne := hcap a ha.1 b hb.1 e he.1 hab hae hbe
      apply hne
      rw [ha.2, hb.2, he.2]
      ring
    have hcol : (S.filter (fun x => m ≤ x.1)).card ≤ 2 * (n - m) := by
      have hsub1 : S.filter (fun x => m ≤ x.1) ⊆
          (Finset.Ico m n).biUnion (fun c => S.filter (fun x => x.1 = c)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hxn : x.1 < n := (hbound x hx.1).1
        rw [Finset.mem_biUnion]
        exact ⟨x.1, Finset.mem_Ico.mpr ⟨hx.2, hxn⟩, Finset.mem_filter.mpr ⟨hx.1, rfl⟩⟩
      calc (S.filter (fun x => m ≤ x.1)).card
          ≤ ((Finset.Ico m n).biUnion (fun c => S.filter (fun x => x.1 = c))).card :=
            Finset.card_le_card hsub1
        _ ≤ (Finset.Ico m n).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ hcolfib
        _ = 2 * (n - m) := by rw [Nat.card_Ico]; ring
    have hrow : (S.filter (fun x => m ≤ x.2)).card ≤ 2 * (n - m) := by
      have hsub2 : S.filter (fun x => m ≤ x.2) ⊆
          (Finset.Ico m n).biUnion (fun c => S.filter (fun x => x.2 = c)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hxn : x.2 < n := (hbound x hx.1).2
        rw [Finset.mem_biUnion]
        exact ⟨x.2, Finset.mem_Ico.mpr ⟨hx.2, hxn⟩, Finset.mem_filter.mpr ⟨hx.1, rfl⟩⟩
      calc (S.filter (fun x => m ≤ x.2)).card
          ≤ ((Finset.Ico m n).biUnion (fun c => S.filter (fun x => x.2 = c))).card :=
            Finset.card_le_card hsub2
        _ ≤ (Finset.Ico m n).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ hrowfib
        _ = 2 * (n - m) := by rw [Nat.card_Ico]; ring
    have hL : (S.filter (fun x => ¬(x.1 < m ∧ x.2 < m))).card ≤ 4 * (n - m) := by
      have hsub : S.filter (fun x => ¬(x.1 < m ∧ x.2 < m)) ⊆
          (S.filter (fun x => m ≤ x.1)) ∪ (S.filter (fun x => m ≤ x.2)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases h1 : m ≤ x.1
        · exact Or.inl ⟨hx.1, h1⟩
        · refine Or.inr ⟨hx.1, ?_⟩
          by_contra h2
          push_neg at h2
          exact hx.2 ⟨lt_of_not_ge h1, h2⟩
      calc (S.filter (fun x => ¬(x.1 < m ∧ x.2 < m))).card
          ≤ ((S.filter (fun x => m ≤ x.1)) ∪ (S.filter (fun x => m ≤ x.2))).card :=
            Finset.card_le_card hsub
        _ ≤ (S.filter (fun x => m ≤ x.1)).card + (S.filter (fun x => m ≤ x.2)).card :=
            Finset.card_union_le _ _
        _ ≤ 2 * (n - m) + 2 * (n - m) := Nat.add_le_add hcol hrow
        _ = 4 * (n - m) := by ring
    omega
