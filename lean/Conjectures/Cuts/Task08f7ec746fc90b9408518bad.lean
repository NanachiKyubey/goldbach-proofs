import Mathlib

private abbrev GridPoint := ℕ × ℕ

private def lexBefore (a b : GridPoint) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

private def collinear (a b c : GridPoint) : Prop :=
  ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) =
    ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)

private theorem lex_compare {a b : GridPoint} (hne : a ≠ b) :
    lexBefore a b ∨ lexBefore b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · have hy : a.2 ≠ b.2 := fun he => hne (Prod.ext h he)
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact Or.inl (Or.inr ⟨h, hlt⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hgt⟩)
  · exact Or.inr (Or.inl h)

private theorem collinear_swap_first {a b c : GridPoint} (h : collinear a b c) :
    collinear b a c := by
  unfold collinear at h ⊢
  linear_combination -h

private theorem collinear_swap_last {a b c : GridPoint} (h : collinear a b c) :
    collinear a c b := by
  unfold collinear at h ⊢
  linear_combination -h

private theorem ordered_collinear_triple {s : Finset GridPoint} {a b c : GridPoint}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : collinear a b c) :
    ∃ p ∈ s, ∃ q ∈ s, ∃ r ∈ s, lexBefore p q ∧ lexBefore q r ∧ collinear p q r := by
  rcases lex_compare hab with h₁ | h₁
  · rcases lex_compare hbc with h₂ | h₂
    · exact ⟨a, ha, b, hb, c, hc, h₁, h₂, h⟩
    · rcases lex_compare hac with h₃ | h₃
      · exact ⟨a, ha, c, hc, b, hb, h₃, h₂, collinear_swap_last h⟩
      · exact ⟨c, hc, a, ha, b, hb, h₃, h₁, collinear_swap_first (collinear_swap_last h)⟩
  · rcases lex_compare hac with h₂ | h₂
    · exact ⟨b, hb, a, ha, c, hc, h₁, h₂, collinear_swap_first h⟩
    · rcases lex_compare hbc with h₃ | h₃
      · exact ⟨b, hb, c, hc, a, ha, h₃, h₂, collinear_swap_last (collinear_swap_first h)⟩
      · exact ⟨c, hc, b, hb, a, ha, h₃, h₁, collinear_swap_first (collinear_swap_last (collinear_swap_first h))⟩

theorem Conjectures.Cuts.Task08f7ec746fc90b9408518bad : (∀ (x1 : ℕ) (x2 : Finset (ℕ × ℕ)), (∀ x3 ∈ x2, x3.1 < x1 ∧ x3.2 < x1) → ∃ x4 ⊆ x2, (∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 → ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠ ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧ x2.card ≤ x4.card + {x5 ∈ x2 ×ˢ x2 ×ˢ x2 | (x5.1.1 < x5.2.1.1 ∨ x5.1.1 = x5.2.1.1 ∧ x5.1.2 < x5.2.1.2) ∧ (x5.2.1.1 < x5.2.2.1 ∨ x5.2.1.1 = x5.2.2.1 ∧ x5.2.1.2 < x5.2.2.2) ∧ ((↑x5.2.1.1 : ℤ) - (↑x5.1.1 : ℤ)) * ((↑x5.2.2.2 : ℤ) - (↑x5.1.2 : ℤ)) = ((↑x5.2.1.2 : ℤ) - (↑x5.1.2 : ℤ)) * ((↑x5.2.2.1 : ℤ) - (↑x5.1.1 : ℤ))}.card) := by
  intro _ points _
  classical
  let bad := (points ×ˢ points ×ˢ points).filter fun t =>
    lexBefore t.1 t.2.1 ∧ lexBefore t.2.1 t.2.2 ∧ collinear t.1 t.2.1 t.2.2
  let deleted := bad.image Prod.fst
  let kept := points \ deleted
  have hdeleted : deleted ⊆ points := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  refine ⟨kept, Finset.sdiff_subset, ?_, ?_⟩
  · intro a ha b hb c hc hab hac hbc hcol
    obtain ⟨p, hp, q, hq, r, hr, hpq, hqr, hline⟩ :=
      ordered_collinear_triple ha hb hc hab hac hbc hcol
    have hbad : (p, q, r) ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.sdiff_subset hp, Finset.mem_product.mpr ⟨Finset.sdiff_subset hq, Finset.sdiff_subset hr⟩⟩,
        hpq, hqr, hline⟩
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr ⟨(p, q, r), hbad, rfl⟩)
  · have hcost : deleted.card ≤ bad.card := Finset.card_image_le
    have hcount : kept.card + deleted.card = points.card := Finset.card_sdiff_add_card_eq_card hdeleted
    refine hcount.symm.le.trans (Nat.add_le_add_left (hcost.trans ?_) kept.card)
    apply Finset.card_le_card
    intro t ht
    apply (@Finset.mem_filter _ _ _ _ _).mpr
    have hm := (@Finset.mem_filter _ _ _ _ _).mp ht
    simpa only [lexBefore, collinear] using hm
