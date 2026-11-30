import Mathlib

theorem Conjectures.Cuts.Task3eb9bbd3be1eb6c40118c44b : (∀ (x1 : Finset (ℕ × ℕ)), ∃ x2 ⊆ x1, (∀ x3 ∈ x2, ∀ x5 ∈ x2, ∀ x7 ∈ x2, x3 ≠ x5 → x3 ≠ x7 → x5 ≠ x7 → ((↑x5.1 : ℤ) - (↑x3.1 : ℤ)) * ((↑x7.2 : ℤ) - (↑x3.2 : ℤ)) ≠ ((↑x5.2 : ℤ) - (↑x3.2 : ℤ)) * ((↑x7.1 : ℤ) - (↑x3.1 : ℤ))) ∧ x1.card ≤ x2.card + {x3 ∈ x1 ×ˢ x1 ×ˢ x1 | (x3.1.1 < x3.2.1.1 ∨ x3.1.1 = x3.2.1.1 ∧ x3.1.2 < x3.2.1.2) ∧ (x3.2.1.1 < x3.2.2.1 ∨ x3.2.1.1 = x3.2.2.1 ∧ x3.2.1.2 < x3.2.2.2) ∧ ((↑x3.2.1.1 : ℤ) - (↑x3.1.1 : ℤ)) * ((↑x3.2.2.2 : ℤ) - (↑x3.1.2 : ℤ)) = ((↑x3.2.1.2 : ℤ) - (↑x3.1.2 : ℤ)) * ((↑x3.2.2.1 : ℤ) - (↑x3.1.1 : ℤ))}.card) := by
  intro T
  classical
  set Tri := {x ∈ T ×ˢ T ×ˢ T | (x.1.1 < x.2.1.1 ∨ x.1.1 = x.2.1.1 ∧ x.1.2 < x.2.1.2) ∧
      (x.2.1.1 < x.2.2.1 ∨ x.2.1.1 = x.2.2.1 ∧ x.2.1.2 < x.2.2.2) ∧
      ((↑x.2.1.1 : ℤ) - (↑x.1.1 : ℤ)) * ((↑x.2.2.2 : ℤ) - (↑x.1.2 : ℤ)) =
        ((↑x.2.1.2 : ℤ) - (↑x.1.2 : ℤ)) * ((↑x.2.2.1 : ℤ) - (↑x.1.1 : ℤ))} with hTri
  set D := Tri.image (fun w => w.1) with hD
  have hDT : D ⊆ T := by
    intro d hd
    rw [hD, Finset.mem_image] at hd
    obtain ⟨w, hw, rfl⟩ := hd
    rw [hTri, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hw
    exact hw.1.1
  have htrans : ∀ u v w : ℕ × ℕ, (u.1 < v.1 ∨ u.1 = v.1 ∧ u.2 < v.2) →
      (v.1 < w.1 ∨ v.1 = w.1 ∧ v.2 < w.2) → (u.1 < w.1 ∨ u.1 = w.1 ∧ u.2 < w.2) := by
    intro u v w h1 h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  have hirr : ∀ u : ℕ × ℕ, ¬(u.1 < u.1 ∨ u.1 = u.1 ∧ u.2 < u.2) := by
    intro u h
    omega
  refine ⟨T \ D, Finset.sdiff_subset, ?_, ?_⟩
  · intro a ha b hb c hc hab hac hbc hdet
    have htot : ∀ u v : ℕ × ℕ, u ≠ v →
        (u.1 < v.1 ∨ u.1 = v.1 ∧ u.2 < v.2) ∨ (v.1 < u.1 ∨ v.1 = u.1 ∧ v.2 < u.2) := by
      intro u v huv
      by_cases h1 : u.1 < v.1
      · exact Or.inl (Or.inl h1)
      by_cases h2 : v.1 < u.1
      · exact Or.inr (Or.inl h2)
      have h3 : u.1 = v.1 := by omega
      have h4 : u.2 ≠ v.2 := fun h5 => huv (Prod.ext h3 h5)
      rcases lt_or_gt_of_ne h4 with h6 | h6
      · exact Or.inl (Or.inr ⟨h3, h6⟩)
      · exact Or.inr (Or.inr ⟨h3.symm, h6⟩)
    have kill : ∀ x y z : ℕ × ℕ, x ∈ T \ D → y ∈ T \ D → z ∈ T \ D →
        (x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) →
        (y.1 < z.1 ∨ y.1 = z.1 ∧ y.2 < z.2) →
        ((↑y.1 : ℤ) - (↑x.1 : ℤ)) * ((↑z.2 : ℤ) - (↑x.2 : ℤ)) =
          ((↑y.2 : ℤ) - (↑x.2 : ℤ)) * ((↑z.1 : ℤ) - (↑x.1 : ℤ)) → False := by
      intro x y z hx hy hz hxy hyz hd
      have hmem : (x, (y, z)) ∈ Tri := by
        rw [hTri, Finset.mem_filter]
        refine ⟨?_, hxy, hyz, hd⟩
        rw [Finset.mem_product, Finset.mem_product]
        exact ⟨(Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hy).1,
          (Finset.mem_sdiff.mp hz).1⟩
      have hxD : x ∈ D := by
        rw [hD, Finset.mem_image]
        exact ⟨(x, (y, z)), hmem, rfl⟩
      exact (Finset.mem_sdiff.mp hx).2 hxD
    rcases htot a b hab with h | h <;>
      rcases htot b c hbc with h' | h' <;>
        rcases htot a c hac with h'' | h''
    · exact kill a b c ha hb hc h h' hdet
    · exact absurd (htrans a c a (htrans a b c h h') h'') (hirr a)
    · exact kill a c b ha hc hb h'' h' (by linear_combination -hdet)
    · exact kill c a b hc ha hb h'' h (by linear_combination hdet)
    · exact kill b a c hb ha hc h h'' (by linear_combination -hdet)
    · exact kill b c a hb hc ha h' h'' (by linear_combination hdet)
    · exact absurd (htrans a c a h'' (htrans c b a h' h)) (hirr a)
    · exact kill c b a hc hb ha h' h (by linear_combination -hdet)
  · have hDcard : D.card ≤ Tri.card := Finset.card_image_le
    have hsplit : (T \ D).card + D.card = T.card := Finset.card_sdiff_add_card_eq_card hDT
    omega