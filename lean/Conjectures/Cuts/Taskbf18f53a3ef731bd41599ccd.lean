import Mathlib

theorem Conjectures.Cuts.Taskbf18f53a3ef731bd41599ccd : (∀ (x1 : ℕ) (x2 x3 : ZMod x1) (x4 : Fin (4 : ℕ) → ZMod x1) (x5 : Finset (Fin x1 × Fin (4 : ℕ))),   let x6 : Fin x1 × Fin (4 : ℕ) → ℕ × ℕ := fun (x6 : Fin x1 × Fin (4 : ℕ)) => ((↑x6.1 : ℕ), (x2 * (↑(↑x6.1 : ℕ) : ZMod x1) ^ (2 : ℕ) + x3 * (↑(↑x6.1 : ℕ) : ZMod x1) + x4 x6.2).val);   have x7 : Finset ((Fin x1 × Fin (4 : ℕ)) × (Fin x1 × Fin (4 : ℕ)) × Fin x1 × Fin (4 : ℕ)) := {x7 ∈ x5 ×ˢ x5 ×ˢ x5 | (x7.1.1 < x7.2.1.1 ∨ x7.1.1 = x7.2.1.1 ∧ x7.1.2 < x7.2.1.2) ∧ (x7.2.1.1 < x7.2.2.1 ∨ x7.2.1.1 = x7.2.2.1 ∧ x7.2.1.2 < x7.2.2.2) ∧ ((↑(x6 x7.2.1).1 : ℤ) - (↑(x6 x7.1).1 : ℤ)) * ((↑(x6 x7.2.2).2 : ℤ) - (↑(x6 x7.1).2 : ℤ)) = ((↑(x6 x7.2.1).2 : ℤ) - (↑(x6 x7.1).2 : ℤ)) * ((↑(x6 x7.2.2).1 : ℤ) - (↑(x6 x7.1).1 : ℤ))};   ∃ x8 ⊆ x5, (∀ x9 ∈ x8, ∀ x11 ∈ x8, ∀ x13 ∈ x8, x9 ≠ x11 → x9 ≠ x13 → x11 ≠ x13 → ((↑(x6 x11).1 : ℤ) - (↑(x6 x9).1 : ℤ)) * ((↑(x6 x13).2 : ℤ) - (↑(x6 x9).2 : ℤ)) ≠ ((↑(x6 x11).2 : ℤ) - (↑(x6 x9).2 : ℤ)) * ((↑(x6 x13).1 : ℤ) - (↑(x6 x9).1 : ℤ))) ∧ x5.card ≤ x8.card + x7.card) := by
  intro p c0 c1 f4 T g Tri
  classical
  have hTri : Tri = {w ∈ T ×ˢ T ×ˢ T |
      (w.1.1 < w.2.1.1 ∨ w.1.1 = w.2.1.1 ∧ w.1.2 < w.2.1.2) ∧
      (w.2.1.1 < w.2.2.1 ∨ w.2.1.1 = w.2.2.1 ∧ w.2.1.2 < w.2.2.2) ∧
      ((↑(g w.2.1).1 : ℤ) - (↑(g w.1).1 : ℤ)) * ((↑(g w.2.2).2 : ℤ) - (↑(g w.1).2 : ℤ)) =
        ((↑(g w.2.1).2 : ℤ) - (↑(g w.1).2 : ℤ)) * ((↑(g w.2.2).1 : ℤ) - (↑(g w.1).1 : ℤ))} := rfl
  rw [hTri]
  beta_reduce
  have htrans : ∀ u v w : Fin p × Fin 4,
      (u.1 < v.1 ∨ u.1 = v.1 ∧ u.2 < v.2) →
      (v.1 < w.1 ∨ v.1 = w.1 ∧ v.2 < w.2) →
      (u.1 < w.1 ∨ u.1 = w.1 ∧ u.2 < w.2) := by
    intro u v w h1 h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  have hirr : ∀ u : Fin p × Fin 4, ¬(u.1 < u.1 ∨ u.1 = u.1 ∧ u.2 < u.2) := by
    intro u h
    omega
  set D := Finset.image (fun w => w.1) {w ∈ T ×ˢ T ×ˢ T |
      (w.1.1 < w.2.1.1 ∨ w.1.1 = w.2.1.1 ∧ w.1.2 < w.2.1.2) ∧
      (w.2.1.1 < w.2.2.1 ∨ w.2.1.1 = w.2.2.1 ∧ w.2.1.2 < w.2.2.2) ∧
      ((↑(g w.2.1).1 : ℤ) - (↑(g w.1).1 : ℤ)) * ((↑(g w.2.2).2 : ℤ) - (↑(g w.1).2 : ℤ)) =
        ((↑(g w.2.1).2 : ℤ) - (↑(g w.1).2 : ℤ)) * ((↑(g w.2.2).1 : ℤ) - (↑(g w.1).1 : ℤ))}
    with hD
  refine ⟨T \ D, Finset.sdiff_subset, ?_, ?_⟩
  · intro a ha b hb c hc hab hac hbc hdet
    have htot : ∀ u v : Fin p × Fin 4, u ≠ v →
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
    have kill : ∀ x y z : Fin p × Fin 4, x ∈ T \ D → y ∈ T \ D → z ∈ T \ D →
        (x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) →
        (y.1 < z.1 ∨ y.1 = z.1 ∧ y.2 < z.2) →
        ((↑(g y).1 : ℤ) - (↑(g x).1 : ℤ)) * ((↑(g z).2 : ℤ) - (↑(g x).2 : ℤ)) =
          ((↑(g y).2 : ℤ) - (↑(g x).2 : ℤ)) * ((↑(g z).1 : ℤ) - (↑(g x).1 : ℤ)) → False := by
      intro x y z hx hy hz hxy hyz hd
      have hmem : (x, (y, z)) ∈ {w ∈ T ×ˢ T ×ˢ T |
          (w.1.1 < w.2.1.1 ∨ w.1.1 = w.2.1.1 ∧ w.1.2 < w.2.1.2) ∧
          (w.2.1.1 < w.2.2.1 ∨ w.2.1.1 = w.2.2.1 ∧ w.2.1.2 < w.2.2.2) ∧
          ((↑(g w.2.1).1 : ℤ) - (↑(g w.1).1 : ℤ)) * ((↑(g w.2.2).2 : ℤ) - (↑(g w.1).2 : ℤ)) =
            ((↑(g w.2.1).2 : ℤ) - (↑(g w.1).2 : ℤ)) * ((↑(g w.2.2).1 : ℤ) - (↑(g w.1).1 : ℤ))} := by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨(Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hy).1,
          (Finset.mem_sdiff.mp hz).1⟩, hxy, hyz, hd⟩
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
  · have hDcard : D.card ≤ ({w ∈ T ×ˢ T ×ˢ T |
        (w.1.1 < w.2.1.1 ∨ w.1.1 = w.2.1.1 ∧ w.1.2 < w.2.1.2) ∧
        (w.2.1.1 < w.2.2.1 ∨ w.2.1.1 = w.2.2.1 ∧ w.2.1.2 < w.2.2.2) ∧
        ((↑(g w.2.1).1 : ℤ) - (↑(g w.1).1 : ℤ)) * ((↑(g w.2.2).2 : ℤ) - (↑(g w.1).2 : ℤ)) =
          ((↑(g w.2.1).2 : ℤ) - (↑(g w.1).2 : ℤ)) * ((↑(g w.2.2).1 : ℤ) - (↑(g w.1).1 : ℤ))} :
        Finset ((Fin p × Fin 4) × (Fin p × Fin 4) × Fin p × Fin 4)).card := by
      rw [hD]
      exact Finset.card_image_le
    have hsplit : (T \ D).card + D.card = T.card := by
      rw [hD]
      exact Finset.card_sdiff_add_card_eq_card (by
        intro d hd
        rw [Finset.mem_image] at hd
        obtain ⟨w, hw, rfl⟩ := hd
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hw
        exact hw.1.1)
    omega