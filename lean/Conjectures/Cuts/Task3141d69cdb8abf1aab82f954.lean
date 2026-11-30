import Mathlib

namespace Conjectures.Cuts.Task3141d69cdb8abf1aab82f954_aux

private def ltP (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

private def col (a b c : ℕ × ℕ) : Prop :=
  ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
    ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))

private theorem ltP_trichotomy (a b : ℕ × ℕ) (h : a ≠ b) : ltP a b ∨ ltP b a := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [ltP, ne_eq, Prod.mk.injEq] at *
  omega

private theorem col_swap12 (a b c : ℕ × ℕ) (h : col a b c) : col b a c := by
  unfold col at *
  linear_combination -h

private theorem col_swap23 (a b c : ℕ × ℕ) (h : col a b c) : col a c b := by
  unfold col at *
  linear_combination -h

private theorem exists_ordered_col (a b c : ℕ × ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hc : col a b c) :
    ∃ u v w, (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c) ∧
      (w = a ∨ w = b ∨ w = c) ∧ ltP u v ∧ ltP v w ∧ col u v w := by
  rcases ltP_trichotomy a b hab with hab' | hba' <;>
    rcases ltP_trichotomy a c hac with hac' | hca' <;>
    rcases ltP_trichotomy b c hbc with hbc' | hcb'
  · exact ⟨a, b, c, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hab', hbc', hc⟩
  · exact ⟨a, c, b, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hac', hcb',
      col_swap23 a b c hc⟩
  · simp only [ltP] at hab' hca' hbc'
    omega
  · exact ⟨c, a, b, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), hca', hab',
      col_swap12 a c b (col_swap23 a b c hc)⟩
  · exact ⟨b, a, c, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), hba', hac',
      col_swap12 a b c hc⟩
  · simp only [ltP] at hba' hac' hcb'
    omega
  · exact ⟨b, c, a, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl, hbc', hca',
      col_swap23 b a c (col_swap12 a b c hc)⟩
  · exact ⟨c, b, a, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl, hcb', hba',
      col_swap12 b c a (col_swap23 b a c (col_swap12 a b c hc))⟩

private def triples (A : Finset (ℕ × ℕ)) :=
  {x5 ∈ (A ×ˢ A) ×ˢ A |
    (x5.1.1.1 < x5.1.2.1 ∨ x5.1.1.1 = x5.1.2.1 ∧ x5.1.1.2 < x5.1.2.2) ∧
    (x5.1.2.1 < x5.2.1 ∨ x5.1.2.1 = x5.2.1 ∧ x5.1.2.2 < x5.2.2) ∧
    ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) =
      ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}

end Conjectures.Cuts.Task3141d69cdb8abf1aab82f954_aux

open Conjectures.Cuts.Task3141d69cdb8abf1aab82f954_aux in
theorem Conjectures.Cuts.Task3141d69cdb8abf1aab82f954 : (∀ (x1 : ℕ) (x2 : Finset (ℕ × ℕ)), (∀ x3 ∈ x2, x3.1 < x1 ∧ x3.2 < x1) → ∃ x4 ⊆ x2, (∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 → ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠ ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧ x2.card ≤ x4.card + {x5 ∈ (x2 ×ˢ x2) ×ˢ x2 | (x5.1.1.1 < x5.1.2.1 ∨ x5.1.1.1 = x5.1.2.1 ∧ x5.1.1.2 < x5.1.2.2) ∧ (x5.1.2.1 < x5.2.1 ∨ x5.1.2.1 = x5.2.1 ∧ x5.1.2.2 < x5.2.2) ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card) := by
  intro _ T _
  classical
  change ∃ S ⊆ T, (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ col a b c) ∧
    T.card ≤ S.card + (triples T).card
  suffices hmain : ∀ n (T : Finset (ℕ × ℕ)), T.card = n →
      ∃ S ⊆ T, (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ col a b c) ∧
        T.card ≤ S.card + (triples T).card from hmain T.card T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hn
    by_cases hntl : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c → ¬ col a b c
    · exact ⟨T, by intro p hp; exact hp, hntl, by omega⟩
    · push_neg at hntl
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hcol⟩ := hntl
      obtain ⟨u, v, w, hu, hv, hw, huv, hvw, huvw⟩ := exists_ordered_col a b c hab hac hbc hcol
      have memT (p : ℕ × ℕ) (hp : p = a ∨ p = b ∨ p = c) : p ∈ T := by
        rcases hp with rfl | rfl | rfl <;> assumption
      let T' := T.erase w
      have herase : T'.card + 1 = T.card := Finset.card_erase_add_one (memT w hw)
      have hsub : triples T' ⊆ triples T := by
        intro z hz
        simp only [triples, Finset.mem_filter, Finset.mem_product] at hz ⊢
        exact ⟨⟨⟨Finset.mem_of_mem_erase hz.1.1.1, Finset.mem_of_mem_erase hz.1.1.2⟩,
          Finset.mem_of_mem_erase hz.1.2⟩, hz.2⟩
      have hmem : ((u, v), w) ∈ triples T := by
        simp only [triples, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨memT u hu, memT v hv⟩, memT w hw⟩, huv, hvw, huvw⟩
      have hnotmem : ((u, v), w) ∉ triples T' := by
        intro h
        simp only [triples, Finset.mem_filter, Finset.mem_product] at h
        exact (show w ∉ T' by simp [T']) h.1.2
      have hlt : (triples T').card < (triples T).card :=
        Finset.card_lt_card ⟨hsub, fun hrev => hnotmem (hrev hmem)⟩
      obtain ⟨S, hS, hfree, hcard⟩ := ih T'.card (by omega) T' rfl
      exact ⟨S, Finset.Subset.trans hS (Finset.erase_subset w T), hfree, by omega⟩
