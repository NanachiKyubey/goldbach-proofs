import Mathlib

-- child 1 zh: 对任意有限网格点集 T，每个按字典序严格递增的共线三元组至多删去一点，得到无三点共线的子集 S，且 T 的点数不超过 S 的点数加三元组数。
-- child 1 en: In any finite grid subset T, deleting at most one point per strictly lexicographically ordered collinear triple gives a no-three-in-line subset S with T.card at most S.card plus the triple count.
-- child 2 zh: 对每个大于 3 的素数 p，在 p × p 网格内构造点集 T，使 3p 加两倍上述三元组数严格小于 T 点数的两倍。
-- child 2 en: For each prime p > 3, construct a subset T of the p × p grid with 3p plus twice the same triple count strictly below twice T.card.

theorem Conjectures.Cuts.Cut4f6e2980036a3ba878a39252
    (h₁ : ∀ (p : ℕ) (T : Finset (ℕ × ℕ)), (∀ a ∈ T, a.1 < p ∧ a.2 < p) →
      ∃ S : Finset (ℕ × ℕ), S ⊆ T ∧
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
            ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) ∧
        T.card ≤ S.card + (((T ×ˢ T) ×ˢ T).filter (fun t =>
          (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧
          (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
            ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ)))).card)
    (h₂ : ∀ (p : ℕ), 3 < p → Nat.Prime p →
      ∃ T : Finset (ℕ × ℕ), (∀ a ∈ T, a.1 < p ∧ a.2 < p) ∧
        3 * p + 2 * (((T ×ˢ T) ×ˢ T).filter (fun t =>
          (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧
          (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
            ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ)))).card < 2 * T.card) :
    (∀ (x1 : ℕ), (3 : ℕ) < x1 → Nat.Prime x1 → ∃ (x4 : Finset (ℕ × ℕ)), ((∀ x5 ∈ x4, x5.1 < x1 ∧ x5.2 < x1) ∧ ∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 → ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠ ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧ (3 : ℕ) * x1 < (2 : ℕ) * x4.card) := by
  intro p hp hprime
  obtain ⟨T, hGrid, hSurplus⟩ := h₂ p hp hprime
  obtain ⟨S, hSubset, hNoThree, hDeletion⟩ := h₁ p T hGrid
  refine ⟨S, ⟨?_, hNoThree⟩, ?_⟩
  · intro a ha
    exact hGrid a (hSubset ha)
  · omega
