import Mathlib

-- child 1 zh: 冻结的 Linnik 五幂表示计数结论，加上已被前提 x1 ≤ x2 蕴含的冗余条件。
-- child 1 en: The frozen Linnik five-power counting conclusion plus a redundant condition already implied by x1 ≤ x2.
-- child 2 zh: 同一计数结论，加上自然数非负的冗余条件。
-- child 2 en: Same counting conclusion plus the trivial nonnegativity of naturals.

theorem Conjectures.Cuts.Cutf6771f0e1a38cc7085d37caa
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card ∧ x1 ≤ x2)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card ∧ 0 ≤ x2) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card) := by
  obtain ⟨x1, hx1⟩ := h₁
  refine ⟨x1, ?_⟩
  intro x2 hx12 hEven
  exact (hx1 x2 hx12 hEven).1
