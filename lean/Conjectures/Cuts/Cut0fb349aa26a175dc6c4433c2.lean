import Mathlib

-- child 1 zh: 偶数参数时，二倍六次幂有素数对表示。
-- child 1 en: For even parameters twice a sixth power has a prime pair representation.
-- child 2 zh: 奇数参数时同样成立。
-- child 2 en: For odd parameters the same holds.

theorem Conjectures.Cuts.Cut0fb349aa26a175dc6c4433c2
    (h0 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000 : ℕ) < x2 → (8 : ℕ) < x2 → (Even x2) → (0 : ℕ) < {x6 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x6)}.card)
    (h2 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000 : ℕ) < x2 → (8 : ℕ) < x2 → (Odd x2) → (0 : ℕ) < {x6 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x6)}.card) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000 : ℕ) < x2 → (8 : ℕ) < x2 → (0 : ℕ) < {x6 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x6)}.card) := by
  obtain ⟨X0, h0'⟩ := h0
  obtain ⟨X2, h2'⟩ := h2
  refine ⟨max X0 X2, ?_⟩
  intro x2 hx h1000 h8
  have hx0 : X0 ≤ x2 := le_trans (le_max_left _ _) hx
  have hx2 : X2 ≤ x2 := le_trans (le_max_right _ _) hx
  rcases Nat.even_or_odd x2 with hev | hodd
  · exact h0' x2 hx0 h1000 h8 hev
  · exact h2' x2 hx2 h1000 h8 hodd
