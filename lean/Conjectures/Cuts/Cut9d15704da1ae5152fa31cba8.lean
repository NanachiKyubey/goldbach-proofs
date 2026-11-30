import Mathlib

-- child 1 zh: 父命题结论的强化档：对每个 x1 > 20，存在候选见证 x3 与素数 x4，使 x1 + 1 < x3、x4 整除 x3² + 1 且 x3^1323 < x4^1000（把 x1 < x3 加强为 x1 + 1 < x3）。
-- child 1 en: A strengthened tier of the parent conclusion: for every x1 > 20 there are candidate witnesses x3 and a prime x4 with x1 + 1 < x3, x4 dividing x3² + 1 and x3^1323 < x4^1000 (x1 < x3 strengthened to x1 + 1 < x3).
-- child 2 zh: 桥接算术：强化档的下界蕴含父命题的下界，即对任意 x1 x3，x1 + 1 < x3 蕴含 x1 < x3。
-- child 2 en: Bridging arithmetic: the strengthened tier's lower bound implies the parent's lower bound, i.e. for all x1 x3, x1 + 1 < x3 implies x1 < x3.
theorem Conjectures.Cuts.Cut9d15704da1ae5152fa31cba8
    (h₁ : ∀ (x1 : ℕ), (20 : ℕ) < x1 → ∃ (x3 : ℕ) (x4 : ℕ), x1 + (1 : ℕ) < x3 ∧ Nat.Prime x4 ∧
      x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (1323 : ℕ) < x4 ^ (1000 : ℕ))
    (h₂ : ∀ (x1 x3 : ℕ), x1 + (1 : ℕ) < x3 → x1 < x3) :
    (∀ (x1 : ℕ), (20 : ℕ) < x1 → ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧
      x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (1323 : ℕ) < x4 ^ (1000 : ℕ)) := by
  intro x1 hx1
  obtain ⟨x3, x4, hlt, hp, hd, hb⟩ := h₁ x1 hx1
  have hlt2 := h₂ x1 x3 hlt
  exact ⟨x3, x4, by omega, hp, hd, hb⟩
