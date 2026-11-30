import Mathlib

-- child 1 zh: 3 不整除 x2 的尾段区段。此时 x2^6 = 1 (mod 3)，故 2 * x2^6 = 2 (mod 3)；
--   两个素数之和 = 2 (mod 3)，迫使两个素数（除 3 本身外）同时落在 1 (mod 3) 一支。
--   这一区段的局部密度与 3 | x2 的区段不同，是六幂 Goldbach 的经典分块。
-- child 1 en: the tail range where 3 does not divide x2. Then x2^6 = 1 (mod 3), so 2 * x2^6 = 2 (mod 3);
--   two primes summing to 2 (mod 3) are both forced into the 1 (mod 3) class apart from 3 itself.
--   The local density differs from the 3 | x2 range; this is the classical split of the sextic Goldbach.
--
-- child 2 zh: 3 整除 x2 的尾段区段。此时 2 * x2^6 = 0 (mod 3)，两个素数必须分别落在
--   1 (mod 3) 与 2 (mod 3) 两支上（除 3 本身外）。
-- child 2 en: the tail range where 3 divides x2. Then 2 * x2^6 = 0 (mod 3), so the two primes must fall
--   into the 1 (mod 3) and 2 (mod 3) classes respectively apart from 3 itself.
--
-- 两条前提按 x2 mod 3 把尾段分成互不重叠的两个区段，合起来给出父题的冻结声明。
-- The two premises split the tail range by x2 mod 3 into disjoint ranges; together they give the
-- frozen statement of the parent.

theorem Conjectures.Cuts.Cuta539a634588af8987c4859e8
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → x2 % 3 ≠ 0 →
      ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧
        x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → x2 % 3 = 0 →
      ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧
        x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 →
      ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧
        x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ)) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max (max N₁ N₂) ((10 : ℕ) ^ (12 : ℕ) + 1), ?_⟩
  intro x2 hx2 hbig
  have hbase : max N₁ N₂ ≤ x2 :=
    le_trans (le_max_left (max N₁ N₂) ((10 : ℕ) ^ (12 : ℕ) + 1)) hx2
  have hxN₁ : N₁ ≤ x2 := le_trans (le_max_left N₁ N₂) hbase
  have hxN₂ : N₂ ≤ x2 := le_trans (le_max_right N₁ N₂) hbase
  by_cases h3 : x2 % 3 = 0
  · obtain ⟨x5, x6, hp5, hp6, hsum⟩ := hN₂ x2 hxN₂ hbig h3
    exact ⟨x5, x6, hp5, hp6, hsum⟩
  · obtain ⟨x5, x6, hp5, hp6, hsum⟩ := hN₁ x2 hxN₁ hbig h3
    exact ⟨x5, x6, hp5, hp6, hsum⟩
