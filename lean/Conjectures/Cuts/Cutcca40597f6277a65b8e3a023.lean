import Mathlib

-- child 1 zh: 解析核心：对每个至少为 1 的 x2，存在素数 p 使得 2·x2^6 减 p 也是素数
-- （即 2·x2^6 的哥德巴赫表示存在，不带任何范围限制）。
-- child 1 en: The analytic core: for every x2 at least 1 there is a prime p such that
-- 2 x2^6 minus p is also prime, i.e. a Goldbach representation of 2 x2^6 exists with no
-- range restriction on the witness.
-- child 2 zh: 记账：这样的见证 p 一定落在 range (2·x2^6 + 1) 内（因为 2·x2^6 减 p 是自然数）。
-- child 2 en: Bookkeeping: any such witness p lies in range (2 x2^6 + 1), because
-- 2 x2^6 minus p is a natural number.

theorem Conjectures.Cuts.Cutcca40597f6277a65b8e3a023
    (h₁ : ∀ (x2 : ℕ), 1 ≤ x2 → ∃ (p : ℕ),
      Nat.Prime p ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - p))
    (h₂ : ∀ (x2 : ℕ), 1 ≤ x2 → ∀ (p : ℕ), Nat.Prime p →
      Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - p) → p < (2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (0 : ℕ) < {x4 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x4 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x4)}.card) := by
  refine ⟨1, ?_⟩
  intro x2 hx
  obtain ⟨p, hp, hq⟩ := h₁ x2 hx
  have hlt : p < (2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ) := h₂ x2 hx p hp hq
  have hmem : p ∈ {x4 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) |
      Nat.Prime x4 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x4)} :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp, hq⟩
  exact Finset.card_pos.mpr ⟨p, hmem⟩
