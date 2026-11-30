import Mathlib

/-!
# 拆题：L-goldbach-cut-6d4cac5dc2204777d92a5307

父题：存在阈值 `x1`，使所有偶数 `x2 ≥ x1`（且 > 1000）满足二幂陈型计数不等式，同时 `x1 ≤ x2`。

拆法把主不等式与平凡的阈值比较分开：

* `child 1`：主计数不等式（存在阈值，对所有足够大的偶数成立）；
* `child 2`：平凡的传递比较 `x1 ≤ x2`。

父题 ⇐ child 1 ∧ child 2：直接组装。
-/

-- child 1 zh: 存在阈值，使所有 ≥ 阈值的偶数满足二幂陈型计数不等式。
-- child 1 en: There is a threshold such that the two-power Chen counting inequality holds for all large even numbers.
-- child 2 zh: 平凡比较 x1 ≤ x2。
-- child 2 en: The elementary comparison x1 <= x2.

theorem Conjectures.Cuts.Cut808be034f24f3b582fcb0f19
    (hMain : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000 : ℕ) < x2 → Even x2 → {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ {x7 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x6 - x7) ∧ x7 + (x2 - (2 : ℕ) ^ x6 - x7) ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * (x7 + (x2 - (2 : ℕ) ^ x6 - x7))}.card = (0 : ℕ)}.card < {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2}.card))
    (hLe : ∀ (x1 x2 : ℕ), x1 ≤ x2 → x1 ≤ x2) :
    (∃ (x1 : ℕ), ∀ x2 ≥ x1, (1000 : ℕ) < x2 → Even x2 → {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ {x7 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x6 - x7) ∧ x7 + (x2 - (2 : ℕ) ^ x6 - x7) ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * (x7 + (x2 - (2 : ℕ) ^ x6 - x7))}.card = (0 : ℕ)}.card < {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2}.card ∧ x1 ≤ x2) := by
  obtain ⟨x1, hx1⟩ := hMain
  exact ⟨x1, fun x2 hx h1000 he => ⟨hx1 x2 hx h1000 he, hLe x1 x2 hx⟩⟩
