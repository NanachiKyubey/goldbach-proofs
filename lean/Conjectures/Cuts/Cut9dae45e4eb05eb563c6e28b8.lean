import Mathlib

/-!
# 拆题：L-goldbach-cut-2c0d2fe2574a142986223caa

父题：存在常数 `0 < c₁ < 1` 与 `c₂ > 0` 以及阈值，使 `6n³+4` 型目标的陈型例外计数
被 `c₂·N^(1−c₁)` 控制。

拆法把「常数」与「对任意 admissible 常数都成立的阈值」分开：

* `child 1`：对**任意** `0 < c₁ < 1`、`c₂ > 0` 都存在阈值使该界成立（比父题强）；
* `child 2`：存在 admissible 的 `c₁, c₂`（例如 `1/2` 与 `1`）。

父题 ⇐ child 1 ∧ child 2：先取出 child 2 的常数，再交给 child 1。
-/

-- child 1 zh: 对任意 0<c1<1 与 c2>0，存在阈值 x3，使所有 x4 ≥ x3 的例外计数 ≤ c2·x4^(1−c1)。
-- child 1 en: For every admissible c1, c2 there is a threshold beyond which the exception count is at most c2 * x4^(1-c1).
-- child 2 zh: 存在 admissible 的常数 0<c1<1 与 c2>0。
-- child 2 en: There exist admissible constants 0 < c1 < 1 and c2 > 0.

theorem Conjectures.Cuts.Cut9dae45e4eb05eb563c6e28b8
    (hUniform : ∀ c1 c2 : ℝ, (0 : ℝ) < c1 → c1 < (1 : ℝ) → (0 : ℝ) < c2 →
      ∃ x3 : ℕ, (1 : ℕ) ≤ x3 ∧ ∀ x4 : ℕ, x3 ≤ x4 → (1000000 : ℕ) < x4 →
        ↑{x7 ∈ Finset.Icc x4 (x4 + x4 / (2 : ℕ)) | (1 : ℕ) ≤ x7 ∧ ¬∃ x8 ∈ Finset.range ((6 : ℕ) * x7 ^ (3 : ℕ) + (4 : ℕ) + (1 : ℕ)), (Nat.Prime x8 ∧ (x8 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x7 ^ (3 : ℕ) + (4 : ℕ) - x8) ∧ ((6 : ℕ) * x7 ^ (3 : ℕ) + (4 : ℕ) - x8 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card
          ≤ c2 * ↑x4 ^ ((1 : ℝ) - c1))
    (hConst : ∃ c1 c2 : ℝ, (0 : ℝ) < c1 ∧ c1 < (1 : ℝ) ∧ (0 : ℝ) < c2) :
    (∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), (1 : ℕ) ≤ x3 ∧ ∀ (x4 : ℕ), x3 ≤ x4 → (1000000 : ℕ) < x4 → ↑{x7 ∈ Finset.Icc x4 (x4 + x4 / (2 : ℕ)) | (1 : ℕ) ≤ x7 ∧ ¬∃ x8 ∈ Finset.range ((6 : ℕ) * x7 ^ (3 : ℕ) + (4 : ℕ) + (1 : ℕ)), (Nat.Prime x8 ∧ (x8 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x7 ^ (3 : ℕ) + (4 : ℕ) - x8) ∧ ((6 : ℕ) * x7 ^ (3 : ℕ) + (4 : ℕ) - x8 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) := by
  obtain ⟨c1, c2, h1, h2, h3⟩ := hConst
  exact ⟨c1, c2, h1, h2, h3, hUniform c1 c2 h1 h2 h3⟩
