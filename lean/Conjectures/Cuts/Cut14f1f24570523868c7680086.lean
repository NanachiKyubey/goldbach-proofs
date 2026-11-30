import Mathlib

/-!
# 0 and k+1 log-power branches for the twisted Goldbach exception count

The parent statement bounds, for an arbitrary natural log-power exponent `x4`, the number of even
integers in a short window that have a Goldbach representation but none respecting two residue
classes modulo `x14`, by a constant times the window length divided by a power of the logarithm.

The exponent ranges over all naturals, so it is enough to know the two branches `x4 = 0` and
`x4 = k + 1`: these two cases exhaust `ℕ`, and each is a closed proposition on its own. The proof
below is the resulting case split on `x4`, with no interaction between the two premises.

父题对任意自然数对数幂指数 `x4` 给出一个计数上界。指数取遍自然数，因此只需分别知道
`x4 = 0` 与 `x4 = k + 1` 两个分支；两者合起来覆盖全部自然数，且各自是闭合命题。
下面的证明就是按 `x4` 的这两类情形做分类讨论，两个前提之间没有相互依赖。
-/

-- child 1 zh: 零次幂分支：对数幂指数取 0 时，同一例外计数被窗口长度线性控制。（标记 4f049dae）
-- child 1 en: Zero log-power branch: with exponent zero the exceptional count is controlled linearly by the window length.
-- child 2 zh: 正次幂分支：对数幂指数取 k+1 时的同一条计数界。（标记 4f049dae）
-- child 2 en: Positive log-power branch: the same count bound for exponent k+1.

theorem Conjectures.Cuts.Cut14f1f24570523868c7680086
    (hzero : ∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ (0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23)}.card ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ (0 : ℕ))
    (hpos : ∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (k : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ (0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23)}.card ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ (k + 1))
    : (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ (0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23)}.card ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  intro x1 x2 hx2 x4
  rcases x4 with _ | k
  · exact hzero x1 x2 hx2
  · exact hpos x1 x2 hx2 k
