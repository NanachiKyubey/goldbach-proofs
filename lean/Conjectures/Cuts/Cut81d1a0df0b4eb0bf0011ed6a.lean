import Mathlib

/-!
# 移动目标窗例外计数：按对数幂指数拆成两个闭合分支

父命题断言：对每个 x1 > 0，存在 x4 > 0 与阈值 x5，使得对任意满足 x5 ≤ x6、x7 ≤ x6、
x6^((7/120)+x1) ≤ x7 且 x6^(1/2) ≤ x7 的自然数 x6、x7，其移动目标窗内的例外计数不超过
x4·x7/(1+log x6)^x3，其中幂次 x3 是任意自然数。

本文件把父命题拆成两个互不依赖的闭合命题（对 x3 的零/后继分类）：

* 幂次为零的分支 hzero：同一个界，但右端分母的指数固定为 0；
* 幂次为后继 k+1 的分支 hpos：同一个界，指数为 k+1，k 任意。

组合方式是对 x3 作一次自然数分类：零的情形由前提 hzero 直接给出，后继情形由前提 hpos
给出，于是父命题只差一行情形区分。两支都不再含 x3，从而都是闭合命题。
-/

-- child 1 zh: 幂次为零的分支：对每个 x1 > 0，存在 x4 > 0 与阈值 x5，使满足三条件的 x6、x7 的窗口例外计数不超过 x4·x7/(1+log x6)^0。
-- child 1 en: Zero-exponent branch: for every x1 > 0 there are x4 > 0 and a threshold x5 bounding the window exception count of every admissible x6, x7 by x4*x7/(1+log x6)^0.
-- child 2 zh: 幂次为后继的分支：对每个 x1 > 0 与每个 k，存在 x4 > 0 与阈值 x5，使同样三条件下的窗口例外计数不超过 x4·x7/(1+log x6)^(k+1)。
-- child 2 en: Successor-exponent branch: for every x1 > 0 and every k there are x4 > 0 and a threshold x5 bounding the same window exception count by x4*x7/(1+log x6)^(k+1).

theorem Conjectures.Cuts.Cut81d1a0df0b4eb0bf0011ed6a
    (hzero : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ (0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13) ∧ Nat.Prime (x12 - x13 + (6 : ℕ))}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (0 : ℕ)))
    (hpos : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (k : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ (0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13) ∧ Nat.Prime (x12 - x13 + (6 : ℕ))}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (k + 1))) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ (0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13) ∧ Nat.Prime (x12 - x13 + (6 : ℕ))}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) := by
  intro x1 hx1 x3
  rcases x3 with _ | k
  · exact hzero x1 hx1
  · exact hpos x1 hx1 k
