import Mathlib

/-!
# 拆题：Conjectures.Cuts.Cut98ac0861c43673edd5e69c84

把双侧误差界 `|E| ≤ B` 拆成上侧与下侧两个独立前提。

* `child 1`：上侧 `E ≤ B`；
* `child 2`：下侧 `-B ≤ E`。

父题 ⇐ child 1 ∧ child 2：`abs_le.mpr`。
-/

-- child 1 zh: 上侧误差界 E ≤ B。
-- child 1 en: Upper error bound E <= B.
-- child 2 zh: 下侧误差界 -B ≤ E。
-- child 2 en: Lower error bound -B <= E.

theorem Conjectures.Cuts.Cut98ac0861c43673edd5e69c84
    (hUpper : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x3 - (8000000000 : ℕ) → ∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient ≤ (2 : ℝ) * √↑x3)
    (hLower : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x3 - (8000000000 : ℕ) → -((2 : ℝ) * √↑x3) ≤ ∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient) :
    (∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x3 - (8000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (2 : ℝ) * √↑x3) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6 h7
  exact abs_le.mpr ⟨hLower x1 x2 x3 h1 h2 h3 h4 h5 h6 h7, hUpper x1 x2 x3 h1 h2 h3 h4 h5 h6 h7⟩
