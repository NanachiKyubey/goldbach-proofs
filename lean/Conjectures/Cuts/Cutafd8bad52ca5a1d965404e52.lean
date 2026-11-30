import Mathlib

-- child 1 zh: 中段倒数素数和上界，把 Meissel–Mertens 常数直接写成十进制 0.2614972128。
-- child 1 en: The mid-range reciprocal prime sum bound with the Meissel-Mertens constant inlined as the decimal 0.2614972128.
-- child 2 zh: 认证 Meissel–Mertens 常数的十位小数下界 0.2614972128。
-- child 2 en: Certify the ten-decimal lower bound 0.2614972128 for the Meissel-Mertens constant.

theorem Conjectures.Cuts.Cutafd8bad52ca5a1d965404e52
    (h₁ : ∀ (x2 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + (0.2614972128 : ℝ) + (2 : ℝ) / (√x2 * Real.log x2))
    (h₂ : 0.2614972128 ≤ Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)) := by
  dsimp only at h₂ ⊢
  intro x2 hgt hle
  have hnum := h₁ x2 hgt hle
  linarith only [h₂, hnum]
