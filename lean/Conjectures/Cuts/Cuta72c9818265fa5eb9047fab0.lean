import Mathlib

-- child 1 en: Logarithmic sum height bound at exponent 15/8 for square-heavy coprime triples when the eighth power of the sum is at most the fifteenth power of the radical.
-- child 1 zh: 当三元组和的八次方不超过根积的十五次方时，建立含大平方因子互素三元组在指数 15/8 下的对数高度上界。
-- child 2 en: Logarithmic sum height bound at exponent 15/8 on the exceptional square-heavy coprime triples whose quality exceeds 15/8.
-- child 2 zh: 对品质严格超过 15/8 的例外含大平方因子互素三元组建立指数 15/8 下的统一对数高度上界。

theorem Conjectures.Cuts.Cuta72c9818265fa5eb9047fab0
    (h_sub : ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 →
      (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) →
      (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) →
      (x2 + x3) ^ (8 : ℕ) ≤ ((x2 * x3 * (x2 + x3)).primeFactors.prod id) ^ (15 : ℕ) →
      Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1)
    (h_exc : ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 →
      (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) →
      (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) →
      ((x2 * x3 * (x2 + x3)).primeFactors.prod id) ^ (15 : ℕ) < (x2 + x3) ^ (8 : ℕ) →
      Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1) :
    (∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 →
      (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) →
      (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) →
      Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1) := by
  obtain ⟨C1, h1⟩ := h_sub
  obtain ⟨C2, h2⟩ := h_exc
  refine ⟨max C1 C2, fun a b ha hb hcop h7 h8 => ?_⟩
  rcases le_or_gt ((a + b) ^ 8) (((a * b * (a + b)).primeFactors.prod id) ^ 15) with hle | hgt
  · have hb1 := h1 a b ha hb hcop h7 h8 hle
    linarith [le_max_left C1 C2]
  · have hb2 := h2 a b ha hb hcop h7 h8 hgt
    linarith [le_max_right C1 C2]
