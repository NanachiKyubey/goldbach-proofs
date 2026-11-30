import Mathlib

-- child 1 zh: 冻结的 abc 型对数不等式，附加 x1 > 0 的冗余条件。
-- child 1 en: Frozen abc-type logarithmic inequality, plus redundant x1 > 0.
-- child 2 zh: 同一不等式，附加 0 ≤ x2 的冗余条件。
-- child 2 en: Same inequality, plus redundant 0 ≤ x2.

theorem Conjectures.Cuts.Cut35f7143c9c058d99a8fe10a2
    (h₁ : ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (1000000 : ℕ) < x2 + x3 → Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1 ∧ (0 : ℝ) < x1)
    (h₂ : ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (1000000 : ℕ) < x2 + x3 → Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1 ∧ 0 ≤ x2) :
    (∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (1000000 : ℕ) < x2 + x3 → Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1) := by
  obtain ⟨c, h⟩ := h₁
  refine ⟨c, ?_⟩
  intro a b ha hb hcop hsq1 hsq2 hbig
  exact (h a b ha hb hcop hsq1 hsq2 hbig).1
