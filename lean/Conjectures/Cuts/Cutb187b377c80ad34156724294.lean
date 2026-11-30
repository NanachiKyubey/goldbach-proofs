import Mathlib
import Conjectures.JoshiAbc.HeightBridge

-- child 1 zh: 有界比值分支：当 x5 严格小于 15 乘 x4 时，在同一假设下给出所需的高度不等式。
-- child 1 en: Bounded ratio branch: when x5 is strictly below 15 times x4, the height inequality holds under the same hypotheses.
-- child 2 zh: 无界比值分支：当 15 乘 x4 严格小于 x5 时，在同一假设下给出所需的高度不等式。
-- child 2 en: Unbounded ratio branch: when 15 times x4 is strictly below x5, the height inequality holds under the same hypotheses.

theorem Conjectures.Cuts.Cutb187b377c80ad34156724294
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → x5 < (15 : ℕ) * x4 → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → (15 : ℕ) * x4 < x5 → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → x5 ≠ (15 : ℕ) * x4 → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3) := by
  intro x1 hx1
  obtain ⟨c₁, hc₁⟩ := h₁ x1 hx1
  obtain ⟨c₂, hc₂⟩ := h₂ x1 hx1
  refine ⟨max c₁ c₂, ?_⟩
  intro x4 x5 hx4 hlt hcop heven hne hrad
  rcases lt_or_gt_of_ne hne with hsmall | hlarge
  · have h := hc₁ x4 x5 hx4 hlt hcop heven hsmall hrad
    linarith [le_max_left c₁ c₂]
  · have h := hc₂ x4 x5 hx4 hlt hcop heven hlarge hrad
    linarith [le_max_right c₁ c₂]
