import Mathlib
import Conjectures.JoshiAbc.HeightBridge

-- child 1 zh: 比率下分支：当 x5 小于三倍 x4 时，偶差互素且合并根基小于 x5 平方的条件下，存在只依赖正参数 x1 的常数使对数高度不等式成立。
-- child 1 en: Lower ratio branch: when x5 is below three times x4, under even difference, coprimality and combined radical below x5 squared, a constant depending only on positive x1 gives the logarithmic height bound.
-- child 2 zh: 比率上分支：当三倍 x4 小于 x5 时，在同样条件下存在只依赖正参数 x1 的常数使对数高度不等式成立。
-- child 2 en: Upper ratio branch: when three times x4 is below x5, under the same conditions a constant depending only on positive x1 gives the logarithmic height bound.

theorem Conjectures.Cuts.Cutafdfcc81649be312bcc4362b
    (h₁ :
      ∀ (x1 : ℝ), (0 : ℝ) < x1 →
        ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ),
          (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 →
          Even (x5 - x4) → x5 < (3 : ℕ) * x4 →
          (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) →
          Real.log ↑(x5 ^ (2 : ℕ)) ≤
            ((1 : ℝ) + x1) *
              Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3)
    (h₂ :
      ∀ (x1 : ℝ), (0 : ℝ) < x1 →
        ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ),
          (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 →
          Even (x5 - x4) → (3 : ℕ) * x4 < x5 →
          (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) →
          Real.log ↑(x5 ^ (2 : ℕ)) ≤
            ((1 : ℝ) + x1) *
              Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3)
    : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → x5 ≠ (3 : ℕ) * x4 → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3) := by
  intro x1 hx1
  obtain ⟨C₁, hC₁⟩ := h₁ x1 hx1
  obtain ⟨C₂, hC₂⟩ := h₂ x1 hx1
  refine ⟨max C₁ C₂, ?_⟩
  intro x4 x5 hx4 hx45 hcop heven hneq hrad
  rcases lt_or_gt_of_ne hneq with hlow | hhigh
  · have h := hC₁ x4 x5 hx4 hx45 hcop heven hlow hrad
    linarith [le_max_left C₁ C₂]
  · have h := hC₂ x4 x5 hx4 hx45 hcop heven hhigh hrad
    linarith [le_max_right C₁ C₂]
