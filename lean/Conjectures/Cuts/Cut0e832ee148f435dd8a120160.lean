import Mathlib

/-!
Split the high-band lower-side error bound into its low and high parts:

* child 1 zh: 在 [10^14, 10^16] 上，x − ψ(x) ≤ 0.94√x。
* child 1 en: On [10^14, 10^16] one has x - psi(x) <= 0.94 sqrt(x).
* child 2 zh: 在 [10^16, 10^19] 上，x − ψ(x) ≤ 0.94√x。
* child 2 en: On [10^16, 10^19] one has x - psi(x) <= 0.94 sqrt(x).

A case split at 10^16 combines the two children into the recorded band statement.
-/

theorem Conjectures.Cuts.Cut0e832ee148f435dd8a120160
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (16 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (16 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) := by
  intro x hx14 hx19
  by_cases hx16 : x ≤ (10 : ℝ) ^ (16 : ℕ)
  · exact h₁ x hx14 hx16
  · exact h₂ x (le_of_lt (lt_of_not_ge hx16)) hx19
