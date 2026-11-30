import Mathlib

-- child 1 zh: 在 10^12 ≤ t ≤ 10^19 上 θ(t) ≤ t，即双侧估计的非负一侧 t − θ(t) ≥ 0。
-- child 1 en: On 10^12 <= t <= 10^19, theta(t) <= t, i.e. the nonnegativity side t - theta(t) >= 0.
-- child 2 zh: 在 10^12 ≤ t ≤ 10^19 上 t − θ(t) ≤ 2√t，即 Büthe 显式上界估计一侧。
-- child 2 en: On 10^12 <= t <= 10^19, t - theta(t) <= 2*sqrt(t), the explicit upper-bound side.

theorem Conjectures.Cuts.Cut7f07bc916ba539644b7ffb67
    (h₁ : ∀ (t : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ t → t ≤ (10 : ℝ) ^ (19 : ℕ) → (0 : ℝ) ≤ t - Chebyshev.theta t)
    (h₂ : ∀ (t : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ t → t ≤ (10 : ℝ) ^ (19 : ℕ) → t - Chebyshev.theta t ≤ (2 : ℝ) * √t) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (0 : ℝ) ≤ x1 - Chebyshev.theta x1 ∧ x1 - Chebyshev.theta x1 ≤ (2 : ℝ) * √x1) := by
  intro t h1 h2
  exact ⟨h₁ t h1 h2, h₂ t h1 h2⟩
