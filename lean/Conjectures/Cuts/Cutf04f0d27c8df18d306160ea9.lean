import Mathlib

-- child 1 zh: 只对被 4 整除的偶数目标：存在阈值 N，使每个不小于 N 且被 4 整除的偶数 n 都满足 -(x9 * n) 不超过弧上指数和积分的实部。
-- child 1 en: Only for even targets divisible by 4: some threshold N works for every even n at least N that 4 divides.
-- child 2 zh: 只对模 4 余 2 的偶数目标：存在阈值 N，使每个不小于 N 且模 4 余 2 的偶数 n 都满足同一不等式。
-- child 2 en: Only for even targets congruent to 2 modulo 4: some threshold N works for every such even n at least N.

theorem Conjectures.Cuts.Cutf04f0d27c8df18d306160ea9
  (h₁ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → ℕ := fun (x3 : ℕ) => (256 : ℕ) * x2 x3 * x1 x3; have x4 : ℕ → ℕ := fun (x4 : ℕ) => Min.min (x2 x4) (x1 x4 ^ (2 : ℕ)); have x5 : ℕ → ℕ → ℕ → Set ℝ := fun (x5 x6 x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x6 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x9 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => if Nat.Prime x6 then Real.log (↑x6 : ℝ) else (0 : ℝ); have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x7) : ℂ) * Complex.I); have x8 : ℕ → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℝ) => (∑ x10 ∈ Finset.range (x8 + (1 : ℕ)), (↑(x6 x10) : ℂ) * x7 ((↑x10 : ℝ) * x9)) ^ (2 : ℕ) * x7 (-(↑x8 : ℝ) * x9); ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ (x12 : ℕ), x11 ≤ x12 → Even x12 → x12 % 4 = 0 → -(x9 * (↑x12 : ℝ)) ≤ (∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x12 (x2 x12) (x3 x12) \ x5 x12 (x4 x12) (x3 x12)).indicator (x8 x12) x15).re)
  (h₂ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → ℕ := fun (x3 : ℕ) => (256 : ℕ) * x2 x3 * x1 x3; have x4 : ℕ → ℕ := fun (x4 : ℕ) => Min.min (x2 x4) (x1 x4 ^ (2 : ℕ)); have x5 : ℕ → ℕ → ℕ → Set ℝ := fun (x5 x6 x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x6 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x9 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => if Nat.Prime x6 then Real.log (↑x6 : ℝ) else (0 : ℝ); have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x7) : ℂ) * Complex.I); have x8 : ℕ → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℝ) => (∑ x10 ∈ Finset.range (x8 + (1 : ℕ)), (↑(x6 x10) : ℂ) * x7 ((↑x10 : ℝ) * x9)) ^ (2 : ℕ) * x7 (-(↑x8 : ℝ) * x9); ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ (x12 : ℕ), x11 ≤ x12 → Even x12 → x12 % 4 = 2 → -(x9 * (↑x12 : ℝ)) ≤ (∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x12 (x2 x12) (x3 x12) \ x5 x12 (x4 x12) (x3 x12)).indicator (x8 x12) x15).re) :
  have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → ℕ := fun (x3 : ℕ) => (256 : ℕ) * x2 x3 * x1 x3; have x4 : ℕ → ℕ := fun (x4 : ℕ) => Min.min (x2 x4) (x1 x4 ^ (2 : ℕ)); have x5 : ℕ → ℕ → ℕ → Set ℝ := fun (x5 x6 x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x6 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x9 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => if Nat.Prime x6 then Real.log (↑x6 : ℝ) else (0 : ℝ); have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x7) : ℂ) * Complex.I); have x8 : ℕ → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℝ) => (∑ x10 ∈ Finset.range (x8 + (1 : ℕ)), (↑(x6 x10) : ℂ) * x7 ((↑x10 : ℝ) * x9)) ^ (2 : ℕ) * x7 (-(↑x8 : ℝ) * x9); ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ (x12 : ℕ), x11 ≤ x12 → Even x12 → -(x9 * (↑x12 : ℝ)) ≤ (∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x12 (x2 x12) (x3 x12) \ x5 x12 (x4 x12) (x3 x12)).indicator (x8 x12) x15).re := by
  dsimp only at h₁ h₂ ⊢
  intro x9 hx9
  obtain ⟨n₁, hn₁⟩ := h₁ x9 hx9
  obtain ⟨n₂, hn₂⟩ := h₂ x9 hx9
  refine ⟨max n₁ n₂, ?_⟩
  intro x12 hle hEven
  by_cases h4 : x12 % 4 = 0
  · exact hn₁ x12 (le_trans (le_max_left _ _) hle) hEven h4
  · have hE : ∃ k, x12 = 2 * k := even_iff_exists_two_mul.mp hEven
    obtain ⟨k, hk⟩ := hE
    have h42 : x12 % 4 = 2 := by omega
    exact hn₂ x12 (le_trans (le_max_right _ _) hle) hEven h42
