import Mathlib

-- child 1 zh: 偶数 x12 模 3 余 0 时，主弧负部积分有下界 -(x9 * x12)。
-- child 1 en: For even x12 congruent to 0 modulo 3, the major arc negative part integral is bounded below by -(x9 * x12).
-- child 2 zh: 偶数 x12 模 3 不余 0 时的同一界。
-- child 2 en: The same bound for even x12 not congruent to 0 modulo 3.

theorem Conjectures.Cuts.Cute769ab75d4b707431c79e227
  (h₁ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → ℕ := fun (x3 : ℕ) => (256 : ℕ) * x2 x3 * x1 x3; have x4 : ℕ → ℕ := fun (x4 : ℕ) => Min.min (x2 x4) (x1 x4 ^ (2 : ℕ)); have x5 : ℕ → ℕ → ℕ → Set ℝ := fun (x5 x6 x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x6 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x9 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => if Nat.Prime x6 then Real.log (↑x6 : ℝ) else (0 : ℝ); have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x7) : ℂ) * Complex.I); have x8 : ℕ → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℝ) => (∑ x10 ∈ Finset.range (x8 + (1 : ℕ)), (↑(x6 x10) : ℂ) * x7 ((↑x10 : ℝ) * x9)) ^ (2 : ℕ) * x7 (-(↑x8 : ℝ) * x9); ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ (x12 : ℕ), x11 ≤ x12 → Even x12 → x12 % 3 = 0 → -(x9 * (↑x12 : ℝ)) ≤ (∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x12 (x2 x12) (x3 x12) \ x5 x12 (x4 x12) (x3 x12)).indicator (x8 x12) x15).re)
  (h₂ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → ℕ := fun (x3 : ℕ) => (256 : ℕ) * x2 x3 * x1 x3; have x4 : ℕ → ℕ := fun (x4 : ℕ) => Min.min (x2 x4) (x1 x4 ^ (2 : ℕ)); have x5 : ℕ → ℕ → ℕ → Set ℝ := fun (x5 x6 x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x6 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x9 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => if Nat.Prime x6 then Real.log (↑x6 : ℝ) else (0 : ℝ); have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x7) : ℂ) * Complex.I); have x8 : ℕ → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℝ) => (∑ x10 ∈ Finset.range (x8 + (1 : ℕ)), (↑(x6 x10) : ℂ) * x7 ((↑x10 : ℝ) * x9)) ^ (2 : ℕ) * x7 (-(↑x8 : ℝ) * x9); ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ (x12 : ℕ), x11 ≤ x12 → Even x12 → x12 % 3 ≠ 0 → -(x9 * (↑x12 : ℝ)) ≤ (∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x12 (x2 x12) (x3 x12) \ x5 x12 (x4 x12) (x3 x12)).indicator (x8 x12) x15).re) :
  have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → ℕ := fun (x3 : ℕ) => (256 : ℕ) * x2 x3 * x1 x3; have x4 : ℕ → ℕ := fun (x4 : ℕ) => Min.min (x2 x4) (x1 x4 ^ (2 : ℕ)); have x5 : ℕ → ℕ → ℕ → Set ℝ := fun (x5 x6 x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x6 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x9 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => if Nat.Prime x6 then Real.log (↑x6 : ℝ) else (0 : ℝ); have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x7) : ℂ) * Complex.I); have x8 : ℕ → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℝ) => (∑ x10 ∈ Finset.range (x8 + (1 : ℕ)), (↑(x6 x10) : ℂ) * x7 ((↑x10 : ℝ) * x9)) ^ (2 : ℕ) * x7 (-(↑x8 : ℝ) * x9); ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ (x12 : ℕ), x11 ≤ x12 → Even x12 → -(x9 * (↑x12 : ℝ)) ≤ (∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x12 (x2 x12) (x3 x12) \ x5 x12 (x4 x12) (x3 x12)).indicator (x8 x12) x15).re := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro x9 hx9
  obtain ⟨n₁, h₁'⟩ := h₁ x9 hx9
  obtain ⟨n₂, h₂'⟩ := h₂ x9 hx9
  refine ⟨max n₁ n₂, ?_⟩
  intro x12 hx12 heven
  by_cases h : x12 % 3 = 0
  · exact h₁' x12 (le_trans (le_max_left n₁ n₂) hx12) heven h
  · exact h₂' x12 (le_trans (le_max_right n₁ n₂) hx12) heven h
