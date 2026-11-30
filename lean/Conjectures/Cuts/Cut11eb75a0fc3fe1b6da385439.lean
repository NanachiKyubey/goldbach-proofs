import Mathlib

/-!
Decomposition of the short-window prime self-energy bound.

Premise 1 (compact range): the bound holds with a constant on 2 <= x <= 1000000.
Premise 2 (tail): the bound holds with a constant beyond x = 1000000.

Together they give the recorded statement: take the larger of the two constants
and split on whether x is below the cut point.  The cut point is a plain numeral,
so both premises are closed propositions.
-/

theorem Conjectures.Cuts.Cut11eb75a0fc3fe1b6da385439
    (h₁ : ∃ (c : ℝ), (0 : ℝ) < c ∧ ∀ (x2 : ℝ), (2 : ℝ) ≤ x2 → x2 ≤ 1000000 →
      have x4 : ℝ := Real.log x2 ^ (2 : ℕ);
      have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};
      have x6 : ℝ := ↑x5.card ^ (2 : ℕ);
      have x7 : Finset ℕ := {x7 ∈ x5 | x7.mod (3 : ℕ) = (1 : ℕ)};
      ↑(x7.addEnergy x7) * x4 ≤ c * (x6 * x4 + x6 ^ (2 : ℕ)))
    (h₂ : ∃ (c : ℝ), (0 : ℝ) < c ∧ ∀ (x2 : ℝ), 1000000 < x2 →
      have x4 : ℝ := Real.log x2 ^ (2 : ℕ);
      have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};
      have x6 : ℝ := ↑x5.card ^ (2 : ℕ);
      have x7 : Finset ℕ := {x7 ∈ x5 | x7.mod (3 : ℕ) = (1 : ℕ)};
      ↑(x7.addEnergy x7) * x4 ≤ c * (x6 * x4 + x6 ^ (2 : ℕ))) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};         have x6 : ℝ := ↑x5.card ^ (2 : ℕ);         have x7 : Finset ℕ := {x7 ∈ x5 | x7.mod (3 : ℕ) = (1 : ℕ)};         ↑(x7.addEnergy x7) * x4 ≤ x1 * (x6 * x4 + x6 ^ (2 : ℕ))) := by
  obtain ⟨c₁, hc₁, H₁⟩ := h₁
  obtain ⟨c₂, hc₂, H₂⟩ := h₂
  have step : ∀ (a b L K : ℝ), 0 ≤ K → a ≤ b → L ≤ a * K → L ≤ b * K := by
    intro a b L K hK hab hLK
    nlinarith [mul_le_mul_of_nonneg_right hab hK]
  refine ⟨Max.max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left c₁ c₂), ?_⟩
  intro x hx
  have hK : (0 : ℝ) ≤ (↑{x5 ∈ Finset.Ioc ⌊x / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5}.card : ℝ) ^ (2 : ℕ) * Real.log x ^ (2 : ℕ) + ((↑{x5 ∈ Finset.Ioc ⌊x / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5}.card : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) := by
    have h1 : (0 : ℝ) ≤ (↑{x5 ∈ Finset.Ioc ⌊x / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5}.card : ℝ) ^ (2 : ℕ) := sq_nonneg _
    have h2 : (0 : ℝ) ≤ Real.log x ^ (2 : ℕ) := sq_nonneg _
    have h3 : (0 : ℝ) ≤ (↑{x5 ∈ Finset.Ioc ⌊x / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5}.card : ℝ) ^ (2 : ℕ) * Real.log x ^ (2 : ℕ) := mul_nonneg h1 h2
    have h4 : (0 : ℝ) ≤ ((↑{x5 ∈ Finset.Ioc ⌊x / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5}.card : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) := sq_nonneg _
    linarith
  by_cases hB : x ≤ 1000000
  · have h := H₁ x hx hB
    dsimp only at h ⊢
    exact step c₁ (Max.max c₁ c₂) _ _ hK (le_max_left c₁ c₂) h
  · have hx' : (1000000 : ℝ) < x := not_le.mp hB
    have h := H₂ x hx'
    dsimp only at h ⊢
    exact step c₂ (Max.max c₁ c₂) _ _ hK (le_max_right c₁ c₂) h
