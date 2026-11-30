import Mathlib

/-! Cut of `L-goldbach-cut-3780d0c02f39a14afc1fe1c1` into initial segment (x <= 10^12) and tail. -/

theorem Conjectures.Cuts.Cutd9e368542e701f3992d7c73f
    (h1 : ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};         have x6 : ℝ := ↑x5.card ^ (2 : ℕ);         have x7 : Finset ((ℕ × ℕ) × ℕ × ℕ) := {x7 ∈ (x5.product x5).product (x5.product x5) | x7.1.1 < x7.1.2 ∧ x7.1.2 < x7.2.1 ∧ x7.2.1 < x7.2.2 ∧ x7.1.1 + x7.2.2 = x7.1.2 + x7.2.1};         ↑x7.card * x4 ≤ x1 * (x6 * x4 + x6 ^ (2 : ℕ)))
    (h2 : ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 → (10 : ℝ) ^ (12 : ℕ) < x2 →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};         have x6 : ℝ := ↑x5.card ^ (2 : ℕ);         have x7 : Finset ((ℕ × ℕ) × ℕ × ℕ) := {x7 ∈ (x5.product x5).product (x5.product x5) | x7.1.1 < x7.1.2 ∧ x7.1.2 < x7.2.1 ∧ x7.2.1 < x7.2.2 ∧ x7.1.1 + x7.2.2 = x7.1.2 + x7.2.1};         ↑x7.card * x4 ≤ x1 * (x6 * x4 + x6 ^ (2 : ℕ))) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};         have x6 : ℝ := ↑x5.card ^ (2 : ℕ);         have x7 : Finset ((ℕ × ℕ) × ℕ × ℕ) := {x7 ∈ (x5.product x5).product (x5.product x5) | x7.1.1 < x7.1.2 ∧ x7.1.2 < x7.2.1 ∧ x7.2.1 < x7.2.2 ∧ x7.1.1 + x7.2.2 = x7.1.2 + x7.2.1};         ↑x7.card * x4 ≤ x1 * (x6 * x4 + x6 ^ (2 : ℕ))) := by
  obtain ⟨c1, hc1, H1⟩ := h1
  obtain ⟨c2, hc2, H2⟩ := h2
  refine ⟨max c1 c2, lt_of_lt_of_le hc1 (le_max_left _ _), ?_⟩
  intro x hx
  by_cases h : x ≤ (10 : ℝ) ^ (12 : ℕ)
  · exact le_trans (H1 x hx h) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact le_trans (H2 x hx (lt_of_not_ge h)) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
