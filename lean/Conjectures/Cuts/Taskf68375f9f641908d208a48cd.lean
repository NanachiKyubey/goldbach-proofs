import Mathlib

theorem Conjectures.Cuts.Taskf68375f9f641908d208a48cd : (∀ (x1 x2 x3 : ℕ), (24 : ℕ) ≤ x1 → Even x1 → (3 : ℕ) ∣ x1 → Odd x2 → Odd x3 → ((3 : ℕ) * x2 ≤ (2 : ℕ) * x1 ∧ (2 : ℕ) * x1 ≤ (6 : ℕ) * x2 ∧ |(↑x2 : ℤ) + (↑x3 : ℤ) - (↑x1 : ℤ)| ≤ (2 : ℤ) ↔ x1 / (3 : ℕ) ≤ x2 ∧ x2 ≤ (2 : ℕ) * x1 / (3 : ℕ) ∧ (x2 + x3 = x1 - (2 : ℕ) ∨ x2 + x3 = x1 ∨ x2 + x3 = x1 + (2 : ℕ)))) := by
  -- p + q - n is even, so |p + q - n| ≤ 2 leaves only -2, 0, 2; with 3 ∣ n the bounds
  -- 3 p ≤ 2 n and 2 n ≤ 6 p are exactly n / 3 ≤ p ≤ 2 n / 3.
  intro n p q _ he h3 hp hq
  obtain ⟨r, hr⟩ := he
  obtain ⟨k, hk⟩ := h3
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  rw [abs_le]
  constructor
  · intro h
    omega
  · intro h
    omega
