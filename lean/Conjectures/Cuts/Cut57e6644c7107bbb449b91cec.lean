import Mathlib

/-! Cut of `L-goldbach-cut-491c4b64024117f967ce2b67` into initial segment (x <= 10^12) and tail. -/

theorem Conjectures.Cuts.Cut57e6644c7107bbb449b91cec
    (h1 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 → x3 ≤ (10 : ℝ) ^ (12 : ℕ) →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊;         x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7 ∧ (0 : ℝ) < x2)
    (h2 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 → (10 : ℝ) ^ (12 : ℕ) < x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊;         x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7 ∧ (0 : ℝ) < x2) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊;         x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7 ∧ (0 : ℝ) < x2) := by
  obtain ⟨c1, hc1, H1⟩ := h1
  obtain ⟨c2, hc2, H2⟩ := h2
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro x hx
  refine ⟨?_, lt_min hc1 hc2⟩
  by_cases h : x ≤ (10 : ℝ) ^ (12 : ℕ)
  · have hm := (H1 x hx h).1
    have hlog : (0:ℝ) ≤ Real.log x ^ (2 : ℕ) := sq_nonneg _
    have hle : min c1 c2 * Real.log x ^ (2 : ℕ) ≤ c1 * Real.log x ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hlog
    linarith
  · have hm := (H2 x hx (lt_of_not_ge h)).1
    have hlog : (0:ℝ) ≤ Real.log x ^ (2 : ℕ) := sq_nonneg _
    have hle : min c1 c2 * Real.log x ^ (2 : ℕ) ≤ c2 * Real.log x ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hlog
    linarith
