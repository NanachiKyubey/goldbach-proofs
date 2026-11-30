import Mathlib

-- child 1 zh: 有界段 x3 ≤ 10^20 上的同一下界，常数与尾部独立选取。
-- child 1 en: The same lower bound restricted to the bounded range x3 at most 10^20, its constant chosen independently of the tail.
-- child 2 zh: 尾部 x3 > 10^20 上的同一下界，常数与有界段独立选取。
-- child 2 en: The same lower bound on the tail x3 above 10^20, its constant chosen independently of the bounded range.

theorem Conjectures.Cuts.Cut80ee82b6aa1c025027bc0f31
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         (10 : ℝ) ^ (12 : ℕ) < x3 → x3 ≤ (10 : ℝ) ^ (20 : ℕ) →           have x6 : ℝ := Real.log x3 ^ (2 : ℕ);           have x7 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x6⌋₊;           x2 * x6 ≤ ∑ x8 ∈ x7, x1 x8 ∧ (0 : ℝ) < x2)
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         (10 : ℝ) ^ (12 : ℕ) < x3 → (10 : ℝ) ^ (20 : ℕ) < x3 →           have x6 : ℝ := Real.log x3 ^ (2 : ℕ);           have x7 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x6⌋₊;           x2 * x6 ≤ ∑ x8 ∈ x7, x1 x8 ∧ (0 : ℝ) < x2) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         (10 : ℝ) ^ (12 : ℕ) < x3 →           have x6 : ℝ := Real.log x3 ^ (2 : ℕ);           have x7 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x6⌋₊;           x2 * x6 ≤ ∑ x8 ∈ x7, x1 x8 ∧ (0 : ℝ) < x2) := by
  obtain ⟨c₁, hc₁, H₁⟩ := h₁
  obtain ⟨c₂, hc₂, H₂⟩ := h₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro x3 hx3 hbig
  refine ⟨?_, lt_min hc₁ hc₂⟩
  by_cases hle : x3 ≤ (10 : ℝ) ^ (20 : ℕ)
  · obtain ⟨hb, -⟩ := H₁ x3 hx3 hbig hle
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (sq_nonneg (Real.log x3))) hb
  · obtain ⟨hb, -⟩ := H₂ x3 hx3 hbig (lt_of_not_ge hle)
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (sq_nonneg (Real.log x3))) hb
