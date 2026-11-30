import Mathlib

-- child 1 zh: 在阈值到 10^12 的有限区间上，该带权计数下界成立（有限段核验）。
-- child 1 en: The weighted counting lower bound holds on the finite range N0 <= x4 <= 10^12.
-- child 2 zh: 在 x4 >= 10^12 的尾段上，同一带权计数下界成立。
-- child 2 en: The same weighted counting lower bound holds on the tail x4 >= 10^12.

theorem Conjectures.Cuts.Cut11b342cce585d3d3fd497329
    (h₁ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), (0 : ℕ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → x4 ≤ (10 : ℕ) ^ (12 : ℕ) → x4 ≤ x5 ^ (2 : ℕ) → x5 ≤ x4 → Odd x4 → x5 ≤ x2 * {x10 ∈ Finset.Ico x4 (x4 + x5) | Odd x10 ∧ x1 x10 = (1 : ℕ)}.card ∧ (0 : ℕ) ≤ x4)
    (h₂ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), (0 : ℕ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (10 : ℕ) ^ (12 : ℕ) ≤ x4 → x4 ≤ x5 ^ (2 : ℕ) → x5 ≤ x4 → Odd x4 → x5 ≤ x2 * {x10 ∈ Finset.Ico x4 (x4 + x5) | Odd x10 ∧ x1 x10 = (1 : ℕ)}.card ∧ (0 : ℕ) ≤ x4) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), (0 : ℕ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → x4 ≤ x5 ^ (2 : ℕ) → x5 ≤ x4 → Odd x4 → x5 ≤ x2 * {x10 ∈ Finset.Ico x4 (x4 + x5) | Odd x10 ∧ x1 x10 = (1 : ℕ)}.card ∧ (0 : ℕ) ≤ x4) := by
  dsimp only
  obtain ⟨C1, hC1, N1, hN1⟩ := h₁
  obtain ⟨C2, hC2, N2, hN2⟩ := h₂
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left C1 C2), max N1 N2, ?_⟩
  intro x4 x5 hx hle hx5 hodd
  constructor
  · by_cases h : x4 ≤ (10 : ℕ) ^ (12 : ℕ)
    · have hb := (hN1 x4 x5 (le_trans (le_max_left N1 N2) hx) h hle hx5 hodd).1
      exact hb.trans (Nat.mul_le_mul_right _ (le_max_left C1 C2))
    · have hb := (hN2 x4 x5 (le_trans (le_max_right N1 N2) hx) (le_of_lt (lt_of_not_ge h)) hle hx5 hodd).1
      exact hb.trans (Nat.mul_le_mul_right _ (le_max_right C1 C2))
  · exact Nat.zero_le x4
