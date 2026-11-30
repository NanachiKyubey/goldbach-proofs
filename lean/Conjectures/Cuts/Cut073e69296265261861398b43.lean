import Mathlib

-- child 1 zh: 冻结的移位计数下界，附加 0 ≤ x5 的冗余条件。
-- child 1 en: Frozen shifted-count lower bound, plus redundant 0 ≤ x5.
-- child 2 zh: 同一下界，附加 0 ≤ x4 的冗余条件。
-- child 2 en: Same lower bound, plus redundant 0 ≤ x4.

theorem Conjectures.Cuts.Cut073e69296265261861398b43
    (h₁ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), (0 : ℕ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → x4 ≤ x5 ^ (2 : ℕ) → x5 ≤ x4 → Odd x4 → x5 ≤ x2 * {x10 ∈ Finset.Ico x4 (x4 + x5) | Odd x10 ∧ x1 x10 = (1 : ℕ)}.card ∧ 0 ≤ x5)
    (h₂ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), (0 : ℕ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → x4 ≤ x5 ^ (2 : ℕ) → x5 ≤ x4 → Odd x4 → x5 ≤ x2 * {x10 ∈ Finset.Ico x4 (x4 + x5) | Odd x10 ∧ x1 x10 = (1 : ℕ)}.card ∧ 0 ≤ x4) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), (0 : ℕ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → x4 ≤ x5 ^ (2 : ℕ) → x5 ≤ x4 → Odd x4 → x5 ≤ x2 * {x10 ∈ Finset.Ico x4 (x4 + x5) | Odd x10 ∧ x1 x10 = (1 : ℕ)}.card) := by
  obtain ⟨x2, hx2, x3, h⟩ := h₁
  refine ⟨x2, hx2, x3, ?_⟩
  intro x4 x5 hx3 hx45 hx54 hodd
  exact (h x4 x5 hx3 hx45 hx54 hodd).1
