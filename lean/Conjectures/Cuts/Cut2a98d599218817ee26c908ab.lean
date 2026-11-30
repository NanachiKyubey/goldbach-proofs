import Mathlib

/-! Cut of `L-goldbach-cut-033adc55bf95ef1ce7133285` into initial segment (m <= 10^12) and tail. -/

theorem Conjectures.Cuts.Cut2a98d599218817ee26c908ab
    (h1 : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → ∑ x8 ∈ Finset.Ico x3 (x3 + x4) with Odd x8, (x1 x8).card ≤ (2 : ℕ) * x4)
    (h2 : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → (10 : ℕ) ^ (12 : ℕ) < x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → ∑ x8 ∈ Finset.Ico x3 (x3 + x4) with Odd x8, (x1 x8).card ≤ (2 : ℕ) * x4) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → ∑ x8 ∈ Finset.Ico x3 (x3 + x4) with Odd x8, (x1 x8).card ≤ (2 : ℕ) * x4) := by
  dsimp only [] at h1 h2 ⊢
  obtain ⟨N1, H1⟩ := h1
  obtain ⟨N2, H2⟩ := h2
  refine ⟨max N1 N2, ?_⟩
  intro m H hm hmH hHm
  by_cases h : m ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact H1 m H (le_trans (le_max_left _ _) hm) h hmH hHm
  · exact H2 m H (le_trans (le_max_right _ _) hm) (lt_of_not_ge h) hmH hHm
