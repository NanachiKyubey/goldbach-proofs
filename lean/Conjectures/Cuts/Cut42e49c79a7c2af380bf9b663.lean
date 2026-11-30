import Mathlib

-- Cut of L-goldbach-rough-fifth-triples.
-- child 1 zh: 初段受限版本（变量≤ 10^12，无阈值）。
-- child 1 en: Initial-segment restriction (variable <= 10^12, no threshold).
-- child 2 zh: 尾段受限版本（变量 > 10^12，保留冻结阈值）。
-- child 2 en: Tail restriction (variable > 10^12, keeping the frozen threshold).
-- The first premise covers the whole finite range N <= (10:ℕ)^12 with no threshold at all; the second keeps the
-- frozen threshold and covers only the tail N > (10:ℕ)^12. Their domains are disjoint and cover every admissible
-- N, so a case split on N <= (10:ℕ)^12 recovers the frozen statement. The finite premise is strictly stronger
-- than the frozen statement on its range, so the pair is a genuine reduction and neither premise alone suffices.

theorem Conjectures.Cuts.Cut42e49c79a7c2af380bf9b663
    (h₁ : let C := fun N : ℕ => (Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5); ∀ N : ℕ, N ≤ (10:ℕ)^12 → Even N → 10*((C N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 3)).card ≤ 3*(C N).card)
    (h₂ : let C := fun N : ℕ => (Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5); ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (10:ℕ)^12 < N → Even N → 10*((C N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 3)).card ≤ 3*(C N).card) :
    (let C := fun N : ℕ => (Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5); ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 10*((C N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 3)).card ≤ 3*(C N).card) := by
  try dsimp only
  obtain ⟨Nw, htail⟩ := h₂
  refine ⟨Nw, ?_⟩
  intro x hbound
  by_cases hle : x ≤ (10:ℕ)^12
  · exact h₁ x hle
  · exact htail x hbound (by omega)
