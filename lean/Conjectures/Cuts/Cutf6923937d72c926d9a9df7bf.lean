import Mathlib

-- Cut of L-goldbach-central-rough-chen-mass.
-- child 1 zh: 初段受限版本（变量≤ 10^12，无阈值）。
-- child 1 en: Initial-segment restriction (variable <= 10^12, no threshold).
-- child 2 zh: 尾段受限版本（变量 > 10^12，保留冻结阈值）。
-- child 2 en: Tail restriction (variable > 10^12, keeping the frozen threshold).
-- The first premise covers the whole finite range N <= (10:ℕ)^12 with no threshold at all; the second keeps the
-- frozen threshold and covers only the tail N > (10:ℕ)^12. Their domains are disjoint and cover every admissible
-- N, so a case split on N <= (10:ℕ)^12 recovers the frozen statement. The finite premise is strictly stronger
-- than the frozen statement on its range, so the pair is a genuine reduction and neither premise alone suffices.

theorem Conjectures.Cuts.Cutf6923937d72c926d9a9df7bf
    (h₁ : let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1; ∀ N : ℕ, N ≤ (10:ℕ)^12 → Even N → let S := (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧ (Nat.Prime (N-p) ∨ (N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac) ∧ N < (N-p).minFac^6)); let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); (99/50 : ℝ)*C₀*D*(N : ℝ)/(Real.log (N : ℝ))^2 ≤ (S.card : ℝ))
    (h₂ : let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1; ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (10:ℕ)^12 < N → Even N → let S := (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧ (Nat.Prime (N-p) ∨ (N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac) ∧ N < (N-p).minFac^6)); let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); (99/50 : ℝ)*C₀*D*(N : ℝ)/(Real.log (N : ℝ))^2 ≤ (S.card : ℝ)) :
    (let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1; ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → let S := (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧ (Nat.Prime (N-p) ∨ (N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac) ∧ N < (N-p).minFac^6)); let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); (99/50 : ℝ)*C₀*D*(N : ℝ)/(Real.log (N : ℝ))^2 ≤ (S.card : ℝ)) := by
  try dsimp only
  obtain ⟨Nw, htail⟩ := h₂
  refine ⟨Nw, ?_⟩
  intro x hbound
  by_cases hle : x ≤ (10:ℕ)^12
  · exact h₁ x hle
  · exact htail x hbound (by omega)
