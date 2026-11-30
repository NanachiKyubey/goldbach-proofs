import Mathlib

-- child 1 zh: 初始段 N ≤ 10^12 上的移位素数对筛上界。
-- child 1 en: The shifted prime-pair sieve upper bound on the initial segment N at most 10^12.
-- child 2 zh: 尾段 N > 10^12 上的同一上界。
-- child 2 en: The same upper bound on the tail N greater than 10^12.

theorem Conjectures.Cuts.Cut0ef69ccf6e3c712145a37d38
    (h₁ : let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1; ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N h : ℕ, N₀ ≤ N → N ≤ (10 : ℕ) ^ (12 : ℕ) → 0 < h → h < N → let pairs := (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ p+h ≤ N ∧ Nat.Prime (p+h)); let localFactor : ℝ := ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); (pairs.card : ℝ) ≤ ((283/50 : ℝ)+ε)*C₀*(N : ℝ)*localFactor/(Real.log (N : ℝ))^2)
    (h₂ : let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1; ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N h : ℕ, N₀ ≤ N → (10 : ℕ) ^ (12 : ℕ) < N → 0 < h → h < N → let pairs := (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ p+h ≤ N ∧ Nat.Prime (p+h)); let localFactor : ℝ := ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); (pairs.card : ℝ) ≤ ((283/50 : ℝ)+ε)*C₀*(N : ℝ)*localFactor/(Real.log (N : ℝ))^2) :
    (let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1; ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N h : ℕ, N₀ ≤ N → 0 < h → h < N → let pairs := (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ p+h ≤ N ∧ Nat.Prime (p+h)); let localFactor : ℝ := ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); (pairs.card : ℝ) ≤ ((283/50 : ℝ)+ε)*C₀*(N : ℝ)*localFactor/(Real.log (N : ℝ))^2) := by
  dsimp only at h₁ h₂ ⊢
  intro ε he
  obtain ⟨N₁, hN₁⟩ := h₁ ε he
  obtain ⟨N₂, hN₂⟩ := h₂ ε he
  refine ⟨max N₁ N₂, ?_⟩
  intro N h hN hpos hlt
  by_cases hle : N ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact hN₁ N h (le_trans (le_max_left _ _) hN) hle hpos hlt
  · exact hN₂ N h (le_trans (le_max_right _ _) hN) (lt_of_not_ge hle) hpos hlt
