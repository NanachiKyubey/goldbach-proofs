import Mathlib

-- child 1 zh: 在吸收区 B ≤ N^(5/12) 上，Mangoldt 指数和满足目标上界。
-- child 1 en: On the absorbed range B at most N to the 5/12, the Mangoldt exponential sum meets the target bound.
-- child 2 zh: 在 Type II 区 B ≥ N^(5/12) 上，Mangoldt 指数和满足目标上界。
-- child 2 en: On the Type II range B at least N to the 5/12, the Mangoldt exponential sum meets the target bound.

theorem Conjectures.Cuts.Cutc6a34d3ba652732f3216c86b
    (h1 : ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N q : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℤ, ∀ x : ℝ, 0 < q → q^2 ≤ N → Nat.Coprime a.natAbs q → |x - (a : ℝ)/(q : ℝ)| ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) → max (q : ℝ) ((q : ℝ)*(N : ℝ)*|x - (a : ℝ)/(q : ℝ)|) ≤ (N : ℝ)^(5/12:ℝ) → ‖∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)‖ ≤ (N : ℝ)^η * (N : ℝ)/Real.sqrt (max (q : ℝ) ((q : ℝ)*(N : ℝ)*|x - (a : ℝ)/(q : ℝ)|)))
    (h2 : ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N q : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℤ, ∀ x : ℝ, 0 < q → q^2 ≤ N → Nat.Coprime a.natAbs q → |x - (a : ℝ)/(q : ℝ)| ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) → (N : ℝ)^(5/12:ℝ) ≤ max (q : ℝ) ((q : ℝ)*(N : ℝ)*|x - (a : ℝ)/(q : ℝ)|) → ‖∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)‖ ≤ (N : ℝ)^η * (N : ℝ)/Real.sqrt (max (q : ℝ) ((q : ℝ)*(N : ℝ)*|x - (a : ℝ)/(q : ℝ)|))) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N q : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℤ, ∀ x : ℝ, 0 < q → q^2 ≤ N → Nat.Coprime a.natAbs q → let e := |x - (a : ℝ)/(q : ℝ)|; e ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) → let B := max (q : ℝ) ((q : ℝ)*(N : ℝ)*e); ‖S N x‖ ≤ (N : ℝ)^η * (N : ℝ)/Real.sqrt B) := by
  classical
  change ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N q : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℤ, ∀ x : ℝ, 0 < q → q^2 ≤ N → Nat.Coprime a.natAbs q → |x - (a : ℝ)/(q : ℝ)| ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) → max (q : ℝ) ((q : ℝ)*(N : ℝ)*|x - (a : ℝ)/(q : ℝ)|) ≤ (N : ℝ)^(5/12:ℝ) → ‖∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)‖ ≤ (N : ℝ)^η * (N : ℝ)/Real.sqrt (max (q : ℝ) ((q : ℝ)*(N : ℝ)*|x - (a : ℝ)/(q : ℝ)|)) at h1
  change ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N q : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℤ, ∀ x : ℝ, 0 < q → q^2 ≤ N → Nat.Coprime a.natAbs q → |x - (a : ℝ)/(q : ℝ)| ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) → (N : ℝ)^(5/12:ℝ) ≤ max (q : ℝ) ((q : ℝ)*(N : ℝ)*|x - (a : ℝ)/(q : ℝ)|) → ‖∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)‖ ≤ (N : ℝ)^η * (N : ℝ)/Real.sqrt (max (q : ℝ) ((q : ℝ)*(N : ℝ)*|x - (a : ℝ)/(q : ℝ)|)) at h2
  change ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N q : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℤ, ∀ x : ℝ, 0 < q → q^2 ≤ N → Nat.Coprime a.natAbs q → |x - (a : ℝ)/(q : ℝ)| ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) → ‖∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)‖ ≤ (N : ℝ)^η * (N : ℝ)/Real.sqrt (max (q : ℝ) ((q : ℝ)*(N : ℝ)*|x - (a : ℝ)/(q : ℝ)|))
  intro η hη
  obtain ⟨N1, h1⟩ := h1 η hη
  obtain ⟨N2, h2⟩ := h2 η hη
  refine ⟨max N1 N2, ?_⟩
  intro N q hN0 hN2 a x hq hqN hcop he
  rcases le_total (max (q : ℝ) ((q : ℝ)*(N : ℝ)*|x - (a : ℝ)/(q : ℝ)|)) ((N : ℝ)^(5/12:ℝ)) with hcase | hcase
  · exact h1 N q ((le_max_left N1 N2).trans hN0) hN2 a x hq hqN hcop he hcase
  · exact h2 N q ((le_max_right N1 N2).trans hN0) hN2 a x hq hqN hcop he hcase
