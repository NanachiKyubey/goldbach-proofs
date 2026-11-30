import Mathlib

-- child 1 zh: 奇数长移位 h（√N < h < N）：p 与 p+h 同为素数时必有 p = 2，计数至多为 1，只需验证右端主项在 N 充分大时至少为 1。
-- child 1 en: Odd long shifts h (√N < h < N): if p and p+h are both prime then p = 2, so the count is at most 1; it only remains to check that the right-hand main term is at least 1 for large N.
-- child 2 zh: 偶数长移位 h：Selberg 上界筛法给出的同一 (283/50+ε)·C₀·N·∏(p−1)/(p−2)/log²N 上界。这一段承载全部筛法内容。
-- child 2 en: Even long shifts h: the same (283/50+ε)·C₀·N·∏(p−1)/(p−2)/log²N upper bound from the Selberg upper-bound sieve. This part carries all sieve content.

theorem Conjectures.Cuts.Cut8f8a77252281e700ff35d1ab
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x4.sqrt < x5 → x5 < x4 → ¬Even x5 → (↑{x10 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + x5 ≤ x4 ∧ Nat.Prime (x10 + x5)}.card : ℝ) ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x10 : ℕ), if Nat.Prime x10 ∧ (2 : ℕ) < x10 then (1 : ℝ) - (1 : ℝ) / ((↑x10 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * (↑x4 : ℝ) * ∏ x10 ∈ x5.primeFactors with (2 : ℕ) < x10, ((↑x10 : ℝ) - (1 : ℝ)) / ((↑x10 : ℝ) - (2 : ℝ))) / Real.log (↑x4 : ℝ) ^ (2 : ℕ))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x4.sqrt < x5 → x5 < x4 → Even x5 → (↑{x10 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + x5 ≤ x4 ∧ Nat.Prime (x10 + x5)}.card : ℝ) ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x10 : ℕ), if Nat.Prime x10 ∧ (2 : ℕ) < x10 then (1 : ℝ) - (1 : ℝ) / ((↑x10 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * (↑x4 : ℝ) * ∏ x10 ∈ x5.primeFactors with (2 : ℕ) < x10, ((↑x10 : ℝ) - (1 : ℝ)) / ((↑x10 : ℝ) - (2 : ℝ))) / Real.log (↑x4 : ℝ) ^ (2 : ℕ)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x4.sqrt < x5 → x5 < x4 → (↑{x10 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + x5 ≤ x4 ∧ Nat.Prime (x10 + x5)}.card : ℝ) ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x10 : ℕ), if Nat.Prime x10 ∧ (2 : ℕ) < x10 then (1 : ℝ) - (1 : ℝ) / ((↑x10 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * (↑x4 : ℝ) * ∏ x10 ∈ x5.primeFactors with (2 : ℕ) < x10, ((↑x10 : ℝ) - (1 : ℝ)) / ((↑x10 : ℝ) - (2 : ℝ))) / Real.log (↑x4 : ℝ) ^ (2 : ℕ)) := by
  intro ε hε
  obtain ⟨N₁, k₁⟩ := h₁ ε hε
  obtain ⟨N₂, k₂⟩ := h₂ ε hε
  refine ⟨max N₁ N₂, fun N h hN hh hs hlt => ?_⟩
  by_cases he : Even h
  · exact k₂ N h (le_trans (le_max_right _ _) hN) hh hs hlt he
  · exact k₁ N h (le_trans (le_max_left _ _) hN) hh hs hlt he
