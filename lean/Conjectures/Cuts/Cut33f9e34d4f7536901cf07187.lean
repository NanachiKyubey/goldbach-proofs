import Mathlib

-- child 1 zh: 长窗段 H ≥ X^{3/4}（即 X³ ≤ H⁴）上，第一矩下界成立；这一段可用已验证的短区间 ψ 密度输入。
-- child 1 en: On the long-window regime X^3 <= H^4 (H >= X^{3/4}) the first-moment bound holds.
-- child 2 zh: 短窗段 H < X^{3/4}（即 H⁴ < X³）上，同一下界成立；这一段包含 H ≈ √X 的公开难题区域。
-- child 2 en: The same bound on the short-window regime H^4 < X^3, which contains the open range around H ≈ sqrt(X).
theorem Conjectures.Cuts.Cut33f9e34d4f7536901cf07187
    (h₁ : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → x3 ^ (3 : ℕ) ≤ x4 ^ (4 : ℕ) → (13 : ℕ) * x4 ≤ (10 : ℕ) * ∑ x8 ∈ Finset.Ico x3 (x3 + x4) with Odd x8, x1 x8))
    (h₂ : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → ¬ x3 ^ (3 : ℕ) ≤ x4 ^ (4 : ℕ) → (13 : ℕ) * x4 ≤ (10 : ℕ) * ∑ x8 ∈ Finset.Ico x3 (x3 + x4) with Odd x8, x1 x8))
    : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → (13 : ℕ) * x4 ≤ (10 : ℕ) * ∑ x8 ∈ Finset.Ico x3 (x3 + x4) with Odd x8, x1 x8) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x3 x4 hN hsq hx43
  by_cases hcut : x3 ^ (3 : ℕ) ≤ x4 ^ (4 : ℕ)
  · exact hN₁ x3 x4 (le_trans (le_max_left _ _) hN) hsq hx43 hcut
  · exact hN₂ x3 x4 (le_trans (le_max_right _ _) hN) hsq hx43 hcut
