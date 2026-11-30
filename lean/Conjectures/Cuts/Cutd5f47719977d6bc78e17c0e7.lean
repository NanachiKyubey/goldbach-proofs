import Mathlib

-- child 1 zh: 偶指标区（x2 形如 2k）：此时 2*x2^6 被 128 整除，素数幂表示中那个偶的加数可以是 2 的高次幂，可取的指数随 x2 变化，需要单独处理。
-- child 1 en: Even index regime (x2 is of the form 2k): then 2*x2^6 is divisible by 128, so the even summand of a prime power representation may be a high power of 2 and the set of usable exponents varies with x2.
-- child 2 zh: 奇指标区（x2 不形如 2k）：此时 2*x2^6 恰为 2 模 4，素数幂表示中那个偶的加数只能是 2 本身，可取指数只剩一个。
-- child 2 en: Odd index regime (x2 is not of the form 2k): then 2*x2^6 is exactly 2 modulo 4, so the even summand of a prime power representation can only be 2 itself and only one exponent is left.
--
-- The cut is on the parity of the index x2. The existing decomposition of this parent
-- splits on the magnitude of x2 (premise 2/2 is
-- L-goldbach-cut-38f18a53df46c47e0eb4ef79, which asks for the bound above 10^12);
-- here the cut is on the arithmetic shape of the target 2*x2^6 itself, and the two
-- pieces keep the same counting set and the same bound.

theorem Conjectures.Cuts.Cutd5f47719977d6bc78e17c0e7
    (h₁ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, (∃ k, x2 = 2 * k) →
      have x4 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ);     (2 : ℕ) * x4.sqrt * Nat.log (2 : ℕ) x4 < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | IsPrimePow x5 ∧ IsPrimePow (x4 - x5)}.card)
    (h₂ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, ¬(∃ k, x2 = 2 * k) →
      have x4 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ);     (2 : ℕ) * x4.sqrt * Nat.log (2 : ℕ) x4 < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | IsPrimePow x5 ∧ IsPrimePow (x4 - x5)}.card) :
    (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ);     (2 : ℕ) * x4.sqrt * Nat.log (2 : ℕ) x4 < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | IsPrimePow x5 ∧ IsPrimePow (x4 - x5)}.card) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x2 hx2
  by_cases hEven : ∃ k, x2 = 2 * k
  · exact hN₁ x2 (le_trans (le_max_left _ _) hx2) hEven
  · exact hN₂ x2 (le_trans (le_max_right _ _) hx2) hEven
