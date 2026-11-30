import Mathlib

-- child 1 zh: 在网格节点达到 10^10 上限时，证明等差数列 von Mangoldt 和超过主项至多 180000。
-- child 1 en: Prove the opposite one-sided grid estimate when the node reaches the fixed cap.
-- child 2 zh: 在网格节点未达到 10^10 上限时，证明同一单侧估计。
-- child 2 en: Prove the same one-sided grid estimate below the fixed cap.

theorem Conjectures.Cuts.Cut42586ab5771a221205c1c96f
    (hCap : ∀ (q a x₃ : ℕ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q →
      (∑ n ∈ Finset.range ((10 : ℕ) ^ 10 + 1) with n % q = a % q,
        ArithmeticFunction.vonMangoldt n) -
          (((10 : ℕ) ^ 10 : ℕ) : ℝ) / (q.totient : ℝ) ≤ (180000 : ℝ))
    (hUncapped : ∀ (q a x₃ : ℕ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q →
      (∑ n ∈ Finset.range ((8000000000 : ℕ) + 175000 * q.totient * x₃ + 1) with
        n % q = a % q, ArithmeticFunction.vonMangoldt n) -
          (((8000000000 : ℕ) + 175000 * q.totient * x₃ : ℕ) : ℝ) /
            (q.totient : ℝ) ≤ (180000 : ℝ)) :
    (∀ (x1 x2 x3 : ℕ),   (3 : ℕ) ≤ x1 →     x1 ≤ (105 : ℕ) →       x2 < x1 →         x2.Coprime x1 →           have x8 : ℕ := Min.min ((10 : ℕ) ^ (10 : ℕ)) ((8000000000 : ℕ) + (175000 : ℕ) * x1.totient * x3);           ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x8 / ↑x1.totient ≤ (180000 : ℝ)) := by
  intro q a x₃ hq hq105 ha haq
  dsimp only
  by_cases hcap : (10 : ℕ) ^ 10 ≤ 8000000000 + 175000 * q.totient * x₃
  · rw [min_eq_left hcap]
    exact hCap q a x₃ hq hq105 ha haq
  · rw [min_eq_right (le_of_not_ge hcap)]
    exact hUncapped q a x₃ hq hq105 ha haq
