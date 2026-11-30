import Mathlib

-- child 1 zh: 对所有 n > 10^15，闭区间素数倒数和满足 Mertens 第二定理显式下界（常数 2960e-9）
-- child 1 en: Closed-interval explicit Mertens second theorem lower bound with constant 2960e-9 for all n > 10^15
-- child 2 zh: 对所有 n > 10^15，闭区间与开区间素数倒数和的端点差不超过 4e-9 / log n
-- child 2 en: Endpoint correction bound between closed-interval and open-interval reciprocal prime sums for all n > 10^15

theorem Conjectures.Cuts.Cutb1abc37d8ceb40766c699167
    (h₁ : ∀ (x2 : ℕ), (10 : ℕ) ^ (15 : ℕ) < x2 →
      Real.log (Real.log ↑x2) +
        (Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑p) + (1 : ℝ) / ↑↑p)) -
        2960e-9 / Real.log ↑x2 ≤
        ∑ p ∈ Finset.Icc (1 : ℕ) x2 with Nat.Prime p, (1 : ℝ) / ↑p)
    (h₂ : ∀ (x2 : ℕ), (10 : ℕ) ^ (15 : ℕ) < x2 →
      (∑ p ∈ Finset.Icc (1 : ℕ) x2 with Nat.Prime p, (1 : ℝ) / ↑p) -
        (∑ p ∈ Finset.range x2 with Nat.Prime p, (1 : ℝ) / ↑p) ≤
        4e-9 / Real.log ↑x2) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → (10 : ℕ) ^ (15 : ℕ) < x2 → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5) := by
  intro x1 x2 _ hx15
  have h1 := h₁ x2 hx15
  have h2 := h₂ x2 hx15
  have hnum : (2960e-9 : ℝ) / Real.log (x2 : ℝ) + (4e-9 : ℝ) / Real.log (x2 : ℝ) =
      (2964e-9 : ℝ) / Real.log (x2 : ℝ) := by
    ring
  dsimp only [x1]
  linarith
