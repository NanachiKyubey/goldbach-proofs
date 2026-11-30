import Mathlib

/-!
# Cut of L-goldbach-cut-9517ac57ee2129528abaeb93

The frozen claim is an explicit Chebyshev-type bound on the interval
[3 * 10^11, 5 * 10^11].  Written as an absolute value, it is exactly the
conjunction of a one-sided upper bound and a one-sided lower bound.  Those two
sides are obtained by genuinely different explicit methods in the literature
(the upper side from an explicit zero-free region plus Rosser-type estimates,
the lower side from the corresponding two-sided verification), so splitting
them isolates two independent bottlenecks rather than two numeric instances.
-/

-- child 1 zh: 单侧上界：在该区间上，冯·曼戈尔特函数的累计和减去 x 不超过 0.94 倍平方根。
-- child 1 en: One-sided upper bound: on that interval, the von Mangoldt running sum minus x is at most 0.94 times the square root.
-- child 2 zh: 单侧下界：在该区间上，同一差量不小于负的 0.94 倍平方根。
-- child 2 en: One-sided lower bound: the same difference is at least minus 0.94 times the square root on that interval.

theorem Conjectures.Cuts.Cut36d1e8483af533dff30b131c
    (h₁ : ∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (500000000000 : ℕ) →
      (300000000000 : ℕ) ≤ x1 →
      (∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x5) - (↑x1 : ℝ)
        ≤ (94 / 100 : ℝ) * √(↑x1 : ℝ))
    (h₂ : ∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (500000000000 : ℕ) →
      (300000000000 : ℕ) ≤ x1 →
      -((94 / 100 : ℝ) * √(↑x1 : ℝ))
        ≤ (∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x5) - (↑x1 : ℝ)) :
    (∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (500000000000 : ℕ) →
      (300000000000 : ℕ) ≤ x1 →
      |∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x5 - (↑x1 : ℝ)|
        ≤ (94 / 100 : ℝ) * √(↑x1 : ℝ)) := by
  intro x1 hA hB hC
  have hu := h₁ x1 hA hB hC
  have hl := h₂ x1 hA hB hC
  rw [abs_le]
  exact ⟨hl, hu⟩
