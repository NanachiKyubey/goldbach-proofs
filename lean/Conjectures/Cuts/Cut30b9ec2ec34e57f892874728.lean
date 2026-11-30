import Mathlib

-- child 1 zh: 纯 Mathlib 的实数到上取整桥接：对满足 10^19 < x 且 log x ≤ 136 的实数 x，上取整满足 10^19 < ⌈x⌉₊ 且 log ⌈x⌉₊ ≤ 137，且 log log x - 2964e-9 / log x 不超过其在 ⌈x⌉₊ 处的值。
-- child 1 en: Pure Mathlib continuous-to-ceiling bridge: for real x with 10^19 < x and log x <= 136, the ceiling satisfies 10^19 < ceil(x) and log(ceil(x)) <= 137, and log(log x) - 2964e-9 / log x is at most its value at ceil(x).
-- child 2 zh: 整数网格 10^19 < k 且 log k ≤ 137 上的素数倒数和离散下界：log log k 加上梅塞尔-梅滕斯常数再减去 2964e-9 / log k 不超过小于 k 的全体素数倒数之和。
-- child 2 en: Discrete integer-grid prime reciprocal lower bound for integers k with 10^19 < k and log k <= 137: log(log k) plus the Meissel-Mertens constant minus 2964e-9 / log k is at most the sum of 1/p over primes p < k.

theorem Conjectures.Cuts.Cut30b9ec2ec34e57f892874728
    (h₁ : ∀ (x : ℝ), (10 : ℝ) ^ (19 : ℕ) < x → Real.log x ≤ (136 : ℝ) →
      (10 : ℕ) ^ (19 : ℕ) < ⌈x⌉₊ ∧
      Real.log (↑⌈x⌉₊ : ℝ) ≤ (137 : ℝ) ∧
      Real.log (Real.log x) - 2964e-9 / Real.log x ≤
        Real.log (Real.log (↑⌈x⌉₊ : ℝ)) - 2964e-9 / Real.log (↑⌈x⌉₊ : ℝ))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ));
      ∀ (k : ℕ), (10 : ℕ) ^ (19 : ℕ) < k → Real.log (↑k : ℝ) ≤ (137 : ℝ) →
        Real.log (Real.log (↑k : ℝ)) + x1 - 2964e-9 / Real.log (↑k : ℝ) ≤
          ∑ p ∈ Finset.range k with Nat.Prime p, (1 : ℝ) / (↑p : ℝ)))
    : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
      ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 → Real.log x2 ≤ (136 : ℝ) →
        Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤
          ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5) := by
  intro x1 x hx hlog
  obtain ⟨hlo, hhi, hmono⟩ := h₁ x hx hlog
  have hgrid := h₂ ⌈x⌉₊ hlo hhi
  dsimp only [x1]
  linarith
