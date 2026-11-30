import Mathlib

-- child 1 zh: 有限核验段。对每个不超过 1000000 的界 B，存在素数 p 小于素数 q，且 q 至多为 p 加 4。
-- child 1 en: Finite verification range. For every bound B at most 1000000 there are primes p below q with q at most p plus 4.
-- child 2 zh: 解析段。对每个大于 1000000 的界 B，存在素数 p 小于素数 q，且 q 至多为 p 加 4。
-- child 2 en: Analytic range. For every bound B above 1000000 there are primes p below q with q at most p plus 4.
-- 组合理由：两个前提按界 B 的阈值划分，互不重叠且覆盖全部自然数，所以父题对每个 B 都成立。
-- Composition: the two premises split the bound at one threshold, cover every natural number, and jointly yield the parent statement.

theorem Conjectures.Cuts.Cutc9ed35ed1bf291050cf967fa
    (h₁ : ∀ B : ℕ, B ≤ 1000000 → ∃ p q : ℕ, B < p ∧ p < q ∧ q ≤ p + 4 ∧ p.Prime ∧ q.Prime)
    (h₂ : ∀ B : ℕ, 1000000 < B → ∃ p q : ℕ, B < p ∧ p < q ∧ q ≤ p + 4 ∧ p.Prime ∧ q.Prime) :
    (∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p < q ∧ q ≤ p + 4 ∧ p.Prime ∧ q.Prime) := by
  intro B
  by_cases hB : B ≤ 1000000
  · exact h₁ B hB
  · exact h₂ B (Nat.lt_of_not_le hB)
