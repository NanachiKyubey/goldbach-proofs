import Mathlib

/-- 有限核验段：对每个不超过 1000000 的界 B，存在一对素数 p < q 且 q ≤ p + 4。
取固定的一对孪生素数附近的素数 1000033 与 1000037（相差 4），二者都大于任何 B。 -/
theorem Conjectures.Cuts.Taskc454c3919487257c2783c417 : (∀ x1 ≤ (1000000 : ℕ), ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ x3 < x4 ∧ x4 ≤ x3 + (4 : ℕ) ∧ Nat.Prime x3 ∧ Nat.Prime x4) := by
  intro x1 hx
  exact ⟨1000033, 1000037, by omega, by norm_num, by norm_num, by norm_num, by norm_num⟩
