import Mathlib

/-!
A reduction of the frozen distinct-summand statement.  The first premise keeps the same
threshold form but drops the distinctness conjunct; the second premise records the elementary
fact that a prime cannot be half of a twice sixth power.

child 1 zh: 足够大的 x2 都有两素数表示，暂不要求两素数互不相等。
child 1 en: The same threshold statement with the distinctness conjunct dropped.
child 2 zh: 若 x2 至少为二，则素数 x4 不可能满足 x4 加 x4 等于二倍的 x2 的六次方。
child 2 en: A prime x4 cannot satisfy x4 + x4 equal to twice x2 to the sixth power once x2 is at least two.
-/

theorem Conjectures.Cuts.Cuta9db620fe8af3294ee9e10da
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ∃ (x4 : ℕ) (x5 : ℕ), Nat.Prime x4 ∧ Nat.Prime x5 ∧ x4 + x5 = (2 : ℕ) * x2 ^ (6 : ℕ))
    (h₂ : ∀ (x2 x4 : ℕ), 2 ≤ x2 → Nat.Prime x4 → x4 + x4 ≠ (2 : ℕ) * x2 ^ (6 : ℕ))
    : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ∃ (x4 : ℕ) (x5 : ℕ), Nat.Prime x4 ∧ Nat.Prime x5 ∧ x4 + x5 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x4 ≠ x5) := by
  obtain ⟨x1, hx1⟩ := h₁
  refine ⟨max x1 2, ?_⟩
  intro x2 hx2
  have htwo : 2 ≤ x2 := le_trans (le_max_right x1 2) hx2
  have hle : x1 ≤ x2 := le_trans (le_max_left x1 2) hx2
  obtain ⟨x4, x5, hp4, hp5, hsum⟩ := hx1 x2 hle
  refine ⟨x4, x5, hp4, hp5, hsum, ?_⟩
  intro hsame
  subst hsame
  exact h₂ x2 x4 htwo hp4 hsum
