import Mathlib

-- child 1 zh: 对每个素数幂 q（q 为某个素数的正整数次幂）且 q ≤ 10^14，都有 psi(q) ≤ q + 0.94 * sqrt(q)。
-- child 1 en: For every prime power q with q ≤ 10^14, psi(q) ≤ q + 0.94 * sqrt(q).
-- child 2 zh: 对每个整数 n，若 2 ≤ n 且 n ≤ 10^14，且每个不超过 n 的素数幂 q 都满足 psi(q) ≤ q + 0.94 * sqrt(q)，则 psi(n) ≤ n + 0.94 * sqrt(n)。
-- child 2 en: For every n with 2 ≤ n ≤ 10^14, if every prime power q with q ≤ n satisfies psi(q) ≤ q + 0.94 * sqrt(q), then psi(n) ≤ n + 0.94 * sqrt(n).

theorem Conjectures.Cuts.Cut6634b70638b891ed189609aa
    (h₁ : ∀ q : ℕ, IsPrimePow q → (q : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ) →
      Chebyshev.psi (q : ℝ) ≤ (q : ℝ) + 0.94 * Real.sqrt (q : ℝ))
    (h₂ : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ) →
      (∀ q : ℕ, IsPrimePow q → q ≤ n →
        Chebyshev.psi (q : ℝ) ≤ (q : ℝ) + 0.94 * Real.sqrt (q : ℝ)) →
      Chebyshev.psi (n : ℝ) ≤ (n : ℝ) + 0.94 * Real.sqrt (n : ℝ)) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 ≤ x1 + 0.94 * √x1) := by
  intro x hx hx'
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hx2 : (2 : ℝ) ≤ x := by
    have h2le : (2 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) := by norm_num
    linarith
  have hn : 2 ≤ ⌊x⌋₊ := by
    have h1 : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      have := Nat.le_floor hx2
      exact_mod_cast this
    exact_mod_cast h1
  have hfl : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
  have hn14 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ) := le_trans hfl hx'
  have hprime : ∀ q : ℕ, IsPrimePow q → q ≤ ⌊x⌋₊ →
      Chebyshev.psi (q : ℝ) ≤ (q : ℝ) + 0.94 * Real.sqrt (q : ℝ) := by
    intro q hq hqn
    exact h₁ q hq (le_trans (Nat.cast_le.mpr hqn) hn14)
  have hbound := h₂ ⌊x⌋₊ hn hn14 hprime
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  have hsqrt : Real.sqrt ((⌊x⌋₊ : ℕ) : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hfl
  have hnon : (0 : ℝ) ≤ 0.94 := by norm_num
  have := mul_le_mul_of_nonneg_left hsqrt hnon
  linarith
