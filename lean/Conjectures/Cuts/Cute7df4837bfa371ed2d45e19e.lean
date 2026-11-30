import Mathlib

-- Range split of the frozen window [10^6, 10^10] at 10^8.
-- child 1 zh: 低段 [10^6, 10^8] 上的双侧切比雪夫 ψ 误差界 0.94√x。
-- child 1 en: Two-sided Chebyshev psi error bound 0.94 sqrt(x) on the low segment [10^6, 10^8].
-- child 2 zh: 高段 [10^8, 10^10] 上的同一双侧误差界。
-- child 2 en: The same two-sided error bound on the high segment [10^8, 10^10].
--
-- Motivation: the certificate work for this window is segmented by magnitude
-- (the [10^6, 10^8] segment needs only a moderate-height verified zero table,
-- while [10^8, 10^10] needs the larger table). Splitting the range lets the two
-- segments be certified independently and in parallel. This differs from the
-- existing cut (run 1795890387253610), which splits by one-sided upper/lower
-- bounds over the whole window; here each premise keeps the full two-sided
-- bound but restricts the range. The two premises are independent closed
-- propositions, and the parent follows by a case split on x ≤ 10^8.

theorem Conjectures.Cuts.Cute7df4837bfa371ed2d45e19e
    (h₁ : ∀ (x : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (8 : ℕ) →
      |Chebyshev.psi x - x| ≤ 0.94 * √x)
    (h₂ : ∀ (x : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (10 : ℕ) →
      |Chebyshev.psi x - x| ≤ 0.94 * √x) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx6 hx10
  by_cases h : x ≤ (10 : ℝ) ^ (8 : ℕ)
  · exact h₁ x hx6 h
  · exact h₂ x (not_le.mp h).le hx10
