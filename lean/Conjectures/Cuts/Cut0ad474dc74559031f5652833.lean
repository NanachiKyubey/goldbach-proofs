import Mathlib

/-!
Cut of `L-goldbach-cut-8a362d9d0893f8702fc3aac6` at the breakpoint 10^14.

The Mertens-type lower bound for the truncated prime harmonic sum is split into the
finite verification window and the analytic tail, which is the standard route for such
numerical bounds.

child 1 zh: 在有限窗口 10^12 < x ≤ 10^14 内验证严格截断素数和的下界。
child 1 en: Verify the strict truncated prime-sum lower bound on the finite window 10^12 < x ≤ 10^14.

child 2 zh: 在尾部 x > 10^14 上证明严格截断素数和的下界。
child 2 en: Prove the strict truncated prime-sum lower bound on the tail x > 10^14.
-/

theorem Conjectures.Cuts.Cut0ad474dc74559031f5652833
    (h₁ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (14 : ℕ) → Real.log (Real.log (↑x2 : ℝ)) + x1 - 2964e-9 / Real.log (↑x2 : ℝ) ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ))
    (h₂ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (14 : ℕ) < x2 → Real.log (Real.log (↑x2 : ℝ)) + x1 - 2964e-9 / Real.log (↑x2 : ℝ) ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → Real.log (Real.log (↑x2 : ℝ)) + x1 - 2964e-9 / Real.log (↑x2 : ℝ) ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) := by
  classical
  dsimp only
  intro x2 hx2
  by_cases hcut : x2 ≤ (10 : ℕ) ^ (14 : ℕ)
  · exact h₁ x2 hx2 hcut
  · exact h₂ x2 (lt_of_not_ge hcut)
