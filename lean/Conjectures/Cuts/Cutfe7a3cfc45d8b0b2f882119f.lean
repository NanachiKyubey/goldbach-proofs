import Mathlib

-- child 1 zh: 给出从 exp 1500 起的切比雪夫 θ 函数显式误差界
-- child 1 en: Explicit error bound for the Chebyshev theta function above exp 1500
-- child 2 zh: 由该误差界推出素数倒数和的默滕斯下界
-- child 2 en: Transfer the theta error bound to a Mertens lower bound for the prime reciprocal sum

theorem Conjectures.Cuts.Cutfe7a3cfc45d8b0b2f882119f
    (h₁ : ∀ t : ℝ, Real.exp (1500 : ℝ) ≤ t →
      |Chebyshev.theta t - t| ≤ (1 / 1000000 : ℝ) * t / Real.log t)
    (h₂ : (∀ t : ℝ, Real.exp (1500 : ℝ) ≤ t →
      |Chebyshev.theta t - t| ≤ (1 / 1000000 : ℝ) * t / Real.log t) →
      ∀ n : ℕ, Real.exp (1500 : ℝ) ≤ (n : ℝ) →
        Real.log (Real.log (n : ℝ)) +
          (Real.eulerMascheroniConstant +
            ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑p) + (1 : ℝ) / ↑↑p)) -
          2964e-9 / Real.log (n : ℝ) ≤
        ∑ p ∈ Finset.range n with Nat.Prime p, (1 : ℝ) / ↑p) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), Real.exp (100 : ℝ) < ↑x2 → x2 ≤ ⌈Real.exp (3000 : ℝ)⌉₊ → (1500 : ℝ) ≤ Real.log ↑x2 → Real.log (1500 : ℝ) ≤ Real.log (Real.log ↑x2) → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x7 ∈ Finset.range x2 with Nat.Prime x7, (1 : ℝ) / ↑x7) := by
  dsimp only
  intro n h100 _h3000 h1500 _hloglog
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos (100 : ℝ)).trans h100
  have hn1500 : Real.exp (1500 : ℝ) ≤ (n : ℝ) := by
    rw [← Real.exp_log hn_pos]
    exact Real.exp_le_exp.mpr h1500
  exact h₂ h₁ n hn1500
