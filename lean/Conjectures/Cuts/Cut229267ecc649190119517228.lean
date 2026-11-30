import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- child 1 zh: 真素数幂差值上界：对 x ≥ 2，完整 von Mangoldt 和与纯素数对数和之差的绝对值至多为 log 4·√x + 2·x^(1/3)·log x。
-- child 1 en: Proper prime-power surplus bound: for x >= 2, the full von Mangoldt sum differs from the prime-only log sum by at most log 4 * sqrt x + 2 * x^(1/3) * log x.
-- child 2 zh: 纯素数 Chebyshev θ 主项误差界：对 x ≥ 10¹²，纯素数对数和与 x 之差的绝对值不超过扣除素数幂与筛余量后的显式预算。
-- child 2 en: Prime-only Chebyshev theta error bound: for x >= 10^12, the prime-only log sum differs from x by at most x/(8400 log x) minus the prime-power and sieve margins.

theorem Conjectures.Cuts.Cut229267ecc649190119517228
    (h₁ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 →
      |(∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3) -
        (∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, Real.log (↑x3 : ℝ))| ≤
        Real.log (4 : ℝ) * Real.sqrt (↑x1 : ℝ) +
          (2 : ℝ) * (↑x1 : ℝ) ^ (1 / 3 : ℝ) * Real.log (↑x1 : ℝ))
    (h₂ : ∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x1 →
      |(∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, Real.log (↑x3 : ℝ)) -
        (↑x1 : ℝ)| ≤
        (↑x1 : ℝ) / ((8400 : ℝ) * Real.log (↑x1 : ℝ)) -
          (Real.log (4 : ℝ) * Real.sqrt (↑x1 : ℝ) +
            (2 : ℝ) * (↑x1 : ℝ) ^ (1 / 3 : ℝ) * Real.log (↑x1 : ℝ) +
            (3 : ℝ) * Real.log (↑x1 : ℝ))) :
    (∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x1 → |∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 - ↑x1| ≤ ↑x1 / ((8400 : ℝ) * Real.log ↑x1) - (3 : ℝ) * Real.log ↑x1) := by
  intro x hx
  let ψ : ℝ := ∑ n ∈ Finset.range (x + 1), ArithmeticFunction.vonMangoldt n
  let θ : ℝ := ∑ p ∈ Finset.range (x + 1) with Nat.Prime p, Real.log (p : ℝ)
  have hx₂ : (2 : ℕ) ≤ x :=
    (by norm_num : (2 : ℕ) ≤ (10 : ℕ) ^ (12 : ℕ)).trans hx
  have hψ := h₁ x hx₂
  have hθ := h₂ x hx
  change |ψ - θ| ≤ _ at hψ
  change |θ - (x : ℝ)| ≤ _ at hθ
  change |ψ - (x : ℝ)| ≤ _
  calc
    |ψ - (x : ℝ)| = |(ψ - θ) + (θ - (x : ℝ))| := by
      congr 1 <;> ring
    _ ≤ |ψ - θ| + |θ - (x : ℝ)| := abs_add_le _ _
    _ ≤ _ := by linarith only [hψ, hθ]
