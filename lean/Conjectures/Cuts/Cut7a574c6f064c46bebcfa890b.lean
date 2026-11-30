import Mathlib

-- child 1 zh: 在 31 ≤ q ≤ 105 与 x ≥ 8×10^9 上证明 BMOR ψ 误差的单侧上界。
-- child 1 en: Prove the upper one-sided BMOR psi error bound for large moduli.
-- child 2 zh: 在 31 ≤ q ≤ 105 与 x ≥ 8×10^9 上证明 BMOR ψ 误差的单侧下界。
-- child 2 en: Prove the lower one-sided BMOR psi error bound for large moduli.

theorem Conjectures.Cuts.Cut7a574c6f064c46bebcfa890b
    (hUpper : ∀ (q a x : ℕ), 31 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q →
      8000000000 ≤ x →
        (∑ n ∈ Finset.range (x + 1) with n % q = a % q,
          ArithmeticFunction.vonMangoldt n) - (x : ℝ) / (q.totient : ℝ) ≤
            (x : ℝ) / ((840 : ℝ) * Real.log x))
    (hLower : ∀ (q a x : ℕ), 31 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q →
      8000000000 ≤ x →
        -((x : ℝ) / ((840 : ℝ) * Real.log x)) ≤
          (∑ n ∈ Finset.range (x + 1) with n % q = a % q,
            ArithmeticFunction.vonMangoldt n) - (x : ℝ) / (q.totient : ℝ)) :
    (∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro q a x hq hq105 ha haq hx
  exact abs_le.mpr ⟨hLower q a x hq hq105 ha haq hx, hUpper q a x hq hq105 ha haq hx⟩
