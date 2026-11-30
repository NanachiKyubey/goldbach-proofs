import Mathlib

-- child 1 zh: 在 3 ≤ q ≤ 30 与 x ≥ 8×10^9 上证明 BMOR ψ 误差的单侧上界。
-- child 1 en: Prove the upper one-sided BMOR psi error bound for small moduli.
-- child 2 zh: 在 3 ≤ q ≤ 30 与 x ≥ 8×10^9 上证明 BMOR ψ 误差的单侧下界。
-- child 2 en: Prove the lower one-sided BMOR psi error bound for small moduli.

theorem Conjectures.Cuts.Cut0d309da1f425cd0d42b3b3cb
    (hUpper : ∀ (q a x : ℕ), 3 ≤ q → q ≤ 105 → q ≤ 30 → a < q → Nat.Coprime a q →
      8000000000 ≤ x →
        (∑ n ∈ Finset.range (x + 1) with n % q = a % q,
          ArithmeticFunction.vonMangoldt n) - (x : ℝ) / (q.totient : ℝ) ≤
            (x : ℝ) / ((840 : ℝ) * Real.log x))
    (hLower : ∀ (q a x : ℕ), 3 ≤ q → q ≤ 105 → q ≤ 30 → a < q → Nat.Coprime a q →
      8000000000 ≤ x →
        -((x : ℝ) / ((840 : ℝ) * Real.log x)) ≤
          (∑ n ∈ Finset.range (x + 1) with n % q = a % q,
            ArithmeticFunction.vonMangoldt n) - (x : ℝ) / (q.totient : ℝ)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro q a x hq hq105 hq30 ha haq hx
  exact abs_le.mpr ⟨hLower q a x hq hq105 hq30 ha haq hx,
    hUpper q a x hq hq105 hq30 ha haq hx⟩
