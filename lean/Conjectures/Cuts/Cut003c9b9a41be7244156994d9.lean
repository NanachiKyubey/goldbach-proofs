import Mathlib

-- child 1 zh: 在 3 ≤ x1 ≤ 30 且 x1 为奇数、x ≥ 8×10^9 时证明 BMOR ψ 误差的单侧上界。
-- child 1 en: Prove the upper one-sided BMOR psi error bound for odd moduli 3 <= x1 <= 30 with x >= 8e9.
-- child 2 zh: 在 3 ≤ x1 ≤ 30 且 x1 为奇数、x ≥ 8×10^9 时证明 BMOR ψ 误差的单侧下界。
-- child 2 en: Prove the lower one-sided BMOR psi error bound for odd moduli 3 <= x1 <= 30 with x >= 8e9.

theorem Conjectures.Cuts.Cut003c9b9a41be7244156994d9
    (hUpper : ∀ (x1 x2 x3 : ℕ), 3 ≤ x1 → x1 ≤ 105 → x1 ≤ 30 → Odd x1 → x2 < x1 → x2.Coprime x1 →
      8000000000 ≤ x3 →
        (∑ x11 ∈ Finset.range (x3 + 1) with x11 % x1 = x2 % x1,
          ArithmeticFunction.vonMangoldt x11) - (x3 : ℝ) / (x1.totient : ℝ) ≤
            (x3 : ℝ) / ((840 : ℝ) * Real.log x3))
    (hLower : ∀ (x1 x2 x3 : ℕ), 3 ≤ x1 → x1 ≤ 105 → x1 ≤ 30 → Odd x1 → x2 < x1 → x2.Coprime x1 →
      8000000000 ≤ x3 →
        -((x3 : ℝ) / ((840 : ℝ) * Real.log x3)) ≤
          (∑ x11 ∈ Finset.range (x3 + 1) with x11 % x1 = x2 % x1,
            ArithmeticFunction.vonMangoldt x11) - (x3 : ℝ) / (x1.totient : ℝ)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Odd x1 → x2 < x1 →
      x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 hx1 hx105 hx30 hodd hx2 hcop hx
  exact abs_le.mpr ⟨hLower x1 x2 x3 hx1 hx105 hx30 hodd hx2 hcop hx,
    hUpper x1 x2 x3 hx1 hx105 hx30 hodd hx2 hcop hx⟩
