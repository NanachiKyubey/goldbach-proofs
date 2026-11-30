import Mathlib

-- child 1 zh: 小模数段（11 ≤ q ≤ 20）：同一显式误差界。
-- child 1 en: Small moduli (11 <= q <= 20): the same explicit error bound.
-- child 2 zh: 大模数段（21 ≤ q ≤ 30）：同一显式误差界。
-- child 2 en: Large moduli (21 <= q <= 30): the same explicit error bound.

theorem Conjectures.Cuts.Cut8e40b63f820780e28521637e
    (h1 : ∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (20 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with HMod.hMod x9 x1 = HMod.hMod x2 x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h2 : ∀ (x1 x2 x3 : ℕ), (21 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with HMod.hMod x9 x1 = HMod.hMod x2 x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with HMod.hMod x9 x1 = HMod.hMod x2 x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h11 h30 hlt hcop hbig
  by_cases hcut : x1 ≤ 20
  · exact h1 x1 x2 x3 h11 hcut hlt hcop hbig
  · exact h2 x1 x2 x3 (by omega) h30 hlt hcop hbig
