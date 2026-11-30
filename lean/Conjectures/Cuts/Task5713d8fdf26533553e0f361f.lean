import Mathlib

namespace Conjectures.Cuts

theorem Task5713d8fdf26533553e0f361f :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → x2 ≤ Real.exp (200 : ℝ) → (3000 : ℝ) ≤ Real.log x2 → ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2 := by
  intros xB x2 hx1 hx2 hx3
  exfalso
  have hpos : (0 : ℝ) < x2 := lt_trans (by positivity) hx1
  have hl : Real.log x2 ≤ 200 := by
    have h := Real.log_le_log hpos hx2
    simpa using h
  linarith

end Conjectures.Cuts
