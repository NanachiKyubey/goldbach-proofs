import Conjectures.Goldbach.ExplicitPsiSubTheta
import Mathlib.Tactic.NormNum

theorem Conjectures.Cuts.Task54e0e9bc2a484cc8f544f48c : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → |∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 - ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, Real.log ↑x3| ≤ Real.log (4 : ℝ) * √↑x1 + (2 : ℝ) * ↑x1 ^ (1 / 3 : ℝ) * Real.log ↑x1) := by
  intro x hx
  have hmain := Conjectures.Goldbach.ExplicitPsiSubTheta (x : ℝ) (by exact_mod_cast hx)
  dsimp only at hmain
  rw [Nat.floor_natCast x] at hmain
  have hrange : Finset.range (x + 1) = insert 0 (Finset.Icc 1 x) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero : (0 : ℕ) ∉ Finset.Icc 1 x := by
    simp [Finset.mem_Icc]
  have hsum :
      (∑ n ∈ Finset.range (x + 1), ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n := by
    simp only [hrange, Finset.sum_insert hzero, ArithmeticFunction.map_zero, zero_add]
  have hfilter :
      (Finset.range (x + 1)).filter Nat.Prime = (Finset.Icc 1 x).filter Nat.Prime := by
    simp [hrange, Finset.filter_insert, Nat.not_prime_zero]
  rw [hsum, hfilter, abs_of_nonneg hmain.1]
  exact hmain.2
