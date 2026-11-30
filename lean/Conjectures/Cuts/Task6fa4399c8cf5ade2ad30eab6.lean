import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

theorem Conjectures.Cuts.Task6fa4399c8cf5ade2ad30eab6 : (∀ (x1 : ℕ), (50 : ℕ) ≤ x1 → ∑ x3 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) with x1 < x3 ∧ (50 : ℕ) * x3 < (51 : ℕ) * x1, ArithmeticFunction.vonMangoldt x3 * ArithmeticFunction.vonMangoldt (x3 + (2 : ℕ)) = ∑ x3 ∈ Finset.range (((51 : ℕ) * x1 - (1 : ℕ)) / (50 : ℕ) + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 * ArithmeticFunction.vonMangoldt (x3 + (2 : ℕ)) - ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 * ArithmeticFunction.vonMangoldt (x3 + (2 : ℕ))) := by
  intro X hX
  have hset : (Finset.range (2 * X + 1)).filter (fun x => X < x ∧ 50 * x < 51 * X)
      = Finset.Ico (X + 1) ((51 * X - 1) / 50 + 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hset]
  exact Finset.sum_Ico_eq_sub _ (by omega)
