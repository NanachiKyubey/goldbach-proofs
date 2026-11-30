import Mathlib

open scoped BigOperators

-- L-goldbach-cut-08edea89fbe5455afb739a8c
-- Every pair (a,b) of the set x2 B N satisfies a^4 <= N, so Nat.le_sqrt twice gives
-- a <= Nat.sqrt (Nat.sqrt N). The sum runs over the pairs with a > Nat.sqrt (Nat.sqrt N),
-- hence over the empty finset, and the bound holds with x7 = 1 and x8 = 2.

theorem Conjectures.Cuts.Task08edea89fbe5455afb739a8c : have x1 : ℕ → ℕ → NNReal := fun (x1 x2 : ℕ) => (Finset.range x2).sup fun (x3 : ℕ) => if x3.Coprime x2 then NNReal.mk |∑ x4 ∈ Finset.Ioc (0 : ℕ) x1 with x4 % x2 = x3, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4 - (↑x1 : ℝ) / (↑x2.totient : ℝ)| (abs_nonneg (∑ x4 ∈ Finset.Ioc (0 : ℕ) x1 with x4 % x2 = x3, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4 - (↑x1 : ℝ) / (↑x2.totient : ℝ))) else (0 : NNReal); have x2 : ℝ → ℕ → Finset (ℕ × ℕ) := fun (x2 : ℝ) (x3 : ℕ) =>   have x4 : ℕ := ⌊(↑x3 : ℝ) ^ (1 / 2 : ℝ)⌋₊;   have x5 : ℕ := ⌊(↑x3 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x3 : ℝ) ^ x2⌋₊;   {x6 ∈ (Finset.Icc (1 : ℕ) x4).product (Finset.Icc (1 : ℕ) x4) | Nat.Prime x6.2 ∧ x3 < x6.2 ^ (4 : ℕ) ∧ x6.1 ^ (4 : ℕ) ≤ x3 ∧ x5 < x6.1 * x6.2 ∧ x6.1 * x6.2 ≤ x4}; ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∃ (x8 : ℕ), ∀ (x9 : ℕ), x8 ≤ x9 → ∑ x11 ∈ x2 x4 x9 with ¬x11.1 ≤ x9.sqrt.sqrt, (↑(x1 x9 (x11.1 * x11.2)) : ℝ) ≤ x7 * (↑x9 : ℝ) / Real.log (↑x9 : ℝ) ^ x3 := by
  intro x1 x2 A B hA hB
  refine ⟨1, one_pos, 2, fun x9 hx9 => ?_⟩
  have hsum : (∑ x11 ∈ x2 B x9 with ¬x11.1 ≤ x9.sqrt.sqrt,
      (↑(x1 x9 (x11.1 * x11.2)) : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro x11 hx11
    rw [Finset.mem_filter] at hx11
    exfalso
    have hmem := hx11.1
    dsimp [x2] at hmem
    rw [Finset.mem_filter] at hmem
    have h4 : x11.1 ^ (4 : ℕ) ≤ x9 := hmem.2.2.2.1
    have h4' : (x11.1 ^ 2) ^ 2 ≤ x9 := by
      convert h4 using 1
      ring
    have hle2 : x11.1 ^ 2 ≤ x9.sqrt := Nat.le_sqrt'.mpr h4'
    have hle : x11.1 ≤ x9.sqrt.sqrt := Nat.le_sqrt'.mpr hle2
    exact hx11.2 hle
  rw [hsum]
  have hx9r : (1 : ℝ) < (x9 : ℝ) := by
    have h2 : (2 : ℕ) ≤ x9 := hx9
    exact_mod_cast (by omega : 1 < x9)
  have hlog : 0 < Real.log (x9 : ℝ) := Real.log_pos hx9r
  have hrpow : 0 < Real.log (x9 : ℝ) ^ A := Real.rpow_pos_of_pos hlog A
  exact div_nonneg (by positivity) (le_of_lt hrpow)
