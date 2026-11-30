import Mathlib

/-!
Cut `L-goldbach-cut-116181315c3ea7eac70472d0` (route `linnik-all-range`).

Premise 1/2 of `L-goldbach-cut-f826b164a0676981477d6e45`: under the Dirichlet GRH hypothesis,
for every even `N` with `N ≤ 2^65` and `(2^13 − 2)·2^61 + 4·10^18 < N` there is a weight
level `x6 ∈ [7,10]` whose weighted twelve-power-of-two Goldbach sum beats the error term.

The two range hypotheses are inconsistent: `(2^13 − 2)·2^61 = 8190·2^61 > 2^74 > 2^65`, so
no `N` satisfies both `N ≤ 2^65` and `(2^13 − 2)·2^61 + 4·10^18 < N`.  The statement is
therefore vacuously true; neither the GRH premise nor the evenness of `N` is needed.

The numeric comparison is the same style of argument as the accepted fleet proof of
`Conjectures.Cuts.Task39fd6b5a926f4243efaaaf86`.
-/

namespace Conjectures.Cuts.Task116181315c3ea7eac70472d0_aux

/-- The route threshold `(2^13 − 2)·2^61 + 4·10^18` lies strictly above `2^65`. -/
private lemma threshold_gt_two_pow_65 :
    (2 : ℕ) ^ (65 : ℕ) < ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) +
      (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) := by
  norm_num

end Conjectures.Cuts.Task116181315c3ea7eac70472d0_aux

theorem Conjectures.Cuts.Task116181315c3ea7eac70472d0 :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ x2 ≤ (2 : ℕ) ^ (65 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         ∃ (x6 : ℕ),           (7 : ℕ) ≤ x6 ∧             x6 ≤ (10 : ℕ) ∧               have x7 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));               have x8 : ℝ := ↑(x7 - (2 : ℕ));               have x9 : ℕ → ℝ := fun (x9 : ℕ) => if x9 = (1 : ℕ) ∨ x9 = x7 then (1 / 3 : ℝ) else if x9 = (2 : ℕ) ∨ x9 + (1 : ℕ) = x7 then (2 / 3 : ℝ) else (1 : ℝ);               have x10 : ℕ → ℝ := fun (x10 : ℕ) => Real.sin (Real.pi * ↑x10 / ↑x2) ^ (2 : ℕ);               have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.Ico (1 : ℕ) x11, ArithmeticFunction.vonMangoldt x12 * ArithmeticFunction.vonMangoldt (x11 - x12) * x10 x12 * x10 (x11 - x12);               have x12 : ℕ → ℝ := fun (x12 : ℕ) => ↑(x6.choose x12) * (-1 / 5 : ℝ) ^ x12 / (4 / 5 : ℝ) ^ x6;               have x13 : ℝ := ∑ x13 ∈ Finset.range (x6 + (1 : ℕ)), x12 x13 * ∑ x14 : Fin ((12 : ℕ) - x13) → Fin x7, (∏ x15 : Fin ((12 : ℕ) - x13), x9 (↑(x14 x15) + (1 : ℕ)) / x8) * if ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ)) < x2 then x11 (x2 - ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ))) else (0 : ℝ);               have x14 : ℕ → ℕ := fun (x14 : ℕ) => ∑ x15 : Fin x14 → Fin (4 : ℕ), if ∑ x16 : Fin x14, (2 : ℕ) ^ (↑(x15 x16) + (1 : ℕ)) < (24 : ℕ) then (1 : ℕ) else (0 : ℕ);               have x15 : ℝ := ∑ x15 ∈ Finset.Icc (1 : ℕ) x6, |x12 x15| * ↑(x14 ((12 : ℕ) - x15)) * ↑x2 * Real.log ↑x2 ^ (2 : ℕ) / x8 ^ ((12 : ℕ) - x15);               x15 + (1000 : ℝ) * √↑x2 * Real.log ↑x2 < x13 := by
  intro _hGRH x2 hle hgt _hEven
  exfalso
  have h := Conjectures.Cuts.Task116181315c3ea7eac70472d0_aux.threshold_gt_two_pow_65
  omega
