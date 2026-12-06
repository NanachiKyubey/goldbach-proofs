import Goldbach.Exceptional
import Goldbach.Fourier
import Goldbach.ModelMajor
import Goldbach.ModelCount
import Goldbach.MajorArcGRH
import Goldbach.MajorArcSqrt
import Goldbach.Ternary

/-!
# Goldbach.Main: exceptional sets for sums and differences of two primes, under GRH

Every theorem here has the Riemann hypothesis for Dirichlet L-functions as the explicit
hypothesis `H : DirichletLZerosOnLine` (the statement of the vendored GRH proof,
`Statements.lean`) and nothing else: the interface statements of `Goldbach.Defs` are
discharged by `Goldbach.Fourier`, `Goldbach.ModelMajor`, `Goldbach.ModelCount`,
`Goldbach.MajorArcGRH` and `Goldbach.MajorArcSqrt`, and the assembly is `Goldbach.Exceptional`.

* `sumPackage`, `diffPackage`: the circle-method packages of `Goldbach.Defs3`.
* Exponent `1/2`: `goldbach_exceptional_half` (sums), `goldbach_diffAt_exceptional_half`,
  `goldbach_diff_exceptional_half_range`, `goldbach_diff_exceptional_half`,
  `goldbach_signed_exceptional_half`.
* Exponent `2/3` (uses only the linear major-arc bound `MajorArcBound`):
  `goldbach_sum_exceptional`, `goldbach_diff_exceptional`, `goldbach_signed_exceptional`.
* Exponent `3/4` (does not use `SelbergGLog`): `goldbach_sum_exceptional_three_quarters`,
  `goldbach_diff_exceptional_three_quarters`, `goldbach_signed_exceptional_three_quarters`.
* Corollaries through `Goldbach.Ternary`: `goldbach_three_primes`, `goldbach_four_primes`.
-/

namespace Goldbach

/-! ## The circle-method packages -/

/-- The circle-method package for sums, under GRH. -/
theorem sumPackage (H : DirichletLZerosOnLine) : SumPackage :=
  sumPackage_of (majorArcSqrtBound H) modelMajorArcBoundSharp modelWeightBound
    totientLowerBound modelSumLower modelL2Bound selbergGLog

/-- The circle-method package for differences, under GRH. -/
theorem diffPackage (H : DirichletLZerosOnLine) : DiffPackage :=
  diffPackage_of (majorArcSqrtBound H) modelMajorArcBoundSharp modelWeightBound
    totientLowerBound modelDiffLower modelL2Bound selbergGLog

/-! ## Exponent 1/2 -/

/-- **Sums, exponent 1/2.**  Under GRH for Dirichlet L-functions, the number of even
`n ∈ [X, 2X]` that are not a sum of two primes is `≪ X^(1/2) (log X)^B`. -/
theorem goldbach_exceptional_half (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B :=
  sum_exceptional_half_of_package fourierSumBound (sumPackage H)

/-- **Differences in a dyadic window, exponent 1/2.**  Under GRH, the number of even
`n ∈ [X, 2X]` that are not a difference `q − p` of primes with `q ≤ 4X` is
`≪ X^(1/2) (log X)^B`. -/
theorem goldbach_diffAt_exceptional_half (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B :=
  diff_exceptional_half_of_package fourierDiffBound (diffPackage H)

/-- **Differences, exponent 1/2, bound in `X`.**  Under GRH, the number of even `h ≤ X` that
are not a difference `q − p` of primes with `q ≤ Y` is `≪ X^(1/2) (log X)^B`, uniformly in
`Y ≥ 4X`. -/
theorem goldbach_diff_exceptional_half_range (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B :=
  diff_exceptional_half_of_package_range fourierDiffBound (diffPackage H)

/-- **Differences, exponent 1/2.**  Under GRH, the number of even `h ≤ X` that are not a
difference `q − p` of primes with `q ≤ Y`, `Y ≥ 4X`, is `≪ Y^(1/2) (log Y)^B`. -/
theorem goldbach_diff_exceptional_half (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (Y : ℝ) ^ (1/2 : ℝ) * (Real.log Y) ^ B :=
  diff_exceptional_half_of fourierDiffBound (majorArcSqrtBound H) modelMajorArcBoundSharp
    modelWeightBound totientLowerBound modelDiffLower modelL2Bound selbergGLog

/-- **Signed problem, exponent 1/2.**  Under GRH, the number of even `n ∈ [X, 2X]` that are
neither a sum of two primes nor a difference of two primes `≤ 8X` is
`≪ X^(1/2) (log X)^B`. -/
theorem goldbach_signed_exceptional_half (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B :=
  signed_exceptional_half_of fourierSumBound (majorArcSqrtBound H) modelMajorArcBoundSharp
    modelWeightBound totientLowerBound modelSumLower modelL2Bound selbergGLog

/-! ## Exponent 2/3 (linear major-arc bound) -/

/-- **Sums, exponent 2/3.** -/
theorem goldbach_sum_exceptional (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (2/3 : ℝ) * (Real.log X) ^ 5 :=
  sum_exceptional_of_log fourierSumBound modelMajorArcBound modelWeightBound totientLowerBound
    modelSumLower modelL2Bound (majorArcBound H) selbergGLog

/-- **Differences, exponent 2/3.** -/
theorem goldbach_diff_exceptional (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (Y : ℝ) ^ (2/3 : ℝ) * (Real.log Y) ^ 5 :=
  diff_exceptional_of_log fourierDiffBound modelMajorArcBound modelWeightBound
    totientLowerBound modelDiffLower modelL2Bound (majorArcBound H) selbergGLog

/-- **Signed problem, exponent 2/3.** -/
theorem goldbach_signed_exceptional (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (2/3 : ℝ) * (Real.log X) ^ 5 :=
  signed_exceptional_of_log fourierSumBound modelMajorArcBound modelWeightBound
    totientLowerBound modelSumLower modelL2Bound (majorArcBound H) selbergGLog

/-! ## Exponent 3/4 (without `SelbergGLog`) -/

/-- **Sums, exponent 3/4.** -/
theorem goldbach_sum_exceptional_three_quarters (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (3/4 : ℝ) * (Real.log X) ^ 4 :=
  sum_exceptional_of fourierSumBound modelMajorArcBound modelWeightBound totientLowerBound
    modelSumLower modelL2Bound (majorArcBound H)

/-- **Differences, exponent 3/4.** -/
theorem goldbach_diff_exceptional_three_quarters (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (Y : ℝ) ^ (3/4 : ℝ) * (Real.log Y) ^ 4 :=
  diff_exceptional_of fourierDiffBound modelMajorArcBound modelWeightBound totientLowerBound
    modelDiffLower modelL2Bound (majorArcBound H)

/-- **Signed problem, exponent 3/4.** -/
theorem goldbach_signed_exceptional_three_quarters (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (3/4 : ℝ) * (Real.log X) ^ 4 :=
  signed_exceptional_of fourierSumBound modelMajorArcBound modelWeightBound totientLowerBound
    modelSumLower modelL2Bound (majorArcBound H)

/-! ## Three and four primes -/

/-- The exponent-1/2 bound in the shape `Goldbach.SumExceptionalBound`. -/
theorem goldbach_sumExceptionalBound_half (H : DirichletLZerosOnLine) :
    ∃ B : ℕ, SumExceptionalBound (1 / 2) B := by
  obtain ⟨C, B, hC, h⟩ := goldbach_exceptional_half H
  refine ⟨B, ?_⟩
  unfold SumExceptionalBound
  exact ⟨C, hC, h⟩

/-- The exponent-2/3 bound in the shape `Goldbach.SumExceptionalBound`. -/
theorem goldbach_sumExceptionalBound (H : DirichletLZerosOnLine) :
    SumExceptionalBound (2 / 3) 5 := by
  unfold SumExceptionalBound
  exact goldbach_sum_exceptional H

/-- The exponent-3/4 bound in the shape `Goldbach.SumExceptionalBound`. -/
theorem goldbach_sumExceptionalBound_three_quarters (H : DirichletLZerosOnLine) :
    SumExceptionalBound (3 / 4) 4 := by
  unfold SumExceptionalBound
  exact goldbach_sum_exceptional_three_quarters H

/-- Under GRH for Dirichlet L-functions, every sufficiently large odd number is a sum of
three primes (through the exceptional-set bound and `Goldbach.Ternary`). -/
theorem goldbach_three_primes (H : DirichletLZerosOnLine) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Odd n →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  obtain ⟨B, hB⟩ := goldbach_sumExceptionalBound_half H
  exact three_primes_of_sumExceptionalBound (by norm_num) hB

/-- Under GRH for Dirichlet L-functions, every sufficiently large even number is a sum of
four primes. -/
theorem goldbach_four_primes (H : DirichletLZerosOnLine) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n →
      ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p + q + r + s = n := by
  obtain ⟨B, hB⟩ := goldbach_sumExceptionalBound_half H
  exact four_primes_of_sumExceptionalBound (by norm_num) hB

end Goldbach
