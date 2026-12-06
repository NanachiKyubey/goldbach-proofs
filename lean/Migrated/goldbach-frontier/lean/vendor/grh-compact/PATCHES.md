# Backport Patches for Vendored Compact GRH Proof

- **Upstream repository:** `https://github.com/lsernau/grh-lean`
- **Pinned upstream commit:** `72fead102f663d5c7a407964a13dc0cf9d977207` (subtree `grh-compact/src`)
- **Upstream target toolchain:** Lean v4.35.0 + Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Backport target toolchain:** Lean v4.33.1 + Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
- **Unified diff:** [backport-v4.33.1.diff](backport-v4.33.1.diff) (58 files: 57 modified upstream modules + 1 added compatibility module `src/Lib/General/Compat433.lean`)

## Invariants

- **`src/Statements.lean` and `src/Main.lean` are byte-identical to upstream commit `72fead102f663d5c7a407964a13dc0cf9d977207`.**
- No `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `opaque` was added anywhere.
- All modifications are proof-body adjustments, tactic-script adjustments, elaboration options, explicit ring arguments forced by Mathlib v4.33.1 signatures, or the single identifier rename `nabla` -> `borelNabla` required to coexist with `PrimeNumberTheoremAnd.Wiener`.

## Summary of Changes

### 1. Compatibility module (`src/Lib/General/Compat433.lean`, new file, imported by `src/Lib/General/LinearAlgebra/Base.lean`)

Provides lemmas and aliases introduced in Mathlib between `0df444a` and `56a0058`, each proved directly from Mathlib `0df444a`:

- `ite_eq_left/right`, `dite_eq_left/right` (aliases of `if_pos`/`if_neg`/`dif_pos`/`dif_neg`)
- `IsConcreteLE.{le_iff,not_le_iff_exists,lt_iff_le_and_exists,exists_of_lt}` (`SetLike.*`)
- `Matrix.linearIndependent_{row,col}_iff_isUnit` (from `rows`/`cols`)
- `HasUniqueDiv` / `HasUniqueRoots` (abbreviations for `IsAddTorsionFree` / `IsMulTorsionFree`) and `HasUniqueDiv.of_isTorsionFree`
- `Finset.{prod_le_prod₀,prod_le_one₀,one_le_prod₀,prod_le_prod_of_subset_of_one_le₀,prod_le_prod_of_subset_of_le_one₀,prod_lt_prod₀,prod_lt_prod_of_nonempty₀}`
- `List.prod_le_pow_length`, `List.sum_le_length_nsmul`
- `multiplicity_eq_zero_of_not_dvd`, `isIntegral_ratCast_iff`, `PowerSeries.order_zero_of_isUnit`
- `MvPowerSeries.inv_pow` (`@[simp]`), `LinearMap.coe_add` (`@[simp]`), `LinearMap.baseChange_eq_lTensor`
- `WithZero.{inv_exp,exp_le_one_iff,exp_lt_one_iff,one_le_exp_iff,one_lt_exp_iff}` (`@[simp]`) and erasing `WithZero.exp_neg` from the default `simp` set
- `CategoryTheory.Limits.Pi.lift_comp_π(_assoc,_apply)`, `CategoryTheory.Functor.Elements.homMk`
- `Subgroup`/`AddSubgroup.isClosed_of_discreteTopology`, `Subgroup`/`AddSubgroup`/`MonoidHom`/`AddMonoidHom.tendsto_coe_cofinite_of_isDiscrete`
- `TensorProduct.inductionOn` (`@[elab_as_elim, induction_eliminator]`)
- `HasEnoughRootsOfUnity.exists_isPrimitiveRoot`, `Set.equivOfEq` (`_apply`, `_symm_apply`)
- `DoubleCoset.mk_mem_mul`, `DoubleCoset.mk_mul_mem`

### 2. Identifier rename for coexistence with `PrimeNumberTheoremAnd` (9 files)

**Statement change (identifier rename only, definition body unchanged):** the root-level definition `nabla` (module of Borel semi-invariants) clashes with the root-level definition `nabla` in `PrimeNumberTheoremAnd.Wiener`. Importing `Main` together with `PrimeNumberTheoremAnd.Wiener` in a single Lean environment otherwise fails with an environment name collision. Every standalone token `nabla` (20 occurrences) was renamed to `borelNabla` in:

- `src/Lib/General/Algebra/ZerosCostDegree.lean`
- `src/Lib/GLn/SchurModule/{Nabla,SchurMatrix,Interlacing,Bordering,MinorBasis}.lean`
- `src/Lib/GLn/Branching/{Branching,BranchingVector}.lean`
- `src/Lib/GaloisRep/WeightCongruence/WeightCongruence.lean`

Compound names (`mem_nabla`, `nablaBasis`, `nablaFam`, etc.) are unchanged. `Statements.lean` and `Main.lean` are unaffected.

### 3. Explicit ring arguments in Mathlib v4.33.1 notation (7 files, notation-only statement adjustments)

In Mathlib `0df444a`, `MvPowerSeries.pderiv` and `PowerSeries.derivative` (`d⁄dX`) take the coefficient ring explicitly rather than implicitly. Explicit ring arguments (representing the identical mathematical term) were supplied in:

- `src/Lib/General/Algebra/ZerosCostDegree.lean` (`jet_mul_X`)
- `src/Lib/General/Algebra/JetChainRule.lean` (`map_pderiv`, `pderiv_subst`)
- `src/Lib/CM/LocalHeight/IntegralParameter.lean`
- `src/Lib/CM/KroneckerLimit/LogTheta.lean`
- `src/Lib/CM/FormalGroup/FormalHeight.lean`
- `src/New/Curve/FormalParameter.lean`
- `src/New/Curve/ThetaProducts.lean`

### 4. Proof-body, instance, and option adjustments (43 additional files)

- **Instance list update:** `src/Lib/General/LinearAlgebra/Base.lean` (`IsAffineAddMonoid.toIsAddTorsionFree`, `IsAffineAddMonoid.toFG`, plus `import Lib.General.Compat433`).
- **`List.TFAE.out` 0-based indexing:** `src/Lib/Cohomology/Hodge/CupProduct.lean`, `src/Lib/Cohomology/Etale/RelativeChains.lean`, `src/Lib/Shimura/AbelianScheme/ThetaFamily.lean`, `src/New/Filling/AmplitudeSums.lean`.
- **`CategoryTheory.Functor.Elements` Sigma representation:** `src/Lib/Cohomology/Etale/BijectiveComparisons.lean`, `src/Lib/Cohomology/ProperBaseChange/PointwiseTests.lean`, `src/Lib/PadicComparison/Duality/MovingKernel.lean`, `src/Lib/PadicComparison/Duality/IntegrationOverLine.lean`, `src/Lib/Cohomology/ProjectiveLine/NormalizationPullback.lean`.
- **`DoubleCoset.eq` / `DoubleCoset.mk_out_eq_mul` signatures:** `src/Lib/Adelic/Hecke/ClassMean.lean`, `src/Lib/General/Groups/CompactMean.lean`, `src/Lib/Shimura/ThetaModuli/UniversalFamily.lean`, `src/New/RealPlace/VolumeKernel.lean`, `src/New/Filling/BlockBound.lean`.
- **`WithZero.inv_exp` local `simp` direction:** `src/Lib/ClassField/Places/AdeleNorm.lean`, `src/Lib/Weil/Unramified/HeckeGL.lean`, `src/Lib/LocalGL/Iwahori/HeckeCounts.lean`, `src/Lib/LocalGL/Iwahori/SortedExponents.lean`.
- **`backward.isDefEq.respectTransparency false` option:** `src/Lib/LocalGL/Green/CuspidalInnerProduct.lean`, `src/Lib/Shimura/ThetaNormality/NormalGeneration.lean`, `src/Lib/Shimura/IntegralModel/NeatLevel.lean`, `src/New/Curve/JetDivisibility.lean`.
- **`MvPolynomial.coeff` vs `AddMonoidAlgebra.coeff`:** `src/Lib/GLn/SchurModule/Interlacing.lean`, `src/New/TwistedHecke/RootLemma.lean`.
- **`MvPowerSeries.pderiv` inside proofs:** `src/Lib/CM/LocalHeight/EulerAdditionFormula.lean`, `src/New/Curve/DepthPairs.lean`.
- **Other Mathlib `0df444a` API / tactic differences (proof-only):** `src/Lib/Adelic/Adeles/CoprimeValuation.lean`, `src/Lib/Cyclotomic/Voronoi/StickelbergerInteger.lean`, `src/Lib/General/LinearAlgebra/BlockDiagonalDet.lean`, `src/Lib/Weil/Construction/GaussSumSign.lean`, `src/New/RealPlace/FlatCharts.lean`, `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean`, `src/New/Heights/OneDeterminant.lean`, `src/Lib/Weil/Periods/BesselIntegral.lean`, `src/Lib/Cohomology/PointClass/LinePointClass.lean`, `src/Lib/SiegelWeil/OneVector/OneVector.lean`, `src/New/Selmer/RibetFirstOrder.lean`, `src/New/Selmer/RootsOfUnityPoints.lean`, `src/New/Filling/ThinClasses.lean`, `src/Lib/Cohomology/PointClass/GaloisRep.lean`, `src/New/RealPlace/BandLimits.lean`, `src/New/Selmer/FitTwistsExist.lean`.

See [backport-v4.33.1.diff](backport-v4.33.1.diff) for the exact line-by-line patch.
