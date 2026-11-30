# BuchstabSwitchingK2 · 1 + 2 under Dirichlet GRH · v2

[论文 PDF](../paper/k2/main.pdf) · [LaTeX 源稿](../paper/k2/main.tex) · [v2 验收记录](reproduction-reports/v2-2026-11-29.md)

对每个偶数 $N \ge 4\times10^{18}$，Lean 定理给出 $N=p+m$，其中 $p$ 是素数、$m>0$，且按重数计算的素因子数 $\Omega(m)\le 2$。这个范围的唯一数学前提是 Dirichlet $L$ 函数在 $\Re(s)>1/2$ 的非消失性。对所有偶数 $N\ge4$ 的推论另取显式前提 `External.SmallEvenPremise`，即 $4\le N<4\times10^{18}$ 内每个偶数是两个素数之和。

| Lean 声明（命名空间 `BuchstabSwitchingK2`） | 范围 | 前提 |
| --- | --- | --- |
| `chen_above_4e18_pure_grh` | 偶数 $N\ge4\times10^{18}$ | `External.DirichletLNonvanishingRightOfHalf` |
| `all_even_one_plus_two_pure_grh` | 偶数 $N\ge4$ | 同上，加 `External.SmallEvenPremise` |

v1 把 13 个分块的 rounded 证书保留为显式前提。v2 已编译全部 18 个分块的 264 个 rounded 分片，并将结果接入顶层定理。[顶层定理源码](BuchstabSwitchingK2/AllEvenOnePlusTwo.lean) · [有限范围装配](BuchstabSwitchingK2/FiniteSlabs/FiniteSlabTheorem.lean) · [rounded 分片汇总](BuchstabSwitchingK2/FiniteSlabs/SwAuditChunks/SwF1RoundedAll.lean)

## 复现 v2

在这个版本的仓库中执行以下命令。应保留 `git rev-parse HEAD` 的输出以锁定实际复现的版本。[项目仓库](https://github.com/Visio-Vanitas/buchstab-switching)

```sh
git rev-parse HEAD
cd k2
lake env lean --version
lake exe cache get
lake build Challenge BuchstabSwitchingK2
lake env lean AxiomsCheckK2.lean
python3 scripts/quick_verify.py
lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo
```

本次开发机在已有分片缓存的基础上编译最终入口。四个顶层定理的公理清单均为 `[propext, Classical.choice, Quot.sound]`；快速检查通过 4/4；Lean 内核回放 `BuchstabSwitchingK2.AllEvenOnePlusTwo` 成功。各步日志、统计及外部检查状态见[开发机验收记录](reproduction-reports/v2-2026-11-29.md)。[第三方复现说明](reproduction-reports/README.md)

## English overview

Under Dirichlet GRH, every even integer at least $4\times10^{18}$ is the sum of a prime and a positive integer with at most two prime factors counted with multiplicity. The all-even corollary adds the finite small-even premise. Version 2 discharges the rounded certificate assumptions that remained explicit in version 1.

## Toolchain & Upstream GRH Pin

- **Lean:** `leanprover/lean4:v4.36.0` (`lean-toolchain`)
- **Mathlib:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lakefile.toml`, `lake-manifest.json`;
  zero `native_decide` anywhere in the codebase)
- **Pinned GRH Statement:** `DirichletLNonvanishingRightOfHalf` is copied verbatim in
  [`Challenge.lean`](Challenge.lean), [`DirichletGRH.lean`](BuchstabSwitchingK2/External/CharacterSums/DirichletGRH.lean),
  and [`CitedPremisesK2.lean`](BuchstabSwitchingK2/External/CitedPremisesK2.lean) from
  [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/src/Statements.lean`), where
  `LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf` is proved.
  [`AxiomsCheckK2.lean`](AxiomsCheckK2.lean) verifies definitional agreement (`Iff.rfl`) across all
  five challenge predicates (`AllEvenPrimePlusAlmostPrime`, `DirichletLNonvanishingRightOfHalf`,
  `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine`, and `RiemannZetaZerosOnLine`).

## Pure-GRH & Unconditional Kernel Scope

- **Unconditional Foundations (`BuchstabSwitchingK2/Core/`, `Sieve/`, `External/`)**:
  - Chen `1 + 2` combinatorial switching (`switchingBalance1p2`, `varWeightSwitchingBalance1p2`,
    `quadAbstractBalance`), real-to-rational density transfers (`RealToRatBridge.lean`,
    `PureGRHShowcaseK2.lean`), and kernel-proved parity/dual-indistinguishability barriers
    (`Barriers.adversarial_*_balance_nonpos`);
  - Unconditional multiplicative large sieve (`multiplicativeLargeSieve`), smoothed bilinear
    dispersion eliminating the $B_N$ parity error above $10^{50}$ (`smoothedBilinearDispersion`),
    Selberg $\Lambda^2$ / $L^1$ bounds (`SelbergL1Cancellation.lean`), primitive-character
    1D explicit-formula reductions (`CitedPremisesK2.lean`, `KernelSieveAssemblyK2.lean`), and
    odd-squarefree sieve modulus density bounds (`card_combinedModuli_le_sqfree` with factor
    $41 / 100$ and `abs_combined_rem_le_of_smoothEF_sqfree`);
  - **Complex-Analytic Proofs of `SmoothExplicitFormulaLiteraturePremise` (`External/SmoothExplicitFormula/`)**:
    - `BochnerKernel.lean` & `BochnerWeilExplicitFormula.lean`: positive-definite $C^2$
      autoconvolution kernel `bochnerKernel` (`δ = 1/50`, `∫_0^1 Φ = 1`, `Φ_max ≤ 47/10`),
      critical-line Fourier–Laplace non-negativity, $s \leftrightarrow 1 - s$ functional-equation
      positivity identity eliminating local Borel–Carathéodory zero-sum inflation, Gauss digamma
      representation (`digamma_eq_gaussDigamma`) and $\sigma = 3/2$ archimedean gamma-factor bounds,
      proving `bochnerKernel_principalSmoothPNT`, `bochnerKernel_primitiveSmoothEF`, and
      `bochnerKernel_smoothExplicitFormula` (`X₀ = 10^40`, `κ₁ = 3/2`, `κ₀ = 95`) directly from
      `UpstreamGRHPremise`;
    - `KernelMellinDecay.lean`, `RectangleResidueMultiplicity.lean`,
      `MellinDirichletIdentity.lean`, `RightHalfPlaneLandau.lean`, and
      `PrimitiveExplicitFormulaProof.lean`: general Mellin holomorphy, universal Fourier–Mellin
      uncertainty bounds (`sqrt_mul_abs_le_inv_two_pi_mellin_l1`,
      `mass_le_two_sub_sqrt_mul_mellin_l1`), Cauchy rectangle residue identity with arbitrary zero
      multiplicity, $\sigma = 3/2$ Mellin–Dirichlet vertical inversion, and single-disk Blaschke +
      Borel–Carathéodory contour shifting proving `polySplineKernel_smoothExplicitFormula`
      (`X₀ = 1`, `κ₁ = 688`, `κ₀ = 84741000`).
- **Certified Pure-GRH `1 + 2` Rays (`PureGRHShowcaseK2.lean`, `scripts/certify_pure_grh_1p2.py`)**:
  - **Literature-Premise-Free Odd-Squarefree `bochnerKernel` (`δ = 1/50`, `∫_0^1 Φ = 1`,
    `Φ_max = 47/10`, `κ₁ = 3/2`, `κ₀ = 95`, odd-squarefree modulus factor `41/100` — zero
    `SmoothExplicitFormulaLiteraturePremise` hypothesis)**:
    - `chen_above_bochner_sqfree_quad_pure_grh`: 2-step quadratic role-reversal LP ray for
      $N \ge 10^{287}$ (`net_lo = +0.001138`, `c_mult = 10499/10000`, `25,247` squarefree +
      non-squarefree multisets verified in exact `Fraction`);
    - `chen_above_bochner_sqfree_varWeight_pure_grh`: 1-step variable-weight LP ray for
      $N \ge 10^{288}$ (`net_lo = +0.005563`);
    - `chen_above_bochner_sqfree_const_pure_grh`: 1-step constant-weight ray for $N \ge 10^{356}$
      (`net_lo = +0.004549`);
  - **Literature-Premise-Free `bochnerKernel` (`δ = 1/50`, `∫_0^1 Φ = 1`, `Φ_max = 47/10`,
    `κ₁ = 3/2`, `κ₀ = 95` — zero `SmoothExplicitFormulaLiteraturePremise` hypothesis)**:
    - `chen_above_bochner_quad_pure_grh`: 2-step quadratic role-reversal LP ray for
      $N \ge 10^{301}$ (`net_lo = +0.004041`, disjoint-modulus `c_mult = 1`, `21,214` squarefree +
      non-squarefree multisets verified in exact `Fraction`);
    - `chen_above_bochner_varWeight_pure_grh`: 1-step variable-weight LP ray for
      $N \ge 10^{303}$ (`net_lo = +0.007720`);
    - `chen_above_bochner_const_pure_grh`: 1-step constant-weight ray for $N \ge 10^{372}$
      (`net_lo = +0.000002`);
  - **Literature-Premise-Free `polySplineKernel` (`δ = 1/25`, `∫_0^1 Φ = 1`, `Φ_max = 875/368`,
    `κ₁ = 688`, `κ₀ = 84741000` — zero `SmoothExplicitFormulaLiteraturePremise` hypothesis)**:
    - `chen_above_polySpline_quad_pure_grh`: 2-step quadratic role-reversal LP ray for
      $N \ge 10^{478}$ (`net_lo = +0.004049`, disjoint-modulus `c_mult = 1`, `7,864` squarefree +
      non-squarefree multisets verified in exact `Fraction`);
    - `chen_above_polySpline_varWeight_pure_grh`: 1-step variable-weight LP ray for
      $N \ge 10^{480}$ (`net_lo = +0.005546`);
    - `chen_above_polySpline_const_pure_grh`: 1-step constant-weight ray for $N \ge 10^{608}$
      (`net_lo = +0.003804`);
  - **Conservative Parzen (`δ = 1/25`, `κ₁ = 4`, `κ₀ = 11`, standard cited explicit-formula premise)**:
    - `chen_above_parzen_quad_smooth_pure_grh`: 2-step quadratic role-reversal LP ray for
      $N \ge 10^{316}$ (`net_lo = +0.001251`);
    - `chen_above_parzen_varWeight_smooth_pure_grh`: 1-step variable-weight LP ray for
      $N \ge 10^{320}$ (`net_lo = +0.007149`);
    - `chen_above_1e390_parzen_smooth_pure_grh`: 1-step constant-weight ray for $N \ge 10^{390}$
      (`net_lo = +0.000318`);
  - **Sharp-cutoff & general contour corollaries**: `chen_above_1e1668_sharp_grh` ($N \ge 10^{1668}$),
    `chen_above_1e325_smooth_pure_grh`, `chen_above_varWeight_of_primitive_contour_grh`, and
    `chen_above_quad_of_primitive_contour_grh`.
