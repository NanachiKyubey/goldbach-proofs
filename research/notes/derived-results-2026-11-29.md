# 已核验引理的新推论（2026-11-29）

本目录记录 2026-11-29 从仓库已入库的已核验模块直接推出的四条新定理。四个新文件都只依赖已核验模块和 Mathlib，
在锁定工具链 Lean `v4.36.0`、Mathlib `fc4f59e5` 下通过编译，`#print axioms` 只出现
`[propext, Classical.choice, Quot.sound]`。

| 文件 | 结论 | 依赖的已核验模块 |
| --- | --- | --- |
| `lean/Conjectures/Goldbach/RhLinnikEighteenAllRange.lean` | 二进制桥梁（12 幂与 18 幂）和 RH 下全范围 Linnik–Goldbach | `RhShortIntervalLarge`, `BinaryShiftThirteen` |
| `lean/Conjectures/Goldbach/PrimePlusFourFactors.lean` | 无条件 `1+4`：素数在中央三分区间，补数平方自由且至多四个素因子 | `RoughFifthMass`, `RoughFifthSquareError` |
| `lean/Conjectures/Goldbach/GrhShortIntervalGoldbachDensity.lean` | GRH 下短区间 `[N, N+2H)` 与轮模等差数列中 Goldbach 数的显式下界 | `WheelCoarseMean`, `LogCorrelationIff` |
| `lean/Conjectures/Goldbach/VinogradovFourPrimes.lean` | 充分大偶数是四个素数之和；充分大整数是至多四个素数之和 | `VinogradovThreePrimes` |
| `lean/Conjectures/Goldbach/BalancedGoldbachPositiveProportion.lean` | 正比例偶数有中央三分区间内的平衡哥德巴赫表示 | `CentralPositiveDensity` |
| `lean/Conjectures/Goldbach/GoldbachTwinsDensityOne.lean` | 几乎所有偶数 `n` 使 `n` 与 `n−2` 同时为两素数之和，例外集 `≪ X^(4/5)` | `BinaryShiftExceptionUnion` |
| `lean/Conjectures/Goldbach/RhThetaBound.lean` | RH 下 `θ(x)` 的显式界 | `RhSchoenfeldPsi`, `ExplicitPsiSubTheta` |
| `lean/Conjectures/Goldbach/BulkDensityQuantitative.lean` | 内窗口中无中央素数对的偶数个数 `≤ C x/(log x)^21`（定量版密度一） | `BulkDensityOne` |
| `lean/Conjectures/Goldbach/CentralGoldbachDyadic.lean` | 二进区间 `[X,2X)` 上的定量中央哥德巴赫：例外集 `≤ 10·2^22·C·X/(log X)^21` | `BulkDensityQuantitative` |
| `lean/Conjectures/Goldbach/CentralGoldbachGlobal.lean` | 全局计数：`n ≤ X` 中例外集 `≤ 2K·3^21·X/(log X)^21 + 2√X`，以及吸收 `√X` 后的干净形式 | `CentralGoldbachDyadic` |
| `lean/Conjectures/Goldbach/GoldbachTuplesDensityOne.lean` | Goldbach `(K+1)`-元组密度一：`n, n+2, …, n+2K` 全为两素数和，例外集五次方 `≤ (K+1)^5·32·(X+2K)^4` | `GoldbachTwinsDensityOne` |
| `lean/Conjectures/Goldbach/GoldbachRuns.lean` | 几乎每个偶数 `n` 起有长度 `2(log X)^{A/2}` 的连续 Goldbach 段（例外集 `≤ X/(log X)^A`） | `EstermannAlmostAllPolylog` |
| `lean/Conjectures/Goldbach/GoldbachGaps.lean` | 无条件逐点间隙：长度 `2⌈X/(log X)^A⌉+2` 的区间必含两素数之和；GRH 下长度 `2⌈C(3X)^{1/2+ε}⌉+4` 的区间必含两素数之和 | `EstermannAlmostAllPolylog`, `GrhGoldbachExceptionDensity` |
| `lean/Conjectures/Goldbach/RhShortIntervalMany.lean` | RH 下每个 `(x, y_k]` 至少含 `k` 个不同的两素数之和（`y_k` 为 `y ↦ y+123(log y)^2` 的 `k` 次迭代） | `RhShortIntervalLarge` |

## 1. 全范围 Linnik–Goldbach（`rh_linnik_eighteen`）

设 `B = 4·10^18` 是已发表的二元哥德巴赫计算验证端点，并假设每个满足 `4 ≤ n ≤ B` 的偶数都是两个素数之和。

* `linnik_twelve_bridge`：每个偶数 `28 ≤ N ≤ (2^13 − 2)·2^61 + B` 都是两个素数加**恰好 12** 个正指数二幂之和。
* `linnik_eighteen_bridge`：每个偶数 `40 ≤ N ≤ (2^19 − 2)·2^61 + B` 都是两个素数加**恰好 18** 个正指数二幂之和。
* `rh_linnik_eighteen`：在黎曼猜想下，每个偶数 `28 ≤ N ≤ ⌊exp 65⌋`（约 `1.7·10^28`）都是两个素数加**至多 18** 个正指数二幂之和。

证明是初等的二进制分解：取 `M = ⌈(N − B)/2^61⌉`，则 `N − M·2^61 ∈ [4, B]` 命中已验证表；
`M ≤ 2^m − 2` 时 `M` 的二进制重量至多 `m − 1`，再用 `2^k = 2^(k−1) + 2^(k−1)` 补足到恰好 `m − 1` 项。
超过桥梁上界的部分使用已核验的 `RhShortIntervalLarge`：RH 下每个区间 `(x, x + 123 (log x)^2]`
含有一个两奇素数之和，故 `N − (p + q)` 为偶数且小于 `2^19`，二进制重量至多 18。

与 2026-11-28 提交稿的定理 3A（GRH 下 `K = 18`，`N ≥ 40`）相比，本定理在 `[28, ⌊exp 65⌋]` 上只假设 RH，
并把下端点从 40 降到 28；`[28, 40)` 的偶数本身已在验证表内。超过 `⌊exp 65⌋` 的范围仍需 GRH 圆法。

`rh_linnik_eighteen_eventually` 把显式区间与已核验的十三幂定理
`Conjectures.Goldbach.BinaryShiftThirteen` 合并：在 RH 与验证表假设下，存在 `N₁`，
使每个满足 `28 ≤ N ≤ ⌊exp 65⌋` 或 `N ≥ N₁` 的偶数都是两个素数加至多 18 个正指数二幂之和；
即除有限区间 `(⌊exp 65⌋, N₁)` 外全部成立。

## 1b. RH 下每个短区间含多个 Goldbach 数（`rh_short_interval_many`）

设 `step y = y + 123 (log y)^2`，`y_k = step^[k] x`。在 RH 下，对每个 `k` 与每个
`x ≥ 1.1·10^18`，区间 `(x, y_k]` 中至少有 `k` 个**不同**的两素数之和。证明：沿递推
`y_{i+1} = y_i + 123 (log y_i)^2` 逐个应用已核验的 Chirre–Hagen 短区间定理，所得
`m_i ∈ (y_i, y_{i+1}]` 严格递增。这是把“每个 `(log x)^2` 窗口至少一个”精化为
“`k` 个窗口至少 `k` 个”的定量版本。

## 2. 无条件 `1+4`（`prime_plus_four_factors`, `prime_plus_four_factors_squarefree`）

存在 `N₀`，使每个偶数 `N ≥ N₀` 都可写成 `N = p + m`，其中 `p` 是素数且 `N/3 < p < 2N/3`，
`m = N − p > 1`，`m` 的最小素因子 `p_min` 满足 `p_min^5 > N`，并且 `m` 平方自由、`Ω(m) ≤ 4`。

第一条直接取 `RoughFifthMass` 给出的候选（`Ω(m) ≤ 4` 由 `m < p_min^5` 得到，新证明了
`p_min^Ω(m) ≤ m`）。第二条结合 `RoughFifthSquareError`：取 `z = ⌊N^(1/5)⌋`，带素数平方因子的候选至多
`N/z = o(N/(log N)^2)`，因此剩下平方自由的候选。第三条 `prime_plus_four_factors_count` 给出计数形式：
这类素数 `p` 至少有 `cN/(log N)^2` 个。

## 1b. 其他小推论

* `linnik_bridge_family`（在 `RhLinnikEighteenAllRange.lean`）：对每个 `1 ≤ K ≤ 60`，每个偶数
  `2K + 4 ≤ N ≤ (2^(K+1) − 2)·2^61 + B` 都是两个素数加恰好 `K` 个正指数二幂之和。
* `grh_goldbach_in_short_interval`：GRH 下每个充分大偶数 `N` 的区间 `[N, N + 2N^(2/3) + 2]`
  含有一个两素数之和。
* `rh_theta_bound`：RH 下对一切 `x ≥ 73.2`，`|θ(x) − x| ≤ √x (log x)^2/(8π) + (log 4)√x + 2x^(1/3) log x`。

## 1c. 定量版中央密度一（`bulk_density_quantitative`, `central_goldbach_quantitative`）

`BulkDensityOne` 的证明实际上给出定量界：内窗口 `[13x/12, 5x/4]` 中没有中央素数对的偶数个数至多
`C x/(log x)^21`，其中 `C = 3000000·4^39·boundC`、`boundC = 2·18432^2·(2^32)^2`。第二条把它改写成
哥德巴赫语言：除 `C x/(log x)^21` 个偶数外，`[13x/12, 5x/4]` 中每个偶数 `n` 都是两个素数之和，
且两个素数都在 `[n/3, 2n/3]`。

`central_goldbach_dyadic` 把它推广到二进区间：用十个窗口 `x_j = ⌊(12/13)(13/12)^j X⌋`（`0 ≤ j ≤ 9`）
覆盖 `[X, 2X)`，得到除 `10·2^22·C·X/(log X)^21` 个偶数外，`[X, 2X)` 中每个偶数 `n` 都是两个素数之和，
且两个素数都在 `[n/3, 2n/3]`。

`central_goldbach_global` 再对二进区间 `[2^j, 2^{j+1})`（`j` 从 `⌈(log₂X)/2⌉` 到 `⌊log₂X⌋`）求和，
`j` 较小的部分并入 `2√X`，得到全局形式：除至多 `2K·3^21·X/(log X)^21 + 2√X` 个偶数外，
每个 `n ≤ X` 的偶数都是两个素数之和，且两个素数都在 `[n/3, 2n/3]`，其中 `K = 10·2^22·C`。
`central_goldbach_global_clean` 用 `(log y)^21 / y → 0`（取 `y = √X`）把 `2√X` 吸收，
得到干净形式：例外集 `≤ (2K·3^21 + 1)·X/(log X)^21`。

## 3. GRH 下短区间中的 Goldbach 数（`grh_short_interval_goldbach_density`, `grh_goldbach_density_in_progression`）

假设 GRH。存在 `N₀`，使对每个偶数 `N ≥ N₀` 和每个满足 `N^2 ≤ H^3`、`2H ≤ N` 的 `H`，
偶数 `N, N + 2, …, N + 2(H − 1)` 中至少 `H / (32 log(2N))` 个是两个素数之和。
更一般地，对任意偶平方自由轮模 `W`（`W^12 ≤ N`、`W·H ≤ N`），等差数列
`N, N + W, …, N + (H − 1)W` 中至少 `H·W·#U / (64 φ(W)^2 log(2N))` 个是两个素数之和，
其中 `U` 是模 `W` 的允许剩余类集合（`a` 与 `N + W − a` 均与 `W` 互素）。

取 `WheelCoarseMean` 的 `W = 2` 得 `Σ_{h<H} R(N + 2h) ≥ NH/8`；再用 `θ(m) ≤ (log 4) m` 得到
`R(m) ≤ (log 4) m log m`，于是非零项个数满足所述下界。`H = ⌈N^(2/3)⌉` 给出
`[N, N + 2N^(2/3)]` 中 Goldbach 数的正比例（差一个对数因子）下界。

## 4. Vinogradov 定理的四素数推论

`four_primes_even`：每个充分大偶数是四个素数之和（`N − 3` 为奇数）。`at_most_four_primes`：
每个充分大整数是至多四个素数之和。

## 4b. Goldbach 元组密度一（`goldbach_tuples_density_one`）

对每个 `K` 与每个 `X ≥ X₀ + 2K`，`[X, 2X − 2K − 2)` 中除至多
`(K+1)·32^(1/5)·(X+2K)^(4/5)` 个偶数外，`n, n+2, …, n+2K` 全部是两个素数之和。
把已核验的 `BinaryShiftExceptionUnion`（经 `goldbach_twins_density_one`）在 `Y = X + 2j`
（`0 ≤ j ≤ K`）处逐个应用并作并集估计即得；定理以五次方形式陈述以避免实根。
`goldbach_symmetric_tuples_density_one` 给出对称形式：除至多
`2(K+1)·32^(1/5)·(X+2K)^(4/5)` 个偶数外，`n + 2j` 与 `n − 2j`（`0 ≤ j ≤ K`）全部是两素数之和。

## 4c. 几乎每个偶数起都有长 Goldbach 段（`almost_all_goldbach_runs`）

对每个 `A > 0`，存在 `X₀`，使对每个 `X ≥ X₀`（且 `2⌊(log X)^{A/2}⌋+1 ≤ X`），`[X, 2X)` 中除至多
`X/(log X)^A` 个偶数外，每个偶数 `n` 都满足：`[n, n + 2⌊(log X)^{A/2}⌋]` 中的每个偶数都是两个素数之和。
把 `EstermannAlmostAllPolylog`（例外集 `≤ Y/(log Y)^{A'}`，`A' = 3A/2+1`）用于所有平移
`n ↦ n + s`（`s` 为不超过 `2⌊(log X)^{A/2}⌋` 的偶数）并作并集估计即得。

## 4d. 无条件的 Goldbach 数间隙（`goldbach_gaps_polylog`）

对每个 `A > 0`，存在 `X₀`，使对每个 `X ≥ X₀` 与每个 `a ∈ [X, 3X]`（且
`a + 2⌈X/(log X)^A⌉ + 2 ≤ 3X`），区间 `[a, a + 2⌈X/(log X)^A⌉ + 2]` 必含一个两素数之和。
若不然，其中至少 `⌈X/(log X)^A⌉ + 1` 个偶数都是例外，与 `EstermannAlmostAllPolylog`
（取指数 `A + 1`、在 `3X` 处）矛盾。这是把计数型例外集界转成逐点间隙界的标准论证。
`grh_goldbach_gaps` 给出 GRH 下的对应版本：由 `GrhGoldbachExceptionDensity`
（`E(X) ≤ C X^{1/2+ε}`）得到长度 `2(⌈C(3X)^{1/2+ε}⌉ + 1) + 2` 的区间必含两素数之和。

## 5. 正比例偶数的平衡表示（`balanced_goldbach_positive_proportion`）

存在 `b > 0` 与 `X`，使每个 `x ≥ X` 至少有 `b x` 个偶数 `n ∈ [x, 2x]` 可写成 `n = p + q`，
其中 `p`、`q` 为素数且 `n ≤ 3p ≤ 2n`、`n ≤ 3q ≤ 2n`。由 `CentralPositiveDensity` 的中央素数对数权
正下界直接取出：正的中央卷积给出一个 `p ∈ [n/3, 2n/3]` 使 `n − p` 为素数，于是 `n − p` 也在同一区间。

## 6. Goldbach 孪生对具有密度一（`goldbach_twins_density_one`）

存在 `X₀`，使对每个 `X ≥ X₀`，`[X, 2X − 2)` 中使 `n` 或 `n − 2` 不是两素数之和的偶数 `n` 的个数
满足 `#^5 ≤ 32 X^4`，即例外集 `≪ X^(4/5)`。把已核验的 `BinaryShiftExceptionUnion`（除 `X^(4/5)` 个偶数外，
每个 `n − 2^e`、`1 ≤ e ≤ (log₂X)/2` 都是两素数之和）同时用于 `n` 与 `n + 2` 即得：
几乎所有偶数 `n` 都使 `n` 与 `n − 2` 同时是 Goldbach 数。

---

## English

Four new theorems derived from verified modules only (Lean `v4.36.0`, Mathlib `fc4f59e5`,
axioms `[propext, Classical.choice, Quot.sound]`).

1. **All-range Linnik–Goldbach.** Assuming the published Goldbach verification up to
   `B = 4·10^18`: every even `N` in `[28, (2^13 − 2)·2^61 + B]` is a sum of two primes and exactly
   twelve positive powers of two, every even `N` in `[40, (2^19 − 2)·2^61 + B]` uses exactly eighteen,
   and under RH every even `N` in `[28, ⌊exp 65⌋]` uses at most eighteen.  This weakens the hypothesis
   of the 2026-11-28 checkpoint claim (`K = 18` under GRH for `N ≥ 40`) to RH on that range and lowers
   the lower endpoint to 28.
2. **Unconditional `1 + 4`.** Every sufficiently large even `N` is `p + m` with `p` prime in the open
   central third, `m` squarefree, `Ω(m) ≤ 4` and every prime factor of `m` above `N^(1/5)`.
3. **Goldbach numbers in short intervals under GRH.** For every large even `N` and every `H` with
   `N^2 ≤ H^3`, `2H ≤ N`, at least `H / (32 log(2N))` of `N, N + 2, …, N + 2(H − 1)` are sums of two
   primes; along an even squarefree wheel modulus `W` the same argument gives
   `H·W·#U / (64 φ(W)^2 log(2N))` Goldbach numbers in `N, N + W, …, N + (H − 1)W`.
4. **Four primes.** Every sufficiently large even number is a sum of four primes and every
   sufficiently large integer is a sum of at most four primes.
5. **Balanced representations.** A positive proportion of the even numbers in `[x, 2x]` are sums of
   two primes both lying in the central third `[n/3, 2n/3]`.
6. **Goldbach twins have density one.** For all but `O(X^(4/5))` even `n ∈ [X, 2X − 2)`, both `n` and
   `n − 2` are sums of two primes; more generally, for every `K` all but
   `(K+1) · 32^(1/5) · (X + 2K)^(4/5)` even `n ∈ [X, 2X − 2K − 2)` have `n, n + 2, …, n + 2K`
   all sums of two primes, and all but `2(K+1) · 32^(1/5) · (X + 2K)^(4/5)` have `n ± 2j`
   (`0 ≤ j ≤ K`) all sums of two primes.  For every `A > 0`, all but `X / (log X)^A` even
   `n ∈ [X, 2X)` start a run of `2 (log X)^(A/2)` consecutive Goldbach numbers.
   Pointwise, every interval of length `2 ⌈X/(log X)^A⌉ + 2` inside `[X, 3X]` contains a sum of
   two primes; under GRH the same holds with length `2 ⌈C (3X)^(1/2+ε)⌉ + 4`.
7. **Quantitative central density one.** In the window `[13x/12, 5x/4]` all but `C x / (log x)^21`
   even `n` are sums of two primes both lying in `[n/3, 2n/3]`, with the explicit constant
   `C = 3000000 · 4^39 · 2 · 18432^2 · (2^32)^2`; on the dyadic interval `[X, 2X)` all but
   `10 · 2^22 · C · X / (log X)^21` even `n` have such a representation, and globally all but
   `(2 · 10 · 2^22 · 3^21 + 1) · C' · X / (log X)^21` even `n ≤ X` do (with an explicit
   constant).
