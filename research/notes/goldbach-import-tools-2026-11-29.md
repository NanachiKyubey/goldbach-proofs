# 可导入的 Lean 工具模块（2026-11-29）

本目录记录二十三个新的**工具模块**。它们只依赖仓库已入库的已核验模块和 Mathlib，在锁定工具链
Lean `v4.36.0`、Mathlib `fc4f59e5` 下通过 `lake build`，`#print axioms` 只出现
`[propext, Classical.choice, Quot.sound]`。模块名符合平台对社区模块的格式要求
（`Conjectures.<课题>.<引理>`），其他用户在自己的证明文件顶部单独写一行 `import <模块名>` 即可使用。

| 模块 | 主定理 | 社区依赖（直接 + 间接） |
| --- | --- | --- |
| `Conjectures.Goldbach.MinorBilinearSupport` | 参数化截断 `K` 的低低项、低高项上界与双线性分解 | `ContinuousParseval`（1 个） |
| `Conjectures.Goldbach.MinorMarginToGoldbach` | 单点证书：主弧下界 + 高高项超过显式预算 ⇒ 该 `n` 是两素数之和 | `MinorBilinearSupport`, `ArcCoefficientSum`, `LogCorrelationIff`（3 个） |
| `Conjectures.Goldbach.MajorUpperToGoldbach` | 主弧上界 ⇒ 充分大偶数都是两素数之和 | `ArcMajorFloor`, `LogCorrelationIff`（2 个） |
| `Conjectures.Goldbach.FullGoldbachFromMinor` | 有限核验 + 主弧下界 + 带符号次弧下界 ⇒ 全体偶数 | `ArcMajorFloor`, `EffectiveArcEndpointBridge`, `LogCorrelationIff`（3 个） |
| `Conjectures.Goldbach.WeightArcSplit` | 任意权的主次弧分解与逐点等价 | `CircleCoefficient`（1 个） |
| `Conjectures.Goldbach.RepresentationWeightBridge` | 表示个数与对数权卷积的显式夹逼 | 无（仅 Mathlib） |
| `Conjectures.Goldbach.ConvolutionBasics` | 任意权卷积的对称性、Cauchy–Schwarz 上界与支撑截断 | 无（仅 Mathlib） |
| `Conjectures.Goldbach.HighWeightMajorUpperToGoldbach` | 主弧下界 + 截断权主弧上界 + 预算 ⇒ 单点素数对 | `MinorBilinearSupport`, `WeightArcSplit`, `LogCorrelationIff`（5 个） |
| `Conjectures.Goldbach.MajorBilinearSupport` | 主弧侧双线性型：弧长界、ℓ¹ 上界与截断权的主弧转移 | `WeightArcSplit`, `CircleCoefficient`（2 个） |
| `Conjectures.Goldbach.HighWeightMajorUpperFromFull` | 全权主弧上界 + 预算 ⇒ 单点素数对（把上一条接完整） | 8 个 |
| `Conjectures.Goldbach.ConvolutionAlgebra` | 卷积的加、减、数乘、零元与支撑截断代数 | 无（仅 Mathlib） |
| `Conjectures.Goldbach.PhasePeriodicity` | 相位 `E` 与指数和 `S` 的周期、共轭与范数恒等式 | 无（仅 Mathlib） |
| `Conjectures.Goldbach.PrimeWeightBasics` | 素数对数权与自卷积的基础事实 | 无（仅 Mathlib） |
| `Conjectures.Goldbach.MajorArcResidueSplit` | 指数和按模 `q` 的剩余类拆分（主弧分析第一步） | 无（仅 Mathlib） |
| `Conjectures.Goldbach.LogPowerLittleO` | 对数幂与分数幂的显式比较；`n^a (log n)^m = o(n)`（`a < 1`） | 无（仅 Mathlib） |
| `Conjectures.Goldbach.BudgetLittleO` | 截断预算在 `K+1 ≤ n^(1/3)` 时是 `o(n)`（把逐点判据变成 eventual 结论） | 9 个 |
| `Conjectures.Goldbach.RamanujanSumBasics` | Ramanujan 和：除数展开、互素值 `μ(q)`、非平方自由为零、平凡上界 | 无（仅 Mathlib） |
| `Conjectures.Goldbach.MajorArcLocalModel` | 主弧积分按各有理中心分解（裁剪版精确等式 + 未裁剪版的显式边界项与误差界） | 2 个 |
| `Conjectures.Goldbach.MajorArcResidueModel` | 单个有理弧上的局部模型：平移换元、剩余类展开、相位和的 Ramanujan 形式 | 4 个 |
| `Conjectures.Goldbach.RamanujanSumBounds` | Ramanujan 和的除数和形式、`‖c_q(k)‖ ≤ (q,k)`、非平方自由商时为零、互素乘法性与素数幂显式值 | 1 个 |
| `Conjectures.Goldbach.HarmonicBounds` | 调和和的显式夹逼、平方和与伸缩和、二进区间和 | 无（仅 Mathlib） |
| `Conjectures.Goldbach.ResidueDiagonalSplit` | 局部模型的对角/非对角拆分与各自上界 | 1 个 |
| `Conjectures.Goldbach.ResidueASumRamanujan` | 对约化分子求和：相位变成 Ramanujan 和 `cR q (r+s)` | 2 个 |
| `Conjectures.Goldbach.MajorArcTotalExpansion` | 主弧积分 = 各弧上剩余类展开的显式有限和（裁剪版精确等式 + 未裁剪版边界项 + 范数上界） | 6 个 |

二十三个模块的社区依赖闭包都远小于平台上限 16。

## 1. `MinorBilinearSupport`：任意截断的次弧双线性工具

已核验的 `SmallSmallSaving`、`SmallBulkSaving` 只处理冻结的 `k^3 ≤ n` 截断。本模块把同一套估计
写成**带参数**的定理，截断 `K` 可以任意取。

主定理 `Conjectures.Goldbach.MinorBilinearSupport`：对 `1 ≤ n`、`K ≤ n`，记 `cut K` 为把素数对数权
限制在 `k ≤ K` 的权，`rest K` 为其余部分，则

* `‖I n (cut K) (cut K)‖ ≤ ((K+1)·log n)^2`；
* `‖I n (cut K) (rest K)‖ ≤ √((K+1)·(log n)^2) · √((n+1)·(log n)^2)`；
* `I n w w = I n (cut K) (cut K) + 2·I n (cut K) (rest K) + I n (rest K) (rest K)`。

其中 `I` 就是冻结命题里的次弧双线性型（`(arcs n)ᶜ` 上的 `S n a · S n b · E(-n·t)` 积分）。

可复用的内容都在命名空间 `Conjectures.Goldbach.MinorBilinearSupport_aux`：

* 定义：`E`、`S`、`Q`、`arcs`、`bilin`（即 `I`）、`w`、`cut`、`rest`；
* 估计：`norm_bilin_le_l1`（ℓ¹×ℓ¹ 上界）、`norm_bilin_le_l2`（ℓ²×ℓ² 上界，由 Parseval 与
  Hölder 得到）、`norm_S_le`、`parseval`、`norm_E`；
* 显式下界：`re_bilin_self_ge`——对任意 `K`，
  `Re I n w w ≥ Re I n (rest K) (rest K) − ((K+1)·log n)² − 2·√((K+1)(log n)²)·√((n+1)(log n)²)`，
  即把带符号次弧下界化成“高高项 − 显式低段预算”；
* 结构：`bilin_add_left`、`bilin_add_right`、`bilin_comm`、`bilin_split`（任意 `lo + hi = w` 的分解）、
  `S_add`；
* 截断权：`cut_add_rest`、`abs_w_le_log`、`abs_cut_le_log`、`sum_abs_cut_le`、`sum_sq_cut_le`、
  `sum_sq_rest_le`、`sum_sq_w_le`；
* 可测性与可积性：`measurable_arcs`、`continuous_S`、`continuous_integrand`、`intervalIntegrable_bilin`、
  `memLp_S`。

用法示例（把低低项的节省换成任意截断）：

```lean
import Conjectures.Goldbach.MinorBilinearSupport

open Conjectures.Goldbach.MinorBilinearSupport_aux

example (n K : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) :
    ‖bilin n (cut K) (cut K)‖ ≤ ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 :=
  norm_bilin_cut_cut n K hn hK
```

取 `K = ⌊n^(1/3)⌋` 即回到冻结命题的截断；取更小的 `K` 可以得到更强的低段控制。

## 2. `MinorMarginToGoldbach`：单点证书

对单个目标 `n` 与截断 `K`，若

* 主弧实部 `≥ c·n`（`c > 0`），且
* 高高项 `Re I n (rest K) (rest K)` 不小于上面的显式低段预算，

则 `n` 是两个素数之和。证明把 `re_bilin_self_ge`（次弧实部 `≥ 0`）、已核验的
`ArcCoefficientSum`（主弧 + 次弧 = 卷积）和 `LogCorrelationIff`（正卷积 ⇒ 素数对）接在一起。
它给有限范围和逐点验证提供了一条可计算的判据：只需在每个 `n` 上验证主弧下界和高高项余量。

## 3. `MajorUpperToGoldbach`：主弧上界形式的接口

已核验的 `MinorSavingIffMajorUpper` 说明“次弧带符号下界”等价于“主弧实部不超过卷积加 `e·n`”。
本模块把这条等价直接接到已核验的 `ArcMajorFloor`（主弧实部 `≥ c·n`）上：

主定理 `Conjectures.Goldbach.MajorUpperToGoldbach`：若对每个 `e > 0` 存在 `N`，使所有 `n ≥ N` 的偶数满足
`Re major n ≤ conv w w n + e·n`，则存在 `N`，使所有 `n ≥ N` 的偶数都是两个素数之和。

也就是说，在主弧语言下，**主猜想（充分大范围）恰好等价于主弧实部的上界**。证明只需 `ArcMajorFloor`
给出的 `c`，取 `e = c/2`，再由 `LogCorrelationIff` 从正的卷积取出素数对。

## 4. `FullGoldbachFromMinor`：最后一公里

主定理 `Conjectures.Goldbach.FullGoldbachFromMinor`（显式阈值版）：给定 `B ≥ 4`、`c > 0`，

* 有限核验：`4 ≤ n ≤ B` 的偶数都有 `0 < conv w w n`；
* 主弧下界：`n > B` 的偶数满足 `c·n ≤ Re major n`；
* 带符号次弧下界：`n > B` 的偶数满足 `-(c/2)·n ≤ Re minor n`；

则**每个** `n ≥ 4` 的偶数都是两个素数之和。证明把 `EffectiveArcEndpointBridge` 的结论经
`LogCorrelationIff` 转成素数对。

命名空间 `Conjectures.Goldbach.FullGoldbachFromMinor_aux` 中的 `eventual_form` 是 eventual 版：
已核验的 `ArcMajorFloor` 自动提供主弧前提，于是“每个界限 `B` 都有有限核验”加上开放的
`ArcMinorSaving`（次弧带符号节省）即可推出全体偶数的哥德巴赫。注意其中的有限前提
`∀ B, …` 在逻辑上等价于结论的有限部分，因此它的作用是把两条研究线（有限核验、次弧估计）
接到同一个接口上，而不是独立地减弱结论。

## 5. `WeightArcSplit`：任意权的主次弧分解

已核验的 `MinorSavingIffMajorUpper` 只对素数对数权 `w` 陈述。本模块对**任意权** `u : ℕ → ℝ` 给出：

* `majorU n u + minorU n u = conv u u n`（复数等式）；
* 实部版本 `(majorU n u).re + (minorU n u).re = conv u u n`；
* 逐点等价 `-(e·n) ≤ (minorU n u).re ↔ (majorU n u).re ≤ conv u u n + e·n`。

用途：把截断权（例如 `MinorBilinearSupport_aux.rest K`）或 von Mangoldt 权的带符号次弧下界
直接改写成主弧上界，这是 `BulkSignedFloor` 一类任务的可复用中间步骤。
`_aux` 命名空间：`E`、`S`、`Q`、`arcs`、`fU`、`majorU`、`minorU`、`conv`、`measurable_arcs`、
`continuous_fU`、`indicator_integral_split`、`coefficient`、`major_add_minor`、`re_major_add_minor`、`per_n`。

## 6. `RepresentationWeightBridge`：表示个数与对数权的显式夹逼

对偶数 `n ≥ 6`，记 `reps n` 为有序素数对 `(p, n−p)`（`p ≤ n`）的个数，则

* `(log 3)² · (reps n).card ≤ conv w w n`；
* `conv w w n ≤ (log n)² · (reps n).card`；
* `0 < conv w w n ↔ 0 < (reps n).card`。

用途：有限核验或筛法得到的**表示个数**下界可以直接转成圆法使用的对数权卷积下界（反之亦然）。
`_aux` 命名空间：`w`、`conv`、`reps`、`w_nonneg`、`conv_eq_sum_reps`、`reps_mem_bounds`、
`log_three_sq_mul_card_le`、`conv_le_log_sq_mul_card`、`card_pos_iff`。本模块只依赖 Mathlib。

## 7. `ConvolutionBasics`：任意权的卷积基础

对任意权 `u, v` 与任意 `n`：

* 对称性 `conv u v n = conv v u n`；
* Cauchy–Schwarz 上界 `conv u v n ≤ √(Σ u²)·√(Σ v²)`（`conv` 可取负时结论平凡）；
* 平方和反射 `Σ (u (n−k))² = Σ (u k)²`；
* 辅助引理 `term_le_conv`（非负项下单项 ≤ 卷积）、`conv_nonneg`、`conv_eq_sum_of_support`
  （`u` 在 `K` 以上为零时卷积只取前 `K+1` 项）。

只依赖 Mathlib，可被任何需要加权卷积估计的任务直接 import。

## 8. `HighWeightMajorUpperToGoldbach`：把高高项下界换成截断权的主弧上界

把本目录的两个工具接起来，得到逐点判据：对 `1 ≤ n`、`K ≤ n`、`c > 0`，若

* 主弧实部 `≥ c·n`（素数对数权）；
* **截断权** `rest K` 的主弧实部 `≤ conv (rest K) (rest K) n + (c/2)·n`；
* `MinorBilinearSupport` 的显式低段预算 `B(n,K) ≤ (c/4)·n`；

则 `n` 是两个素数之和。证明：`WeightArcSplit.per_n` 把截断权的次弧下界化成主弧上界，
`re_bilin_self_ge` 把全权次弧下界化成高高项减预算，再与主弧下界相加得正卷积。
`_aux` 命名空间提供 `minorU_eq_bilin`、`majorU_eq` 两个定义桥（`(S)²` 与 `S·S` 的写法差异）。

## 9. `MajorBilinearSupport`：主弧侧的双线性工具与弧长界

次弧侧有 `MinorBilinearSupport`，主弧侧对应地给出：

* 弧长界 `volume (arcs n ∩ (0,1]) ≤ 4·Q(n)²/n`（把每个有理中心 `a/q` 的邻域按 `q` 与 `a ≤ q` 求和）；
* 任意有界被积函数的主弧积分上界 `‖∫_{arcs} g‖ ≤ (4Q²/n)·sup‖g‖`；
* 双线性主弧型 `majorB n a b` 的 ℓ¹ 上界 `‖majorB n a b‖ ≤ (4Q²/n)·(Σ|a|)(Σ|b|)`；
* 截断权的主弧转移 `majorU n (restU K u) = majorU n u − 2·majorB n u (cutU K u) + majorU n (cutU K u)`；
* 对素数对数权的显式界：`‖majorB n (cut K) (cut K)‖ ≤ (4Q²/n)·((K+1)log n)²`，
  `‖majorB n w (cut K)‖ ≤ (4Q²/n)·((n+1)log n)·((K+1)log n)`。

取 `K = ⌊n^(1/3)⌋` 时两项都是 `o(n)`，因此它把「截断权的主弧上界」归约为「全权的主弧上界 + 显式低段预算」，
正好接上 `HighWeightMajorUpperToGoldbach` 所需的输入。
`_aux` 命名空间：`majorB`、`w`、`cutU`、`restU`、`measurable_arcs`（来自 `WeightArcSplit`）、
`measure_arcs_le`、`measureReal_arcs_le`、`norm_arcs_integral_le`、`majorB_self`、`majorB_sub_left/right`、
`majorB_comm`、`majorU_rest`、`norm_majorB_le`、`sum_abs_cutU_le`、`sum_abs_w_le`。

## 10. `HighWeightMajorUpperFromFull`：全权主弧上界 ⇒ 截断权主弧上界 ⇒ 素数对

把第 8、9 条接完整：对 `1 ≤ n`、`K ≤ n`、`c > 0`，若

* 主弧实部 `≥ c·n`（素数对数权）；
* **全权**主弧实部 `≤ conv w w n + (c/4)·n`；
* `budgetMaj n K + budgetConv n K + budgetMin n K ≤ (c/4)·n`；

则 `n` 是两个素数之和。其中 `budgetMaj` 是主弧转移的显式预算（`2·(4Q²/n)·A·B + (4Q²/n)·B²`，
`A = (n+1)log n`，`B = (K+1)log n`），`budgetConv` 是卷积转移的预算（`2·√((n+1)log²n)·√((K+1)log²n)`），
`budgetMin` 是 `MinorBilinearSupport` 的低段预算。取 `K = ⌊n^(1/3)⌋` 时三者都是 `o(n)`。
`_aux` 命名空间：`budgetMaj`、`budgetConv`、`budgetMin`、`conv_rest_expand`、`re_majorU_rest_le`、
`conv_w_le_conv_rest`、`high_major_upper_of_full`。

## 11. `ConvolutionAlgebra`：卷积代数

任意权的加、减、数乘、零元与支撑截断：`conv_add_left/right`、`conv_sub_left/right`、
`conv_zero_left/right`、`conv_smul_left/right`、`conv_sub_sub`、`conv_eq_sum_of_support_left/right`
（右侧截断按反射指标陈述）、`conv_symm`、`sum_range_reflect'`。只依赖 Mathlib。

## 12. `PhasePeriodicity`：相位与指数和的周期恒等式

`E (x+y) = E x · E y`、`E` 在整数处为 1、`E (x+m) = E x`、`‖E x‖ = 1`、`E (-x) = star (E x)`；
`S n u (t+m) = S n u t`、`S n u (-t) = star (S n u t)`、`S_add`/`S_sub`/`S_smul`/`S_zero`、
`norm_S_le`。只依赖 Mathlib。

## 13. `PrimeWeightBasics`：素数对数权基础

`w` 的支撑、正性、非负性与对数上界；`conv w w` 的非负性、单项下界、由素数对得到的正性
（`conv_pos_of_pair`、`log_mul_log_le_conv`）、消失判据 `conv_eq_zero_iff` 与 Cauchy–Schwarz 上界
`conv_le_sum_sq`。只依赖 Mathlib。注意它只给出「有素数对 ⇒ 卷积正」这一平凡方向和消失判据，
反向（卷积正 ⇒ 素数对）由已核验的 `LogCorrelationIff` 提供。

## 14. `MajorArcResidueSplit`：指数和按剩余类拆分

主弧分析的第一步：定义 `Sres n q r u β = ∑_{k ≤ n, k ≡ r [q]} u k · E(kβ)`，并证明

* `S n u (a/q + β) = ∑_{r < q} E(r·a/q) · Sres n q r u β`（`S_shift`，需要 `1 ≤ q`）；
* `∑_{r < q} Sres n q r u β = S n u β`（`Sres_sum`，剩余类分割）；
* `‖Sres n q r u β‖ ≤ ∑_{k ≡ r [q]} |u k|`（`norm_Sres_le`，无需 `q ≥ 1`）；
* 周期性的正确形式：`r < q` 时 `Sres n q r = Sres n q (r mod q)`，`q ≤ r` 时 `Sres n q r = 0`
  （`Sres_eq_ite`）。注意「对所有 `r` 都等于 `Sres n q (r mod q)`」是**假的**（`r ≥ q` 时左侧为空和）。

只依赖 Mathlib。

## 15. `LogPowerLittleO`：对数幂与分数幂

* `log x ≤ x^δ / δ`（`1 ≤ x`，`δ > 0`；Mathlib 已有更强的 `Real.log_le_rpow_div`，只需 `0 ≤ x`）；
* `x^a (log x)^m ≤ x^(a + mδ) / δ^m`；
* `a < 1` 时 `∀ ε > 0, ∃ N, ∀ n ≥ N, n^a (log n)^m ≤ ε·n`（任意实 `a < 1`、任意 `m`）；
* 自然指数版本 `p < q` 时 `n^(p/q) (log n)^m = o(n)`。

阈值 `N` 是存在性的（由 `n^(−r) → 0` 得到），不给出闭式。只依赖 Mathlib。

## 16. `BudgetLittleO`：截断预算是 `o(n)`

对 `HighWeightMajorUpperFromFull` 的三个预算函数，证明

```
∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ K, (K+1) ≤ n^(1/3) → budgetMaj n K + budgetConv n K + budgetMin n K ≤ ε·n
```

证明路线：`Nat.log 2 (n+2) ≤ 4 log n`（`Real.natLog_le_logb` + `Real.log_two_gt_d9`）⇒ `Q n ≤ 16 log² n`；
四项平方根用 `Real.sqrt_le_iff` 控制；总预算 `≤ 5129 · n^(2/3) · (log n)^6`；再用 `δ = 1/42` 与
`tendsto_rpow_neg_atTop` 得 `o(n)`。截断条件 `K+1 ≤ n^(1/3)` 是本质的（`K` 与 `n` 同阶时主弧预算不小于 `n`）。
社区依赖 9 个（含 `HighWeightMajorUpperFromFull` 的全部依赖）。

## 17. `RamanujanSumBasics`：Ramanujan 和

`cR q k = ∑_{0 ≤ a ≤ q, (a,q)=1} E(a·k/q)`。Mathlib 没有 Ramanujan 和的 API，本模块从零证明：

* 除数展开 `cR q k = ∑_{d ∣ q} μ(d)·[q/d ∣ k]·(q/d)`；
* `2 ≤ q` 时 `cR q 1 = μ(q)`，非平方自由时为 0；`1 ≤ q` 时模周期性 `cR q k = cR q (k mod q)` 与互素时 `cR q k = cR q 1`；
* `q ≠ 1` 时 `‖cR q k‖ ≤ φ(q)`、`cR q 0 = φ(q)`。

注意：按本定义 `q = 1` 是退化的（`0` 与 `1` 都与 1 互素，`cR 1 k = 2`），所以「`1 ≤ q` 时 `cR q 1 = μ(q)`」在 `q = 1` 为假，结论都按 `2 ≤ q` 陈述。只依赖 Mathlib。

## 18. `MajorArcLocalModel`：主弧积分按有理中心分解

在 `2·Q(n)² < n`（弧互不相交）下：

* `arcs n = ⋃_{q ∈ [1,Q]} ⋃_{a ∈ redRange q} [a/q − Q/(qn), a/q + Q/(qn)]`，且不同中心的邻域两两不交；
* **精确分解（区间裁剪到 `[0,1]`）**：`majorU n u = ∑_{q} ∑_{a} ∫_{max 0 (a/q−Q/(qn))}^{min 1 (a/q+Q/(qn))} fU n u`；
* **未裁剪和的精确恒等式**：`∑_{q} ∑_{a} ∫_{a/q−Q/(qn)}^{a/q+Q/(qn)} fU n u = majorU n u + ∫_{-Q/n}^{0} fU n u + ∫_{1}^{1+Q/n} fU n u`
  （只有 `(q,a) = (1,0)` 与 `(1,1)` 两个邻域伸出 `[0,1]`），并有误差界
  `‖未裁剪和 − majorU‖ ≤ 2Q/n·(Σ|u|)²`；
* 单个邻域上的积分上界 `‖∫_c^d fU n u‖ ≤ (d−c)·(Σ|u|)²`。

**重要提醒**：任务书里「未裁剪和 = majorU」的字面等式是**假的**（边界两项一般不为零），本模块给出的是上面
的精确恒等式与误差界。阈值必须写成 `2 * ((Nat.log 2 (n + 2)) ^ 2) ^ 2 < n`。社区依赖 2 个。

## 19. `MajorArcResidueModel`：单个有理弧上的局部模型

把第 14、17 条与 `WeightArcSplit` 接起来：

* **平移换元** `∫_c^d fU n u = ∫_{c−a/q}^{d−a/q} (S n u (a/q+β))²·E(−n(a/q+β))`（无条件成立）；
* **剩余类展开** `(S n u (a/q+β))²·E(−n(a/q+β)) = E(−n a/q)·∑_{r,s < q} E(r a/q)E(s a/q)·(Sres_r β·Sres_s β·E(−nβ))`；
* **相位和** `∑_{r < q} E(r·n·a/q) = [q ∣ n·a]·q`，以及 `2 ≤ q` 时 `∑_{r < q, (r,q)=1} E(rk/q) = cR q k`
  （`q = 1` 时左端为 1 而 `cR 1 k = 2`，故主定理按 `1 ≤ q → q ≠ 1` 陈述；无条件形式是
  `phase_sum_coprime_ite`）；
* 类质量上界 `‖Sres_r β‖ ≤ ∑_{k ≡ r [q]} |u k|` 与 `‖Sres_r β·Sres_s β‖ ≤ (Σ|u|)²`；
* 组合形式 `integral_arc_residue_model`（把 `E(−n a/q)` 提出 β 积分）。

社区依赖 4 个。

## 20. `RamanujanSumBounds`：Ramanujan 和的界

在第 17 条基础上（`2 ≤ q`）：除数和形式 `cR q k = ∑_{m ∣ gcd q k} m·μ(q/m)`、`‖cR q k‖ ≤ gcd q k`、
`q/gcd q k` 非平方自由时 `cR q k = 0`、`gcd q k = 1` 时 `= μ(q)`、`‖cR q k‖ ≤ q`；`_aux` 里还有互素乘法性
`cR (ab) k = cR a k · cR b k` 与素数幂的显式值。注意 `‖cR q k‖ ≤ gcd q k` **不能**用三角不等式证
（那样只能得到 `σ(gcd q k)`），这里是用乘法性加素数幂值证的；`2 ≤ q` 必要（`cR 1 k = 2`）。

## 21. `HarmonicBounds`：调和和

`harm n = ∑_{1 ≤ k ≤ n} 1/k`：单调性、`log(n+1) ≤ harm n ≤ log n + 1`、更锐的 `≤ log n + 5/6`
（`2 ≤ n`，`n = 2` 时 `≤ log n + 3/2 − log 2` 取等）、`harm2 n ≤ 2 − 1/n`、伸缩恒等式
`∑ 1/(k(k+1)) = 1 − 1/(n+1)`、二进区间和 `∑_{n < k ≤ 2n} 1/k ≤ log 2 + 1/n`，以及 40 余条可复用引理。
注意 `harm n ≤ log n + 1/2` 是**假的**（`harm n − log n > γ > 1/2`）。只依赖 Mathlib。

## 22. `ResidueDiagonalSplit`：对角与非对角

把局部模型里的双重剩余类求和 `pairSum` 拆成对角项 `diagSum`（主项）与非对角项 `offDiagSum`：
`pairSum = diagSum + offDiagSum`，`diagSum = ∑_r E(2ra/q)·(Sres_r β)²·E(−nβ)`，
`‖diagSum‖ ≤ ∑_r ‖Sres_r‖²`，`‖offDiagSum‖ ≤ ∑_r ‖Sres_r‖·∑_{s≠r} ‖Sres_s‖ ≤ (∑_r ‖Sres_r‖)²`，
并且 `pairSum = (S n u (a/q+β))²·E(−nβ)`（`1 ≤ q`）。

**两条使用提醒**：① `pairSum` 只带 `E(−nβ)`，真正的被积函数还要乘上单位模因子 `E(−n·a/q)`
（范数界不受影响，复值等式指的是模型）；② 这里只做了三角不等式，非对角项**没有证明抵消**——
真正的节省需要对 `r` 的正交性或双线性估计，本模块不提供。

## 23. `ResidueASumRamanujan`：对约化分子求和

主弧模型的 "a-和" 步骤：`pairTerm` 的相位合并 `E(r a/q)E(s a/q) = E((r+s)a/q)`；对 `a ∈ (ℤ/q)^*` 求和后

* `aSum n q u β = ∑_{r,s<q} cR q (r+s)·(Sres_r β·Sres_s β·E(−nβ))`（`2 ≤ q`），并可拆成对角 `cR q (2r)` 与非对角 `s ≠ r`；
* 上界 `‖aSum‖ ≤ φ(q)·(∑_r ‖Sres_r β‖)²`，更一般的 `norm_aSum_le_of`（任给 `‖cR q k‖ ≤ C`）；
* 桥接 `∑_{a ∈ red} S n u (a/q+β)²·E(−nβ) = aSum`；`q = 1` 的主弧由 `aSum_one` 单独处理（`cR 1 k = 2` 的退化）。

社区依赖 2 个。

## 24. `MajorArcTotalExpansion`：整条主弧的显式展开

把第 18 条（弧分解）与第 19 条（单弧剩余类模型）合成：在 `1 ≤ n`、`2·Q(n)² < n` 下

* `majorU n u = ∑_{q ≤ Q} ∑_{a ∈ redRange q} ∫_{arcLo1−a/q}^{arcHi1−a/q} E(−n a/q)·∑_{r,s<q} E(r a/q)E(s a/q)·(Sres_r β Sres_s β E(−nβ)) dβ`；
* 未裁剪版等于 `majorU n u` 加两个边界积分，且 `‖未裁剪 − majorU‖ ≤ 2Q/n·(Σ|u|)²`；
* 范数上界：`‖majorU n u‖ ≤ ∑_{q,a} (2Q/(qn))·(Σ|u|)²`，以及按类质量 `classMass` 的版本与裁剪长度的锐版本
  `norm_majorU_le_clipped`；粗界 `‖majorU n u‖ ≤ 4Q²/n·(Σ|u|)²`。

注意：按类质量的界在总量上并不比 `Σ|u|` 的界更锐（`∑_{r,s} M_r M_s = (Σ|u|)²`），它只是保留了类结构；
真正更锐的是用精确裁剪长度的版本。社区依赖 6 个。

## 25. 如何核验与使用

```sh
cd lean && lake build Conjectures.Goldbach.MinorBilinearSupport
python tools/check_goldbach_tool.py Conjectures.Goldbach.MinorBilinearSupport
```

`tools/check_goldbach_tool.py` 用与 `tools/goldbach.py` 相同的静态守卫检查文件（禁用记号、import 头、
定理数量、2 MiB 上限），并打印社区依赖闭包及其大小。

## 26. 状态

二十三个文件都在本地锁定工具链下编译通过，并已通过静态守卫。它们尚未进入线上受信模块索引
（`verified-imports.json`）：要让其他用户在线上 `import`，需要按平台流程把模块合并到 `main`
并登记为已核验模块。它们不改动任何冻结命题，也不占用新的计分任务 ID。

---

## English

Twenty-three importable tool modules derived from verified modules only (Lean `v4.36.0`, Mathlib
`fc4f59e5`, axioms `[propext, Classical.choice, Quot.sound]`).

1. **`MinorBilinearSupport`** — parametric cutoff `K` for the minor-arc bilinear form: explicit
   low-low and low-high bounds and the bilinear split, with a reusable `_aux` namespace
   (`bilin`, `S`, `arcs`, `cut`, `rest`, `norm_bilin_le_l1`, `norm_bilin_le_l2`, `bilin_split`, ...).
2. **`MinorMarginToGoldbach`** — pointwise certificate: at a single `n`, a major-arc floor `c * n`
   plus a high-high minor term that beats the explicit low-part budget of the cutoff `K` gives a
   prime pair for `n` (uses `re_bilin_self_ge`, `ArcCoefficientSum`, `LogCorrelationIff`).
3. **`MajorUpperToGoldbach`** — a major-arc upper bound `Re major n ≤ conv n + e n` (eventually, for
   every `e > 0`) implies that every sufficiently large even number is a sum of two primes; combined
   with the verified major-arc floor this is exactly the remaining analytic gap in major-arc language.
4. **`FullGoldbachFromMinor`** — last-mile assembly: a finite check up to `B`, the major-arc floor
   above `B` and a signed minor-arc floor above `B` give a prime pair for every even `n ≥ 4`;
   `eventual_form` in the `_aux` namespace combines the verified floor with the open minor-arc saving.
5. **`WeightArcSplit`** — major/minor decomposition for an arbitrary weight `u`: `major + minor = conv`
   (complex and real-part forms) and the pointwise equivalence between a signed minor lower bound and
   a major-arc upper bound; the general-weight version of `MinorSavingIffMajorUpper`.
6. **`RepresentationWeightBridge`** — for even `n ≥ 6`, `(log 3)^2 * #reps n ≤ conv w w n ≤
   (log n)^2 * #reps n` and `0 < conv w w n ↔ 0 < #reps n`, where `#reps n` counts ordered prime
   pairs; converts counting results into lower bounds for the logarithmically weighted convolution.
   Depends on Mathlib only.
7. **`ConvolutionBasics`** — for arbitrary weights: `conv u v n = conv v u n`, the Cauchy–Schwarz
   bound `conv u v n ≤ sqrt (Σ u²) * sqrt (Σ v²)`, the reflected sum of squares, a single-term lower
   bound, non-negativity and support truncation. Depends on Mathlib only.
8. **`HighWeightMajorUpperToGoldbach`** — per-target criterion combining the tools above: a
   major-arc floor `c * n` for the prime weight, a major-arc upper bound for the truncated weight
   `rest K` with error `(c/2) n`, and the explicit low-part budget `B(n, K) ≤ (c/4) n` give a prime
   pair at `n`; the `_aux` namespace provides the definitional bridges between the two tool modules.
9. **`MajorBilinearSupport`** — the major-arc analogue of tool 1: the arc length bound
   `volume (arcs n ∩ (0,1]) ≤ 4 Q(n)^2 / n`, an integral bound over the arcs for bounded integrands,
   the bilinear major-arc form with an ℓ¹ bound, and the transfer
   `majorU n (restU K u) = majorU n u − 2 majorB n u (cutU K u) + majorU n (cutU K u)`; with
   `K = ⌊n^(1/3)⌋` the low-part terms are `o(n)`, so a major-arc upper bound for the full weight
   yields one for the truncated weight.
10. **`HighWeightMajorUpperFromFull`** — closes the chain: a major-arc floor `c n`, a major-arc
    upper bound for the *full* prime weight with error `(c/4) n` and the explicit budgets
    `budgetMaj + budgetConv + budgetMin ≤ (c/4) n` give a prime pair at `n`.
11. **`ConvolutionAlgebra`** — add/sub/scalar/zero linearity and support truncation for the
    convolution of arbitrary weights. Mathlib only.
12. **`PhasePeriodicity`** — `E (x+y) = E x * E y`, `E` equals one at integers, integer periodicity
    of `E` and of the exponential sum `S`, conjugation identities and `‖E‖ = 1`, `norm_S_le`.
    Mathlib only.
13. **`PrimeWeightBasics`** — support, positivity and logarithmic bounds for the prime weight, non-
    negativity and single-term bounds for its self-convolution, positivity from a prime pair and the
    vanishing criterion. Mathlib only.
14. **`MajorArcResidueSplit`** — the first step of major-arc analysis: `S n u (a/q + β)` split over
    residue classes `Sres n q r u β`, the partition identity `∑_{r<q} Sres = S`, an ℓ¹ bound for each
    class, and the correct periodicity statement (`Sres_eq_ite`). Mathlib only.
15. **`LogPowerLittleO`** — `log x ≤ x^δ / δ`, `x^a (log x)^m ≤ x^(a+mδ) / δ^m`, and
    `n^a (log n)^m = o(n)` for every real `a < 1`. Mathlib only.
16. **`BudgetLittleO`** — the three explicit budgets of tool 10 are `o(n)` whenever
    `K + 1 ≤ n^(1/3)`, so the per-target criteria become eventual statements.
17. **`RamanujanSumBasics`** — Ramanujan sums from scratch (Mathlib has no API): divisor expansion,
    `cR q 1 = μ(q)` for `2 ≤ q`, vanishing for non-squarefree moduli, periodicity, and the trivial
    bound; the modulus `q = 1` is degenerate under the range-`[0, q]` convention (`cR 1 k = 2`).
18. **`MajorArcLocalModel`** — the major-arc integral as a finite sum of integrals over the rational
    neighbourhoods (disjoint for `2 Q^2 < n`): exact decomposition with intervals clipped to `[0,1]`,
    the exact identity for the unclipped sum including the two boundary integrals, and the error
    bound `‖unclipped − majorU‖ ≤ 2 Q / n · (Σ|u|)²`. The naive unclipped equality is false.
19. **`MajorArcResidueModel`** — on a single rational arc: the translation identity, the
    residue-class expansion of the integrand, and the phase sums in Ramanujan form.
20. **`RamanujanSumBounds`** — `cR q k = ∑_{m ∣ gcd q k} m μ(q/m)`, `‖cR q k‖ ≤ gcd q k`, vanishing
    when `q / gcd q k` is not squarefree, `cR q 1 = μ q` for `2 ≤ q`, plus multiplicativity and the
    explicit prime-power value; the bound by `gcd` needs multiplicativity, not the triangle
    inequality (that only gives `σ(gcd)`).
21. **`HarmonicBounds`** — explicit two-sided bounds for `harm n = ∑_{1 ≤ k ≤ n} 1/k` (including the
    sharp `≤ log n + 5/6`), `harm2 n ≤ 2 − 1/n`, the telescoping identity `∑ 1/(k(k+1))` and dyadic
    sums; note `harm n ≤ log n + 1/2` is false. Mathlib only.
22. **`ResidueDiagonalSplit`** — diagonal/off-diagonal split of the local model with bounds; the
    module isolates the off-diagonal pairs but proves no cancellation, and `pairSum` carries only
    `E(−nβ)` (the true integrand has the extra factor `E(−n a/q)`).
23. **`ResidueASumRamanujan`** — summing the local model over the reduced numerators turns the
    phases into Ramanujan sums: `aSum = ∑_{r,s} cR q (r+s) Sres_r Sres_s E(−nβ)` for `2 ≤ q`, with
    the totient bound and the `q = 1` case handled separately.
24. **`MajorArcTotalExpansion`** — the whole major-arc integral as an explicit finite sum of the
    per-arc residue expansions (clipped form), the unclipped identity with the two boundary
    integrals, and norm bounds including the sharp clipped-length version.

Check with `cd lean && lake build <module>` and
`python tools/check_goldbach_tool.py <module>` (static guard plus community dependency closure).
