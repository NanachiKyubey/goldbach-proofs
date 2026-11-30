---
name: goldbach-lean-tools
description: Derive new importable Lean tool modules from already-verified Goldbach lemmas, verify them under the pinned toolchain (build, axioms, static guard, import smoke test), document them, and publish them safely to the repository. Use when the user asks to continue reasoning from already-pushed lemmas, to add reusable Lean tools other users can import, or to commit and push such modules.
---

# 从已核验引理推导可导入的 Lean 工具模块

目标产物是 `lean/Conjectures/<课题>/<引理>.lean` 下的新模块：只依赖已入库的已核验模块和 Mathlib，
在锁定工具链下编译通过，并且其他用户在自己的证明文件顶部写一行 `import <模块名>` 就能复用。
本技能覆盖「选题 → 写模块 → 本地核验 → 文档 → 安全提交推送」全过程。

## 1. 准备

1. 以仓库根目录为工作目录。工具链与依赖以 [lean/lean-toolchain](../../../lean/lean-toolchain) 和
   [lean/lake-manifest.json](../../../lean/lake-manifest.json) 为准，**不要运行 `lake update`**。
   首次需要 `cd lean && lake exe cache get`。
2. 本机若出现 `error: missing config key GIT_CONFIG_KEY_0`，在每条 git/lake 命令前设
   `$env:GIT_CONFIG_COUNT='0'`（PowerShell）或 `GIT_CONFIG_COUNT=0`（bash）。
3. 确认要依赖的模块已在 `main` 上并已编译：`cd lean && lake build Conjectures.Goldbach.<依赖>`。
   依赖模块很大时（数百 KB）先在后台构建，同时写新模块。

## 2. 选题：只从已核验结论出发，做成带参数的定理

1. 读 [research/gaps.json](../../../research/gaps.json)（`gaps[].module`、`file`、`imports`、`brief`）
   找已核验模块和开放瓶颈；线上可导入模块以 <https://www.goldbach.tech/verified-imports.json> 为准。
2. 优先把只对某个具体参数成立的已核验引理**推广成带参数的定理**（任意截断、任意权、任意阈值），
   并在 `_aux` 命名空间里公开定义与引理，这正是其他用户真正会 import 的东西。
3. 组合型结论（由几条已核验引理直接推出）适合做工具模块，但要在文档里写清它不独立减弱结论。
4. 社区依赖闭包（直接 + 间接）**最多 16 个**，尽量控制在个位数。

## 3. 模块规范

- 模块名 `Conjectures.<课题>.<引理>`（平台只接受这种三段式），文件 `lean/Conjectures/<课题>/<引理>.lean`，
  主定理名与模块名一致。
- 文件顶部每行一个 `import`，之后**不得再出现 `import` 字样**。
- 可复用定义与引理放在 `namespace Conjectures.Goldbach.<Lemma>_aux` 里，公开、不要 `private`。
- 静态守卫红线（代码和注释都算）：禁用 `"`、`«»`、`x%y`（用 `Nat.mod`）、`native_decide`/`bv_decide`、
  非 `@[simp]` 属性、非上限类 `set_option`（只允许 `set_option maxRecDepth|maxHeartbeats|
  synthInstance.maxSize|synthInstance.maxHeartbeats N in`）、`axiom`、`sorry`、`admit`、`opaque`、
  `partial`、`unsafe`、`notation`/`macro`/`syntax`/`elab`/`attribute`、以 `#` 开头的命令（如 `#check`、`#eval`）、
  独立的 `Lean`/`IO`/`Meta`/`System`/`FS`/`Process`/`Lake`/`Elab`/`EIO` 词。文件不超过 2 MiB。
- 冻结命题风格的主定理用 `let` 链写全定义，再用 `intro … ; dsimp only ; change …` 对到 `_aux` 定义。

## 4. 快速开发循环

- `import Mathlib` 的文件每次 `lake env lean` 约 200 秒；**先在 `lean/scratch/` 下用定向
  `import Mathlib.<模块>` 写草稿**（约 10 秒一轮），定稿后再写成正式模块（`import Mathlib` + 社区 import）。
  草稿里可以用 `axiom` 占位外部定理，定稿时换成真实 import。
- `lake env lean <文件>` 用默认 200000 heartbeats；`lake build <模块>` 用 lakefile 的 4000000。
  单条引理超时时加 `set_option maxHeartbeats 800000 in`（守卫允许）。
- 多个智能体并行时共用同一个 `lean/.lake`：偶发 `failed to read file …Mathlib….olean` 之类的瞬时错误
  （别的进程正在写缓存），**重跑一次**即可确认；不要据此判定模块有缺陷。
- `rw`/`simp` 不能把用 `/`（`HDiv.hDiv`）陈述的引理匹配到 `Nat.div` 目标上；除法步骤用 `exact`/`calc`
  或先 `have` 成 `Nat.div` 形式。
- 常见 API 陷阱（本项目实测）：
  - `intervalIntegral.norm_integral_le_of_norm_le_const` 用 `refine (… ?_).trans_eq ?_` 形式；
    写成 `have h := … ?_` 会卡在 `IsLocallyFiniteMeasure` 实例上。
  - `Continuous.intervalIntegrable` 需要 `(μ := volume)`。
  - 当前 Mathlib 名称是 `Set.indicator_of_notMem`（不是 `indicator_of_not_mem`）；
    `Real.log_nonneg : 1 ≤ x → 0 ≤ log x`（不是 iff）。
  - 积分 Hölder `integral_mul_norm_le_Lp_mul_Lq` 要显式 `(p := 2) (q := 2)`，且两边指数写 `(2 : ℝ)`，
    否则 `isDefEq` 会超时；`^ (2 : ℝ)` 与 `^ 2` 之间用 `Real.rpow_two` 转换。
  - `simp only [pow_two]` 会把定义里的 `(Nat.log 2 (n+2))^2` 一并展开，破坏与已核验命题的匹配；
    只在 `intervalIntegral.integral_congr` 里对被积函数局部 `rw [pow_two]`。

## 5. 本地核验（四步都要过）

运行 [scripts/verify_tool.py](scripts/verify_tool.py)：

```sh
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.<Lemma> --smoke
```

它依次做：静态守卫与社区依赖闭包（复用 `tools/goldbach.py` 的规则）→ `lake build` →
`#print axioms`（只允许 `propext, Classical.choice, Quot.sound`）→ 可选的 import 冒烟文件。
`tools/check_goldbach_tool.py` 也能单独跑守卫与闭包检查。

## 6. 数学复核清单

- 量词与阈值：存在量词给出的常数（如主弧下界的 `c`、阈值 `N`）在结论里是否被正确取用；
  需要 `n ≥ 1` 的地方（如 `log n ≥ 0`）是否在阈值里显式保证。
- 每条上界/下界写回定义手算一遍（ℓ¹、ℓ²、Parseval、双线性展开、实部与范数的关系）。
- 结论为真的前提是否只是「已核验模块 + Mathlib」，没有偷偷引入未证估计。
- 推送前确认依赖没在远端变过：
  `git diff <本地基线>..origin/main -- <依赖模块> lean/lean-toolchain lean/lakefile.toml lean/lake-manifest.json`。

## 7. 文档

在 `research/notes/` 写一条中英双语说明：模块表（主定理 + 社区依赖数）、`_aux` 命名空间里可复用的定义与引理、
用法示例、`cd lean && lake build <模块>` 与守卫脚本的核验命令、以及状态（是否已进入线上受信模块索引）。
组合型工具要写明哪些前提在逻辑上等价于结论的一部分。

## 8. 提交与推送（不破坏用户工作树）

1. `git fetch origin main`，看 `git rev-list --left-right --count HEAD...origin/main`。
2. 若本地分支落后或工作区有其他未提交改动，**不要** `pull`/`rebase`/`stash` 用户的树。改用临时 worktree：
   ```sh
   git worktree add --detach <临时目录> origin/main
   ```
   然后只把新增文件复制进去，`git -C <临时目录> add -- <文件…>`、`git -C <临时目录> commit -m "…"`，
   核对 `git -C <临时目录> show --stat --format= HEAD` 只含这些文件。
   不要把长命令接到 `Select-Object -First N` 之类的截断管道上——管道提前结束会杀掉 git，留下锁死的 worktree
   （出现 `locked worktree` 时先 `git worktree unlock <路径>` 再 `git worktree prune`）。
3. 推送：`git -C <临时目录> push origin HEAD:main`。若凭据助手在沙箱里跑不起来（`couldn't create signal pipe`），
   用 `gh auth token` 取出令牌并以 `git -c "http.extraheader=AUTHORIZATION: basic <base64(x-access-token:TOKEN)>"` 推送，
   令牌不要写进命令字面量。
4. `git worktree remove --force <临时目录>` 清理；最后 `git ls-remote origin refs/heads/main` 确认 SHA。
5. 提醒用户：本地若还留着同名的未跟踪副本，先删除或 stash 再 `git pull`，否则会被
   “untracked working tree files would be overwritten” 挡住；文件进入 `main` 后，线上其他用户可 import
   仍需平台把模块纳入受信快照 / `verified-imports.json`。
