# GRH 下的 Linnik–Goldbach 有限段加权下界

**任务**：[L-goldbach-cut-627f43e777264696da357a93](https://www.goldbach.tech/?lemma=L-goldbach-cut-627f43e777264696da357a93)  
**提交者**：[JiangZhexin](https://github.com/JiangZhexin) · **核验状态**：本地 Lean 内核通过，提交维护者人工复核。

在冻结声明的显式 Dirichlet GRH 前提下，证明每个满足原题下界的偶数 \(N\)，若 \(L=\lfloor\log_2(101N/800)floor\le139\)，则存在 \(7\le d\le10\) 使原题定义的 \(U<W\)。有限段为 \(71\le L\le139\)。不证明 \(L\ge140\) 的尾段，也不主张证明 GRH 或二元哥德巴赫猜想。

- [冻结命题的 Lean 声明](src/GBLinnikFrozenAssembly.lean)：`GBLinnikFrozenAssembly.frozen`。
- [完整证明入口](src/GBLinnikLinnikComplete.lean)：`GBLinnikLinnikComplete.exact_frozen`。15 个代表方向经对称性覆盖全部 28 个方向。
- [复验说明](REPLAY.md) · [源码 SHA-256 清单](lean-source.sha256) · [本地公理审计](lean-verification.txt)。
- 3,846 个 Lean 源模块按本地已验证版逐字保留，未压缩约 18.44 MiB；因此按人工复核项目的方式提交源码目录，不按标准工作台单文件路由登记。

参考 [Linnik–Goldbach 上游 v3 原稿](https://github.com/Visio-Vanitas/buchstab-switching/blob/00452dcaecaf65745301ae0013a5e173d2c97699/1%2B1/manuscript/linnik_goldbach_all_range.tex)。Hadamard 等解析源码保留 Nicholas Bulka 的原始版权和 [Apache 2.0 许可](LICENSE-Nicholas-Bulka.txt)，本项目文件附[相应许可](LICENSE-Goldbach-project.txt)。
