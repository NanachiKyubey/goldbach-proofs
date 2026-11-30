# buchstab-switching

**简体中文** · [English](README.en.md)

> 致陈氏定理提出 60 周年（1966–2026）：为百万人的数学。

本仓库用 Lean 4 形式化陈氏型表示 $N=p+m$，其中 $p$ 是素数，$m$ 是正整数。记 $\Omega(m)$ 为按重数计算的素因子个数。

## K2：每个偶数的「1 + 2」表示

在狄利克雷 $L$ 函数的广义黎曼猜想（GRH）下，每个 $N\ge 4\times10^{18}$ 的偶数都可以写成 $N=p+m$，且 $\Omega(m)\le 2$。对 $4\le N<4\times10^{18}$，全偶数推论显式使用已有的有限哥德巴赫验证 `External.SmallEvenPremise`。

v2 已在 Lean 中验完 18 个分块的全部 264 个舍入证书分片，并将有限区间与渐近区间的证明接入顶层定理。

[K2 中文说明](k2/README.md) · [顶层定理](k2/BuchstabSwitchingK2/AllEvenOnePlusTwo.lean) · [论文 PDF](paper/k2/main.pdf) · [验收记录](k2/reproduction-reports/v2-2026-11-29.md)

## 各项目覆盖的区间

| 项目 | 有限区间 | 渐近区间 |
| --- | --- | --- |
| [K2 · 1 + 2](k2/README.md) | 从 $4\times10^{18}$ 到 $10^{25000}$，通过 18 个精细分块和粗网格线性筛证明衔接 | 从 $10^{25000}$ 起，仅需 GRH |
| [K3 · 1 + 3](k3/README.md) | 在 $[4\times10^{18},10^{600})$ 的 127 段上做 Buchstab–Richert 加权筛切换 | 从 $10^{600}$ 起，使用闭区间 $(H^*)$ 与 Selberg 平方筛 |
| [K4 · 1 + 4](k4/README.md) | 在 $[4\times10^{18},10^{500})$ 的 58 段上使用 Brun 分块筛 | 从 $10^{500}$ 起，使用参数 $\varepsilon=1/80$ 的线性筛 |

[共享筛法资料](shared/README.md)收录了线性筛、分块筛的推导、证书工具及输入来源。各项目的额外前提、数值余量和复核方法见各自的 README。

## 工具链与复现

K2 使用 Lean 4.36.0，Mathlib 固定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本分支的 K3、K4 使用同一工具链。

K2 的 GRH 前提为 `DirichletLNonvanishingRightOfHalf`。[GRH 声明来源](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)

### K2

从仓库根目录进入 K2 项目后，运行以下命令。

```bash
cd k2
lake exe cache get
lake build Challenge BuchstabSwitchingK2
lake env lean AxiomsCheckK2.lean
python3 scripts/quick_verify.py
```

### K4

```bash
cd k4/certificate
python3 -m unittest discover -s all_even_1p4/tests -t .
python3 -I all_even_1p4_ext/replay.py ../data/certificate/ladder_4e18_500_all.json ../data/certificate/tail/tail_at_500.json

cd ../lean/AllEvenOnePlusFour
lake exe cache get
lake build Challenge AllEvenOnePlusFour
lake env lean AxiomsCheck.lean
bash comparator/run_comparator.sh
```

### K3

```bash
cd k3
lake exe cache get
lake build
lake env lean BuchstabSwitching/Sieve/AxiomsAudit.lean
lake env lean AxiomsCheckK3.lean
python3 scripts/quick_verify.py
python3 scripts/certify_omega_le_3.py
python3 scripts/generate_lean_data.py
python3 -m scripts.sieve_cert.slab_witness_export
bash comparator/run_comparator.sh
```
