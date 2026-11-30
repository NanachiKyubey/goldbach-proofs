# abc 任务拆分 2

**第一轮最值得同时开工的三件事**是构造一族真正满足初始算术条件的 Frey 曲线，在它的同一个坏处构造允许的 Θ/Kummer 见证，以及从相反方向刻画该处**所有**允许见证的像。三组交付同一个有限商上的元素、子集和指数。这样，即使证明弱 abc 的尝试失败，也能定位缺的是哪个方向、哪种允许操作，抑或哪个全局误差。

**领取状态（北京时间 2026-11-30 16:47）**。生产站仍列出 84 条待证题，其中 80 条供常规领取，4 条限按 ID 挑战。本轮对这 80 条生成题逐条复审，决定关闭其中 72 条的新领取，把另外 8 条改为按 ID 挑战。两项规则已经在隔离任务台逐题验收，生产站此时尚未启用。新工作归并为 8 个交付包，其中 1 条深层 Θ 格指数题已有可供审查的双语题面。[生产任务列表][tasks] · [线上领取状态第一页][open-page] · [站点版本][health]

## 一　平台待证清单和可直接复用的结果

2026-11-30 北京时间 **16:03:06** 取 abc 分站生产目录，修订为 `bb71bad7ad722e203a0392618e228a83c4c90a80`。共 198 题，114 题通过，**84 题待证**，累计 205 次尝试。66 道原题有 62 道通过，132 道平台拆题有 52 道通过。84 条待证记录全部在原路线「全局高度与 abc」，前六条路线的 56 条原题全部通过。逐题下载了 84 份冻结 Lean 声明，按原 UTF-8 字节核对 SHA-256，均与生产目录相符。文末按四个母题列出完整清单，可点开每一条原声明。[分站][desk] · [判断证明状态的接口][status] · [可领取清单][tasks] · [生产修订的原题目录][prod]

| 待证原题 | 精确目标。下文 $c=a+b$，$D=\operatorname{rad}(abc)$，$h=\log c$，$r=\log D$ | 依附该原题的待证拆题 |
| --- | --- | ---: |
| JA-0059 `weak-abc` | $\exists B>1,C,\ \forall\,a,b>0$ 互素，$h\le Br+C$。固定一个指数已是开放问题。 | 24 |
| JA-0066 `frey-upper-at-seven` | $\exists K,\ \forall(a,b),\ H\le(15/8)r+K$，其中 $H=\tfrac12\log(16(a^2+ab+b^2))$。这个式子的量词仍覆盖每个三元组。 | 14 |
| JA-0061 `uniform-frey-upper` | 每个素数 $\ell\ge7$ 均有 $K_\ell$，对所有三元组有 $H\le(1+k_\ell)r+K_\ell$，$k_\ell=4\ell/((\ell-3)(\ell+1))$。 | 6 |
| JA-0065 `endpoint` | $\forall\varepsilon>0,\ \exists C_\varepsilon,\ \forall(a,b),\ h\le(1+\varepsilon)r+C_\varepsilon$。 | 36 |

四道原题均可按 ID 点名挑战。16:03 的分配表中有两条生成题处于 working。该时刻 84 条均可领取，已有分配的题允许并行。列表读到的「待证」「正在领取」「可领取」是三个字段。领取状态会快于冻结声明更新。[任务列表][tasks] · [目录状态][status]

**已有证明具体交付了什么。**

| 已验收输入 | 可以拿走的数学内容 | 需要另行构造的对象 |
| --- | --- | --- |
| JA-0001–0008 | 在非空分裂坏处集上检查印本的符号，在两个 5 进处和张量平衡关系上检验加权体积，计算张量行列式、次数权重。 | 下文共同包络的测度及它和论文两种区域之间的映射。 |
| JA-0009–0028 | 缩放对数等距、实际双边 Θ 级数的范数、29 进浅层模型的三个喷射，以及十四维余商中任意三点至少留下 $29^{11}$ 的指数。 | 真实允许像的成员资格、分歧层和所有深度的格指数。JA-0028 的剩余提升和范数假设须在实际域上实例化。 |
| JA-0029–0045 | 整层取迹、取整、零化子、子群指数、可测集合占比。JA-0042 **假设**三点同属一个标签。JA-0044 给有限阿贝尔群的零化子恒等式，JA-0045 给循环商上指定集合的 Parseval 式。 | 论文的映射确实产生这些点，或实际指示函数在指定归一下有足够质量。 |
| JA-0046–0058 | 同一实数 $R$ 的消元，Frey 整模型的 $\Delta,c_4$，一族奇坏处的有界重数估计，以及根基和无穷高度比较。 | JA-0055 已经假设每个重数 $\le M$。新的局部 Szpiro 任务须由另一个可验算的条件推出深处的控制。 |
| JA-0060、0062–0064 | 接受四条几何和算术输入的高度归约、选 $\ell$ 的数值引理、固定指数和每个 $\varepsilon$ 的两个组合证明。 | 同一个真实包络上的两端估计，以及对全体三元组一致的根基预算。 |

正反路线都可以引用这 62 个已验收原题及适用的已验收拆题。一例是已验收的平方提升 `cut-7ed0b9c0917aa6adbbd74ec1`。对不相等的互素加数，它构造平方特殊族，其和至少为原和的平方除以 4，根基至多为原根基的 $4c$ 倍。研究平方三元组的整族因此有回到 JA-0065 的已登记归约。只解决有限个平方例子仍缺整族估计。[已登记的充分分解][squarecut] · [原题与已证引理][base]

## 二　正反双方须交接的同一个估计

令 $m=(\ell-1)/2$，$b_\ell=(\ell+1)/4$，$A_\ell=\ell(\ell+1)/12$。对每个 Frey 输入，先写下实际标签、坏处代表、次数和测度，再定义有限处 Tate 质量 $Q\ge0$、同一包络的有符号对数体积 $R$、上界误差 $U$、下界缺额 $\delta$ 和高度余项 $A_\infty$。例如按有限扩张 $F/\mathbb Q$ 的归一化，

$$
 Q_p=\frac{\log p}{2\ell[F:\mathbb Q]}
       \sum_{\substack{w\mid p\\w\ \mathrm{selected}}} f_w\operatorname{ord}_w(q_w),
 \qquad Q=\sum_p Q_p,\qquad L=2\ell Q .
$$

若正向组在同一标记上证明

$$
 -b_\ell Q-\delta\le R\le -A_\ell Q+U,\qquad
 H\le L/6+A_\infty ,
$$

则 $(A_\ell-b_\ell)Q\le U+\delta$，从而 $H\le A_\infty+k_\ell(U+\delta)$。**决定指数的待证式**为

$$
 A_\infty+k_\ell(U+\delta)\le B\,r+K .
 \tag{1}
$$

$\ell=7$ 时 $A_7=14/3,\ b_7=2,\ k_7=7/8$。对全体三元组做到 $B=15/8$，即可依次调用 JA-0060、0064、0058 得到 JA-0066 和 JA-0059。若只能做到更大的固定 $B$，仍可单独交 JA-0059。对任给 $\varepsilon$ 先固定足够大的 $\ell$，再取得对所有三元组统一的 $K_\ell$，才可用 $k_\ell\to0$ 和 JA-0063。JA-0061 与完整 abc 在现有高度比较下等强，把它列为独立输入并没有拆小困难。[高度归约][transfer] · [完整 abc 的归约][heightbridge]

红队和正向组共用式 (1)。当欲排除某个**指定方案**在目标指数 $B$ 的预算时，记 $\mathcal V_\ell(x)$ 为对三元组 $x$ 真正允许的选择，$T_\ell(x,v)$ 为按该方案全部估计得到的右端 $A_\infty+k_\ell(U+\delta)$。若方法能逐三元组选择 $v$，则要证

$$
 \forall K\ \exists x\ \forall v\in\mathcal V_\ell(x),\quad
 T_\ell(x,v)> B\,r(x)+K.
 \tag{2}
$$

$T_\ell$ 必须来自冻结的规则，允许的最优代价须用下界控制。只给一个很大的可选误差上界，无法证明 (2)。若允许 $\ell$ 随输入选取，最后的全称量词要同时覆盖所有合规 $(\ell,v)$。排除 $B=15/8$ 仍留下其他固定指数。要排除这套规则通往**任意**固定弱指数，须使 (2) 对每个 $B>1$ 成立。若讨论改进 Stewart–Yu 类型的次指数界，则把右端换成相应基准函数，例如 $\log c\ll D^{1/3}(\log D)^3$ 的量级，明确要改的是幂次还是对数因子。这是关于证明方法能给出的估计的命题，和求真正推翻 abc 的整数三元组是两种不同的数学任务。[Stewart–Yu，2001，主定理][sy]

## 三　主题一　继续形式化 Joshi ATS，交付正向和红队共用的对象

工作目录是 `lean/Migrated/abc/NanachiKyubey/KirtiJoshi-abc`。从现有 `ArithmeticTeichmullerSpaces`、LANA 局部模块和实际论文继续开发。Prologue、Act1Scene1 的旧阶段顺序不作为排队条件。下面各组可以先在相同输入的局部版本上开发，再组合。原工程登记的 `build_adelicThetaLink`、`build_thetaLiftLog`、`build_packetCollationHull`、`build_volumeTransfer` 各有命名的构造债务。构造工作可以越过阶段，交付时仍须列明实际提供的字段或尚待供应的数学假设。[源码][ats] · [四个构造义务][obligations] · [实际生产者的类型][contracts]

全系列的覆盖顺序按用处排。ATS I 与算术全纯结构负责基点、untilt 和标记。II 负责 Θ 值，II½ 负责各处算术结构与乘积公式。III 的 §3–9 负责初始数据、允许映射、两种区域和体积。IV 负责从同一数据到高度、导子和根基的比较。每个模块可以交出原文的正面实现、原文命题的反例或显式前提下的修订版本。三种交付要给出各自原文位置及类型。已有符号反例的原式直接复用，修订式另起名字。[ATS I][ji] · [II][jii] · [II½][jhalf] · [III v4][jiii] · [IV][jiv] · [3.12 审计，固定版本][audit]

表中编号供本次文档内分工。每行有独立的数学交付。后两列指向主题二 P／E 和主题三 R 中实际使用它的工作。

| 编号 | 出发点与待交付的命题或构造 | 供正向使用 | 供红队使用 |
| --- | --- | --- | --- |
| F01 | 从实际扭点域、原平移二阶点和同一上层素点出发，证明逆坐标在剩余中心的分母非零。用除法多项式及非奇异性，在原图局部环内构造逆坐标。 | P01 固定 Tate 展开的尖点 | R01 检查反例也落在原纤维 |
| F02 | 原平移的两个坐标剩余已在系数域。证明它们和所需单位生成整条上层剩余域，并识别实际 cusp。逐个说明正规化、完备化与剩余域映射。 | P01、P08 使两种见证源于同一点 | R01 排除另换等势剩余域 |
| F03 | 用同一全局种子生产扭域、每个标记处的完备域和同源 `TateFamily`。分别记录乘法约化、根选择和更改根的群作用。 | P01、P12 提供 $q_w$ | R02 检查深族满足定义 |
| F04 | 由算术全纯结构的解析点构造实际 untilt、tilt、Fontaine $\theta$ 与共同系数嵌入。证明 Frobenius 运送的核、半径及标记的相容图。 | P03、P06 把测试送到同一域 | R05 检查运输是否引进新系数 |
| F05 | 以同一源的周期环提升计算 Θ 值及其专化，逐个记下普通范数、$j^2$ 重标度和取上确界用到的半径。 | P02 取实际函数的局部值 | R06 检查能否在同一张量保留两种标度 |
| F06 | 固定 $s,w,j$，从相容根塔构造 $1+p^*x$ 的整 Kummer 类及其有理化像，和实际 $H^1_e$/Bloch–Kato 映射对齐。核、分母及扭点逐一给出。 | P02、P03 判定真实成员 | R04 判定未被某截断层看到的类 |
| F07 | 把普通 BK 对数和 $\tau_p(x)=\log(1+p^*x)/p^*$ 放在同一图，$p^*=p$（奇 $p$）、$p^*=4$（$p=2$）。跟踪变换对理想和 Haar 测度的因子。 | P06 的 Fourier/Haar 归一 | R06 检验漏掉的尺度 |
| F08 | 列出 III 允许的每个自同构、Frobenius、跨 untilt 运输与汇集操作的源、靶和标签。证明在所用局部域的作用公式，并给出「所有允许值」的像描述或明确的两侧包含。 | P03、P04 构造新见证 | R05、R08 证明反例穷尽允许操作 |
| F09 | 分别构造 M、J 两种区域。逐个给出标签 $0,\ldots,j$ 的填充、跨标记汇集和纯张量像。判定哪些区域包含同一组主单位的张量。 | P07、P09 识别 Rallis 测试支撑 | R07、R09 排除上、下界错用对象 |
| F10 | 证明从实际局部值到其加法闭包的映射，刻画闭包在 $W/L_0$ 的像，并检查 $L_0\subseteq C$ 的适用条件。 | P04、P05 识别商和指数 | R03、R08 求实际生成格的上包络 |
| F11 | 在有限 étale 张量 $T=\prod F_\alpha$ 明确定义逐分量理想包络和原整张量序。比较它们与加法凸闭包的包含，量出归一化的指数。 | P10 计算饱和的价格 | R06、R09 识别饱和新增的方向 |
| F12 | 由同一塔生产模域处的代表、纤维、$e_w,f_w$ 和局部次数。证明纤维权重和，单列遗漏处质量，区分每纤维选一个代表与全纤维平均。 | P12、E03 对各处加权 | R10 检查坏处质量是否在平均中消失 |
| F13 | 在 M、J 各自的有限处测度上证明可测性、几乎处处单位体积和乘积公式。给出真实区域经投影的纤维体积或条件密度。 | P07、P12 由局部得全局下界 | R07、R10 检查局部相关性 |
| F14 | 从 IV 使用的同一数据生产无穷处半径、导子、判别式、高度与局部 $q$ 的比较。列出 $p=2$、$p=\ell$ 和非分裂情形的符号与费用。 | P13–P17 把费用入账 | R11–R13 核对全局补偿 |
| F15 | 证明实际 Frey 模型的有理同构、基变换、重标记把上下界带到同一个有符号体积。分别处理测度相等、可控 Jacobian 和仅有单向包含三种情况。 | P11、P16 实例化 JA-0060 | R09、R12 检查放大容器能否保留上界 |
| F16 | 将 I–IV 中前述每个交接落实到源码声明与原文编号，给每个消费者做一次实参实例化。最后交出可单独引用的定义、已实现构造、反例及仍条件性的定理清单。 | P18 明确可组合的正向最强范围 | R14 冻结可被否定的方法类 |

F01、F02 的现有切入点是 `infinityDivisionClosurePrime_shifted_Qpt_residue_coordinates_rational`，它固定了同一素点的两个原坐标。F06、F07 可从现有局部 Kummer/对数工程起步。F09、F11 可先检验 $E=\mathbb Q_p(\sqrt p)$ 的整张量在 $E\times E$ 中两个剩余坐标相同的例子；逐分量投影全满而原张量序缺少 $(1,0)$。这两个方向可以与 F01 同时做。[原坐标定理][residue] · [Kummer 缩放对数][logmodule] · [张量与有限处计算][audit]

## 四　主题二　用 Levent 的方法和自然推广修补体积比较

Levent 工程中最接近这里的论证，是先构造许多短的整向量，控制它们张成的格的指数，再从另一边以 Gram 行列式和乘积公式估**同一个**余体积。其 `star_inequality` 消去两边共有的主量。另一组可借用的结果分别处理给定有限数据的 Weil 变换、Rallis 内积和分裂处。下面将方法转写成可检验的 Frey/ATS 任务；直接调用 Dirichlet $L$ 函数的零点位置并不能给出一个 Kummer 类的成员资格。[Levent 改写版的结构][grh-index] · [实际消元][main-ineq] · [整格、指数和乘积公式][twisted]

### 从可重做的局部算例开始

固定 $\ell=7$，先取 $p=29,\ \pi^{14}=p,\ r_t=p^t\pi,\ q_t=r_t^{14}$。这给出全分歧次数 $14$ 的计算模型。浅层 $q=29$ 的赋值为 1；有理 Frey 曲线在奇乘法坏处却有 $v_p(q_E)=2v_p(abc)$。直接用浅层模型做真实 Frey 验收会漏掉这一点。第二个计算选 $p=337$，令 $N\ge0,\ n=21N+15,\ a=16p^n,b=1$，取
$E_N:y^2=x(x-a)(x+1)$。以下是给 P01、R01 和 R02 的共同验算数据。

- $p$ 处切锥为 $y^2=x^2$，为分裂乘法约化。$j=256(a^2+a+1)^3/(a^2(a+1)^2)$，故 $v_p(q_E)=2n=42N+30$，且 $q_E/p^{2n}\equiv1\pmod p$，由 $q_E=j^{-1}+O(j^{-2})$ 得到后一式。在 $\pi^7=p$ 的域中可取 $r=q_E^{1/14}=p^{3N+2}\alpha\pi$，其中 $\alpha\in1+p\mathbb Z_p$。$p\equiv1\bmod 42$ 且 $6\mid 2n$，Hensel 可供给所需主单位的根。这里明确保留了真实 Tate 参数的单位部分。
- $p$ 处六阶扭点和 $i$ 都可在 $\mathbb Q_p$ 中取得，故 $L=\mathbb Q(i,E_N[6])$ 在 $p$ 完全分裂。$7\nmid2n$ 给非平凡模 7 惯性幺幂元。模 43 时 $a\equiv16$，逐点计得 $\#E_N(\mathbb F_{43})=40$，Frobenius 的特征多项式模 7 判别式为 $5$，不可约。用它与前一局部惯性证明像含 $\mathrm{SL}_2(\mathbb F_7)$，再利用 $[L:\mathbb Q]$ 只含素因子 2、3 检查限制到 $G_L$ 后的像。这给 F03 一个能验算的族。严格 Belyi、标记处选取、orbicurve 和论文允许映射仍须在同一源上交付。
- 在 $2$ 处可作 $x=4X,\ y=8Y+4X$，得 $Y^2+XY=X^3-(a/4)X^2-(a/16)X$，新判别式 $(a/16)^2(a+1)^2$ 为奇数。这是该族可单独处理 $2$ 处的原因。一般三元组的 $2$ 处另由 P13 处理。[Frey 判别式、局部最小性][base] · [原稿有限处反例与计算][audit]

在同一域中取 $q=r^{14}$，使用印出的双边级数 $\theta(q,z)=\sum_{n\in\mathbb Z}q^{n(n+1)/2}z^{2n+1}$，令 $\xi_j=\theta(q,\zeta)/\theta(q,r^j\zeta)$、$u_j=\xi_j/\xi_{j-1}$、$\xi_0=1$。固定 $j=2$，$W=r\mathcal O_E$，$L_0=r^4\mathcal O_E$。设 $p>3$，$e\ge3$，$E/\mathbb Q_p$ 全分歧次数为 $e$，$\pi^e=p\eta$，$\eta,\alpha\in\mathbb Z_p^\times$，$r=p^t\alpha\pi$，$t\in\mathbb Z_{\ge0}$，$\zeta\in\mathbb Z_p^\times$ 满足 $\zeta^7=1$ 且 $1+\zeta^2$ 为单位。对三个**指定的解析值**形成的加法格
$$
 C_3=L_0+\mathbb Z_p\tau_p(r)+\mathbb Z_p\tau_p(\xi_2)+\mathbb Z_p\tau_p(u_2),
$$
本轮提出一条可同时支持正反两方的通用题。预期 $[W:C_3]=p^{3(e-2)t}$。作如下计算即可检验。

1. 模 $r^4\mathcal O_E$，$\xi_2\equiv(1+\zeta^2)r^2$、$u_2\equiv r+\zeta^2r^3$。深层也要保留 $\tau_p(r)\equiv r-pr^2/2+p^2r^3/3$；$\tau_p(u_2)-\tau_p(r)\equiv\zeta^2r^3$。对角系数都是底域单位，故这三点和底格张成 $L_0+\mathbb Z_p r+\mathbb Z_p r^2+\mathbb Z_p r^3$。
2. 除以 $r$，按基 $1,\pi,\ldots,\pi^{e-1}$ 写 $W/L_0$，前三个循环因子阶 $p^{3t+1}$，其余阶 $p^{3t}$。三点消元后，$W/C_3$ 的因子为 $\mathbb Z/p^t$、$\mathbb Z/p^{2t}$ 及 $e-3$ 个 $\mathbb Z/p^{3t}$，给出上面的指数。对**任意**三个 $W$ 中的向量另有指数下界 $p^{3t(e-3)}$，因为它们在 $W/L_0$ 中生成的群至多有 $p^{3(3t+1)}$ 个元素。后者在 $e=14,t\ge1$ 包含既有 $p^{11}$ 的单层下界。$t=0$ 时前者恢复指定见证的满生成结论。[三喷射公开基准][audit-jets] · [浅层已证输入][jet] · [十四维已证秩亏][deficit]
3. $e=14,p=29$ 给 $29^{36t}$，$e=7,p=337$ 给 $337^{15t}$。取 $\nu=\log\mu/e$、$\mu(\mathcal O_E)=1$ 和 $Q_p=(t+1/e)\log p$，则 $\nu(C_3)=-Q_p-3(e-2)t\log(p)/e$。在 $e=7$ 模型，$-2Q_p-\nu(C_3)=(8t-1)\log(p)/7$。这精确量出线性下界的缺口。若真实包络包含 $C_3$，所得是它的**下界**；若全部允许操作的像都落在 $C_3$，才能把同一个数用作**上界**。同一指数题只有一个收件入口。

### 方法组与算术组的工作

| 编号 | 交付与起点 | 交给谁；成功的范围 |
| --- | --- | --- |
| P01 | 从两个算例抽出共同的双边级数尾项估计，证明上面的参数化格定理；真实 Frey 的次数、单位和 $r^{14}=q_E$ 由 F03、R01 提供。 | 供 P04、P05 与 R03。浅深、29 与 337、任意三点下界放进同一题。 |
| P02 | 在一条实际分裂坏处建立 $\xi_j$ 的主单位 Kummer 见证。由 III 的允许映射逐个构造 $1+p^*\xi_j$，核对填充槽、基点、标记，先做 $j=2$，再求通用条件。 | F06、F08 的正向实例。单个点先给其自身的赋值；在实际区域取理想或加法闭包需要 F10、F11。 |
| P03 | 在同一标记直接构造 $1+p^*u_j$，或走另一条原生路线，将 $1+p^*\xi_j$、$1+p^*\xi_{j-1}$ 放进同一可相减的标签。后一条的坐标为 $(\xi_j-\xi_{j-1})/(1+p^*\xi_{j-1})$，赋值为 $(j-1)v(r)$。 | $j=2$ 时可供应一次幂。两种构造在 JA-0017 有不同代数式，分别记录实得成员，归到同一收件点。 |
| P04 | 在深层族寻找逃出底域整系数幂级数的真实允许操作。先对 $W/pW$ 找线性无关方向，再给高阶商中的初等因子及其他张量槽的实现。 | R03 给出的门槛决定需要几个方向。只证模 $p$ 非零尚不能确定全部高阶指数。 |
| P05 | 从实际地区 $C$ 构造有限商上的给定测试。若 $L_0\subseteq C$ 且 $C$ 为加法子群，确定 $H=(C\cap W)/L_0$，由 JA-0044 得 $\#H^\perp=[W:C\cap W]$。一般可测区域改证 $\rho=\mu(C\cap W)/\mu(W)>0$ 且估 $-\log\rho$。 | P06、P12。有限群正交性已证；待证部分是实际像的指数或有符号的质量下界。 |
| P06 | 用固定加法特征、迹配对和自对偶 Haar 测度，把上述指示函数实现为给定的 Schwartz–Bruhat 测试。逐项检验 Heisenberg 平移、Weil Fourier 变换的稳定子和标记，并换回 $\mu(\mathcal O_E)=1$。 | P07 与 E06 可共用系数投影。若个别字符检测不到，交 R08 作零化子证书。[Weil 变换与 Θ 不变性][weil] |
| P07 | 对 P06 **指定**的测试证明 sharp 条件，包含支撑、质量、矩阵系数和秩范围。用 Rallis 混合内积或极化时，对同一尺度估计相关项和误差。 | P11 用于真包络体积比较。存在某个非零提升或正平方范数，单独给不出这个集合的占比。[Sharp 条件与有限质量][sharp] · [doubling 公式][doubling] |
| P08 | 尝试把 Tate 参数的首项实现为带标记的模单位。在完整 level 坐标取 Siegel 函数 $g_{(j/\ell,0)}$ 对 $g_{(0,1/\ell)}$ 的比值再取 $12\ell$ 次幂 $G_j$。对 $1\le j\le m,p\ne\ell$ 从 $B_2(x)=x^2-x+1/6$ 的 $q$ 次数求 $v_p(G_{2j}/G_j^4)=12j\,v_p(q)$，核对剩余单位非零。 | P09 尝试全局乘积。还须证明这个模单位在指定非 CM Frey 曲线的 ATS 标记上有实际收件映射；Levent 的 CM 好约化定理本身有 CM 假设。[CM 工程及文献][cm] |
| P09 | 跟踪 P08 在换基、Galois、取范数时每个标签的轨道权。全体 $(\mathbb F_\ell)^2\setminus\{0\}$ 上 $\sum B_2(a_1/\ell)=0$。寻找仍保留所需主项且使其他处费用可付的权，或用该等式找出必消的轨道。 | P11、R08。交付一条带权乘积及完整除子，才有全局算术含义。 |
| P10 | 比较 $\bigotimes\mathcal O_{E_i}$ 与 $\mathcal O_{\otimes E_i}$。例如同一个驯、全分歧、纯根且含 $\mu_e$ 的循环域取 $s$ 槽，判别式给归一化换序费 $(s-1)(e-1)\log p/(2e)$。用迹对偶检验真实域塔中的不同理想与取整。 | P11、R06。在此固定 $e,s$ 的模型费用与 $t$ 无关；野分歧处留本身的不同指数。[迹与不同理想][trace] · [迁移版整张量审计][order] |
| P11 | 借用短整向量、像的指数及 Gram 行列式的组合。构造带实嵌入度量的同一有理或数域格；短向量族给 Hadamard 上界，可用的逐处分母和辅助扭曲给乘积公式下界。核对与 $R$ 的等式或有方向和费用的比较。 | P16。分别交付可用向量的秩、分母和实际行列式。Levent 原定理的特定自守数据不能直接换名为 ATS 数据。[短向量与指数][short] · [行列式下界][twisted] |
| P12 | 全局拼接检验。在固定标签族上证明乘积子集被实际全局区域包含，或证明其条件密度的乘积下界。按 F12 的次数计算遗漏处、根基支持和 $\delta$。 | P16、R10。边缘密度全满也可能只有对角支撑，须给联合估计。 |
| P13 | 用 Frey 的 $\Delta,c_4,j$ 把奇处、2 处和无穷处填进同张预算表。令 $v_2(abc)=t_2$，则 $v_2(j)=8-2t_2$，各奇坏处 $-v_p(j)=2v_p(abc)$。把有限 $j$ 极点的总量记作 $L_{\rm all}=2\log(abc)-\min(2t_2,8)\log2$，精确恒等式为 $6H=L_{\rm all}+\log j+(4+\min(2t_2,8))\log2$。 | P15、P16。若只收奇坏处，须额外支付 $2t_2\log2$ 及 $\log j$ 对应项；实际 $Q$ 的选处还须 F12。 |
| P14 | 按判别式重数区分处。固定 $M$ 时直接复用 JA-0055。新的局部 Szpiro 里程碑选一个独立定义的曲线族，估 $\sum_{p\in S,\,v_p(abc)>M}v_p(abc)\log p$；右端按整族的导子或全部坏处根基付，报告能超出有界重数的无穷子族。 | P16 的有限处输入。把重数上界本身写成前提只会回到 JA-0055。 |
| P15 | 辅助素数和遗漏处。固定 $\ell$ 时给出 $p=\ell$、$\ell\mid v_p(q)$、不分裂及坏初始数据各自的补项。在 $\ell$ 可变的路线用 E01–E05 算窗口、模数与依赖的数域，证明选择代价。 | P16、P17。逐三元组选一个有效 $\ell$，若无统一有效常数，不能替 JA-0061 中的每个 $\ell$。 |
| P16 | 先在 P14 的真子族证明式 (1)。分别汇总取整、different、标记运输、指数、无穷处和遗漏处。固定 $\ell$ 对高重数族写出可证 $B$，给出哪个余项决定它。 | 通往局部 Szpiro、受限 Frey 高度；交 R12 检查根基预算。 |
| P17 | 将族划分到全部互素三元组。对 $D^2\ge c$ 已有粗界，对 $D^2<c$ 及两大平方因子族沿附录的既有输入做交接；子族上的不同上界须统一指数和加法常数，例外族须有独立处理。 | 固定指数时直接回原 JA-0059 或 JA-0066；所有 $\varepsilon$ 时回 JA-0065。只完成某个高质量分支应标出剩余分支。 |
| P18 | 文献对标和里程碑。为各实际族同时写出 Stewart–Yu 对全部三元组、Pasten 对特定素因子条件、Cuevas Barrientos–Pasten 对一参数整系数椭圆曲面定理的适用条件，比较 $h,\log\lvert\Delta_{\min}\rvert,h_F,N,D$，列出常数依赖。若拟证 $\log c\ll D^\alpha,\ \alpha<1/3$，先在已知补集外圈出未解估计，成功后标为幂次改善。 | 区分已知界的移植、对真正无界族的增强、全体的次指数改善与 JA-0059 所需 $\log c\ll\log D$。作为审查与对照，不另设积分题。[Stewart–Yu][sy] · [Pasten，定理 1.4][pasten] · [Cuevas Barrientos–Pasten，定理 1.1][cp] |

### 全实域 ERH 中可接入 ATS 的方法

`lean/Migrated/erh-totally-real` 固定于 `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`。`LiteratureERH.totallyReal_normTwist` 覆盖全实数域上的范数拉回 Dirichlet 角色。`totallyReal_uniformSign` 覆盖全实数域上在各实处同为偶或同为奇的有限阶窄射线类特征。`cm_normTwist` 与 `centralConj_normTwist` 分别覆盖 CM 数域和具有逐嵌入相容复共轭的数域，两者均使用范数拉回。取平凡角色给出相应去极点 Dedekind ζ 的入口。这里的 `entireRayHeckeL` 在主特征处乘以 $s-1$ 去极点。上述 $\Re s>1/2$ 入口依赖在 Lean 中声明为外部公理的平均 Colmez 定理、奇素数强 Brumer–Stark 定理及二进 Brumer–Stark 单位定理。 [ERH 公开入口][erh-entry] · [三条外部声明与文献版本][erh-external] · [上游固定提交][erh-upstream]

素数选择与射线类工具沿另一条证明链。`New.entireRayHeckeL_ne_zero_of_re_gt` 从锁定依赖 `DedekindZetaZeroFree` 接入 Cureton–Thorner 的 $\Re s>31/32$ 半平面定理。`New.norm_entireRayHeckeL_le_poly_uniform` 给固定基域内、一致于变动射线理想模的竖带多项式界。用这两项移动积分线到 $63/64$，可以处理任意固定的 Galois 数域 $B/\mathbb Q$。这条链不调用 `main.lean` 中的三条外部输入。 [半平面入口][erh-half-plane] · [模数一致增长界][erh-convexity] · [移动模的指数误差][erh-moving-count] · [依赖锁][erh-lock]

| 编号与任务 | 数学交付物 | 正向或红队消费者 |
| --- | --- | --- |
| **E01 固定分裂域与辅助素数窗口** | 对真实 ATS 分支的一组固定数据，给出辅助 Galois 数域 $B/\mathbb Q$、整数模 $q\ge1$ 和可支付的窗口 $[U,U+W]$。调用 `New.exists_split_prime_modEq_one_log_mem_explicit`，其前提为 $1\le U$、$C_B(1+\log(qU))^2\le W\le U$，输出一个在 $B$ 完全分裂且 $P\equiv1\pmod q$ 的有理素数 $P$。写出 $B$ 如何由固定数据构造、哪个局部表示消费完全分裂、$\log P$ 如何进预算。 $C_B$ 固定在 $B$ 之后。 [固定基域窗口][erh-fixed-window] | 正向给辅助分裂处供应坐标、单位根、CRT 或测试的无分歧位置。红队可检验将整个随三元组变动的挠点域代入后，$C_B$ 和窗口条件是否仍统一。对要求非平凡惯性或 Frobenius 的分支另给群论输入。 |
| **E02 移动模的分裂素点与射线类密度** | 固定 Galois 基域 $B$，给每个 Frey 三元组构造非零射线理想模 $\mathfrak m$ 和整数模 $M\ge1$。令 $d_B=[B:\mathbb Q]$、$\rho=$ `New.rayCycDensity`。从正平凡角色对和射线类数界推出 $\rho^{-1}\le C_B\,\mathrm N\mathfrak m\,\varphi(M)$。对 $L=\log(\mathrm N\mathfrak m\,M)$ 取 $V=2000L+C'_B$，选 $C'_B$ 使 $V\ge V_0(B)$ 及 $d_B\rho^{-1}(1+V+L)\le e^{V/1000}$。调用 `New.exists_t14_rayField_split_prime_in_window` 得 $\log P\in[V,V+1/4]$、$P$ 完全分裂、$P\equiv1\bmod M$，以及 $P$ 上方一个处的平凡窄射线类。 [射线类数界][erh-ray-card] · [密度的定义][erh-density] · [窄窗定理][erh-moving-window] | 若 $L\le A_\ell\log\operatorname{rad}(2abc)+K_\ell$，便有可向根基收费的 $\log P$。把满足该式的模指数逐处交给正向预算。红队可将深度正比于 $v_p(q_p)$ 的模代入，检查这一构造是否产生 Tate 重数级费用。 |
| **E03 指定射线类生成元的无穷处费用** | 用 `New.exists_generator_of_rayIdealClass_eq_one` 由 E02 的素理想 $v$ 取得 $\alpha\in\mathcal O_B$，满足 $(\alpha)=v$、$\alpha-1\in\mathfrak m$ 和所有实嵌入为正，因此 $\lvert\mathrm N_{B/\mathbb Q}\alpha\rvert=P$。对各嵌入的对数以 $\log P/d_B$ 为中心，利用 $\mathfrak m$ 的全正射线单位格选择代表。交付形如 $h(\alpha)\le\log P/d_B+C(B,\mathfrak m)$ 的估计，并对实际变动模证明所需的 $C(B,\mathfrak m)$ 界或出示反例。固定模可用单位格的一个基本域启动。令 $I$ 为射线单位群在全正单位群中的指数。若采用一般覆盖半径界，$I$ 倍的固定单位格包含在射线单位格中，只直接给出 $C(B,\mathfrak m)=O_B(I)$。实际变动模需要更细的控制。 [射线类生成元][erh-ray-generator] | 正向把符合指定同余的生成元用于有真实范数和标记的全局见证。红队可用低单位秩的数域检验搜索所需精度是否让无穷处费用吞掉有限处增益。 |
| **E04 Galois 运输与射线类标记** | 将 `New.rayIdealClass_map_eq_one` 和 `New.forall_rayIdealClass_eq_one_of_exists` 的有理整数生成的模的实例推广成协变式 $(\mathfrak m,I)\mapsto(\sigma\mathfrak m,\sigma I)$。对 ATS 选定的模，列出稳定子和每个标签对应的共轭模。证明在相同局部嵌入下传输生成元、剩余同余和测试指示函数时保持相应权重。 [Galois 运输入口][erh-ray-transport] | 正向为同一有理素数上各合法标签供应见证。红队可以逐个检验未被稳定子覆盖的处和误用任意共轭模后损失的标记。 |
| **E05 定向同余素数与完整字符筛** | 对固定 $B$ 定义从与 $\mathfrak m M$ 互素的理想群到 $G=\mathrm{Cl}_{\mathfrak m}^{+}(B)\times(\mathbb Z/M)^\times$ 的射线类及理想范数的组合映射，记像为 $J$。将 `New.rayCycChar` 的平凡类筛推广到指定 $g\in G$。通过字符正交性证明主项密度为 $\mathbf1_{g\in J}/\lvert J\rvert$，对 $g\in J$ 的计数验证相同误差级 $C_B X^{63/64}(1+L)+\sqrt{2X}\log(2X)+\log\lvert\mathrm{disc}\,B\rvert$。由兼容指定类输出真实素理想 $v$。若该射线类非平凡，选其逆类的整代表 $I$，对 $vI$ 使用 E03，并计入 $\log\mathrm N I$。 [角色乘积与密度][erh-density] · [原计数的误差][erh-moving-count] | 正向把选择从平凡类扩到一个受 ATS 运算约束的兼容类。红队可交付 $g\notin J$ 的相容性障碍。E02 的结果只涉及平凡类，推广证明和 ATS 的 $g$ 均需构造。 |
| **E06 整系数角色投影与 Haar 换算** | 把 Θ 商的实际形式幂级数及 tame 平移写成 `New.Raynaud.characterProjection` 的特征坐标。用 `coeff_characterProjection` 保留目标特征的系数。若要用 `characterProjection_multiplier_normalForm`，给出乘法商的 $U=D^p+pH$、半径整除 $p\mid s^{p-1}$、$p\nmid\lvert\Gamma\rvert$、$\nu^p=\nu$ 和关键指标集合的半径界。在迹配对及标准加法特征下另证 $\mathcal O_E^\perp=\mathfrak D^{-1}_{E/\mathbb Q_p}$。以 $\mu_{\rm sd}$ 表自对偶测度、$d$ 为不同理想指数、$f$ 为剩余次数，则 $\mu_{\rm sd}(\mathcal O_E)=p^{-fd/2}$，据此换成 ATS 的单位球质量 $1$。张量分裂时对各分量取乘积。 [系数投影与整性正规形][erh-character-projection] · [自对偶输入示例][erh-theta-invariance] | 正向取得指定剩余方向的非零系数或整性上界，送到已有零化子计数。红队检验实际操作是否跨出底域整阶，及投影的分母、角色和 different 是否已经计入体积。 |
| **E07 带标记的 θ 线与全局范数** | 在一条实际 Tate/Frey 分支上构造可比较的带标记 θ 线。参照 `PhysicalCMFibre.IntegralModel.markedThetaPowers` 和 `physicalIntegralModel_thetaStage_markedPowersVacuum`，先证明同一截面在两种坐标读法下只差一明确标量。若使用 `ProjectivePolarizationGraph.existsUnique_vacuumScalar`，交付比较图与完整线丛同构。分别计算该标量在有限处的阶及无穷处对数，以同一体积模型的 $U+\delta$ 为消费者。 [带标记幂及精确比较][erh-marked-powers] · [图线的标量唯一性][erh-vacuum-scalar] | 正向取得可用乘积公式的全局代数量和换标代价。红队检查截面的被迫标量是否抵消原有的线性改善，或者两种坐标图的比较根本跨出了冻结的 θ 容器。源码定理作用在选定的 CM 阿贝尔簇及其模型，Frey/Tate 实例是本任务的数学证明。 |
| **E08 对实际挠点域验证 ERH 适用性** | 对每个拟用 $1/2$ 半平面界的项，给出数域的全实、CM 或逐嵌入复共轭证明，写出角色的范数拉回或一致实符号证书，并核验三条文献输入在 Lean 的依赖。已有 $\mathrm{SL}_2(\mathbb F_\ell)$ 的真实 Frey 分支可做一条红队检验。奇 $\ell$ 时复共轭在 $E[\ell]$ 上特征值为 $1,-1$，而 $\mathrm{SL}_2(\mathbb F_\ell)$ 在 $\mathrm{GL}_2(\mathbb F_\ell)$ 的中心化子为标量，因此 $K=\mathbb Q(E[\ell])$ 上的复共轭不在 Galois 群中心。任何含这个 Galois 子域的候选域均无法供应上述逐嵌入共轭条件。固定基域素数计数仍可调用 E01–E05。 [复共轭的 Lean 前提][erh-entry] · [相容复共轭的归约][erh-central] | 正向锁定可用的谱输入和可分离出的固定底域。红队将缺少域或角色前提的每项，退回到 $31/32$ 半平面工具或要求另建实际 Artin/Hecke 输入。 |

E02 的预算从 $d_B\rho^{-1}(1+V+L)\le d_B C_B e^L(1+V+L)$ 起算。取所述 $V$ 后，把两边同时除以 $e^L$，所需的是 $d_B C_B(1+2001L+C'_B)\le e^{L+C'_B/1000}$。由于 $L\ge0$ 且 $Le^{-L}\le1/e$，可选一个只依赖 $B$ 的 $C'_B$。因此若 $\log(\mathrm N\mathfrak m\,M)$ 随深 Tate 重数线性增长，本方法的现成上界也会继承此项。E01、E02 选出的 $P$ 可作辅助分裂处。若还要让 $P$ 充当 Joshi 的 $\ell$，须验证同一个素数的 Tate 重数、挠点像和曲线族量词。E06 可以先算局部测试的最小精度，E02 随后给它定价，E03 和 E07 各自给无穷端与 Θ 标量的代价。一旦这些步骤得到统一误差，仍须代入同一包络上的 JA-0060 四条不等式。 [JA-0060 冻结声明][erh-abc-transfer]

[erh-upstream]: https://github.com/AxiomMath/erh-totally-real/tree/c578e9b1b80b7d649bde82eb8f0ff02d176ae301
[erh-entry]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/main.lean#L35
[erh-external]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/external.lean#L23
[erh-lock]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lake-manifest.json#L18
[erh-half-plane]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/Lib/Analytic/HeckeHalfPlane.lean#L493
[erh-convexity]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/Zeros/HeckeConvexity.lean#L2125
[erh-fixed-window]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/Zeros/SplitPrimeWindows.lean#L876
[erh-density]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/Zeros/SplitPrimeWindows.lean#L2380
[erh-ray-card]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/Zeros/HeckeConvexity.lean#L679
[erh-moving-count]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/Zeros/SplitPrimeWindows.lean#L2790
[erh-moving-window]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/Zeros/SplitPrimeWindows.lean#L3212
[erh-ray-generator]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/Zeros/RayClassGenerators.lean#L40
[erh-ray-transport]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/Zeros/RayClassGenerators.lean#L86
[erh-character-projection]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/Lib/CM/Integrality/ThetaMultiplierLog.lean#L248
[erh-theta-invariance]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/Lib/Weil/MixedModel/ThetaInvariance.lean#L32
[erh-marked-powers]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/PhysicalMarkedThetaPowers.lean#L17
[erh-vacuum-scalar]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Derivatives/Vacuum/TraceOneThetaLine.lean#L539
[erh-central]: https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/OneSidedBound.lean#L1778
[erh-abc-transfer]: https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-frey-hull-transfer

## 五　主题三　红队尝试证明 ATS 方法的体积障碍

先冻结一类方法，再找保留该类**全部前提**的反例。每份可复用的反证应附上具体输入、该输入上每条前提的证据，以及被违反的不等式。族外曲线、单点迹为零、某次测试失败都可以定位障碍；要否定对所有选择的预算，还需式 (2) 的量词。

| 编号 | 负命题或可证伪的中间假设 | 检验与反馈 |
| --- | --- | --- |
| R01 | 337 深族确实进入待审方法的定义域。把曲线的模域、$L,L'$、$ell=7$、Tate 标记、剩余域、全局假设及不同初始数据下的可选处逐项实例化。 | 复用 F01–F03 和模 43 点数。若只能在单个坏处构造，则公开写出“局部模型”及未满足的全局条件。 |
| R02 | 固定奇 $p$，在 $a=p^n,b=1$ 上 $v_p(\Delta_{\min})=2n$，$p$ 向 $\log D$ 只缴一次 $\log p$。查清各允许域和标记是否都包含这一处。 | 反驳无重数假设的逐处 $v_p(\Delta)\log p\le C\log p$。其余 $p^n+1$ 的素因子要进 R11。 |
| R03 | 对 P01 的同一个 $W/L_0$ 求 Smith 因子、任意见证数的上下阈值。$e=14$ 时任意 $k\le14$ 个生成元留下指数至少 $p^{3t(14-k)+\max(3-k,0)}$；把 $k$ 个生成元取在最长的循环因子上能达界。 | $k\le9$ 时至少缺 $15t$ 层的对数指数，超过 $j=2$ 的线性预算 $14t+1$（$t>1$）。若有十个在 $W/pW$ 独立的真实见证，每个方向至少贡献 $3t$ 层，剩余指数至多 $p^{12t+3}$，$t\ge1$ 已够该单槽预算。供 P04 设计逃逸。 |
| R04 | 审查 Kummer 有限精度。若 $p$ 奇、$e<p-1$，对 $x,y\in\mathcal O_E$，证明主单位在 $E^\times/(E^\times)^{p^k}$ 同类当且仅当 $x-y\in p^{k-1}\mathfrak m_E$。用 log/exp 在 $\mathfrak m_E$ 的等距性并控制根所属的主单位群。 | $p=29,e=14$ 时要判 $\bmod r^4$ 的成员，最小充分统一层为 $k=4t+2$，前一层可取差为 $\pi^{56t+1}$。指出何种有限抽样会误判成员，同时给 P05 最小可用精度。 |
| R05 | 对 $r=p^t\alpha\pi$ 冻结允许的系数和运算。每个 $F\in X\mathbb Z_p[[X]]$ 的 $F(r)$ 模 $r^4$ 在 P01 的三点格；在 $\mu_e\subset\mathbb Q_p$ 的纯根模型，驯惯性共轭也保留它。逐个审查 F08 中每项是否保留这个整阶，尝试构造第一个越界的真实值。 | 有具体越界成员就交 P04。只有对所有实际运算的封闭性证明才可把有限模型的上界用于真实允许像。 |
| R06 | 比较普通对数与缩放对数、张量平衡后的标量、闭凸生成与逐分量理想饱和。在次数一处和五进两处重放已验收的反例。 | 若允许乘任意 $\mathcal O_E$ 系数，$\tau(r)/r$ 是单位，$\tau(r)\mathcal O_E=W$，深层指数立即消失；此时检查同一个上界能否对扩大后的包络成立。 |
| R07 | 在真实共标记 Kummer 区域寻找不同槽或不同处的相关性。先于 $G\times G$ 检验对角群，边缘全满而占积群的比例仅 $1/\#G$，再证明真实映射是否强制类似关系。 | 抽象对角只是 P12 的检验例。要排除全局乘积下界必须在实际汇集映射和相同权重上重建关系。 |
| R08 | 以 JA-0044 把一个确在实际群上恒等的非平凡字符，升级为全族的独立零化子。对子群外可测区域，用显式漏掉的陪集能给出的**上**密度另算。检查 Heisenberg 平移或模单位的整轨道是否消去所需主项。 | 产出 $\#H^\perp$ 的下界或密度的上界。对 $C\supseteq C_3$ 只知道 $C_3$ 小，不推出 $C$ 小。 |
| R09 | 在 $p=337,\ell=7,j=2,q=p^{42N+30}$ 的指定三槽模型，复用 JA-0032。含一次幂整理想时的下界为 $-(3N+3)\log p$，旧逐元组上界为 $-(12N+5)\log p$，相差 $(9N+2)\log p$。线性格对同一旧上界的差为 $(6N+5/7)\log p$。 | 这是两个明确容器比较的压力测试。对真实 Frey 的 $q$ 须验证主单位改变与标记运输，证明下、上界确实同容器；对总和须继续 R10、R11。[固定处已验收命题][stress] |
| R10 | 从局部上界传到全局时下界真正坏的标签所占的次数权。若其他纤维能填满差额，算出它们的最大贡献；单个负项乘很小的权不足以排除总平均。 | 给 R12 一个同样归一、同样支撑的**全局**下界缺额证书，也可能给 P12 提供可用补偿。 |
| R11 | 对 R01 的三元组同时估 $p$ 以外的所有有限处、$p\mid a+1$ 的新素因子、无穷处、选辅助素数的费用与可能节省的量。检查 $T_\ell-B\log D$，而非 $T_\ell-B\log p$。 | 给出带符号的全局不等式。若 $\log\operatorname{rad}(a+1)$ 与 $n\log p$ 同阶，单处线性缺口与全局弱 abc 完全可以相容。 |
| R12 | 在一条指定方法、一个固定 $\ell$ 和指定 $B$ 上，尝试式 (2)。以真实同标记的最佳可用下界、上界及联合误差的下限量化失败幅度。 | 依失效范围区分“原逐元组上界失败”“该方法达不到 $15/8$”“任何固定 $B$ 都失败”。前两级各自能指导 P11 或 P16。 |
| R13 | 辅助域、$\ell$、代表或见证由正向方优化时，证明 R12 的反例对所有允许选项仍成立。若可更换辅助素数消除该处，给出明确的选择及代价。 | 供 P15、E08。一个固定 $\ell$ 的压力测试无法自行升级为对全部自适应方案的否定。 |
| R14 | 研究更强的“信息不足”。冻结方法可读取的局部对象、归一化、允许闭包和全局操作。寻求两族满足这些公理而在所有可读数据上不可区分、对所求体积预算却产生无界差的实例。再决定是否两族都来自实际 Frey/ATS。 | 若只有公理模型，则结论是由这套公理无法推出界。若能实现全部几何和全局条件，才可讨论实际 ATS 方法的不可行性。 |

在 $j=2$ 的三个指定见证模型，加入所有底域整系数解析见证仍留下同样的缺额，而分量理想饱和可能把它全部填回。故 P04 和 R05 可以面对同一张题面同时推进。一方提交超出该阶的实际元素，另一方提交“论文列出的所有允许映射都保阶”的证明；这两份交付不能在完全相同的假设下同时成立。固定深度算例用于发现差异，最终结论覆盖全部 $t$。[公开局部审计][audit-jets] · [已证零化子][annihilator]

## 六　按《拆解的尽头》复审后的派工

本次复核采用 Anthropic Claude、陈文戈合著的《拆解的尽头——哥德巴赫研究台剩余开放任务的审计与改进建议》（2026-11-25，第 2.4、4.1–4.3 节及附录 B）。① JA-0061 和平方全族在已有归约下与完整 abc 等强。② $H$ 与 $h$ 只差有界量，乘 2、取对数、改差值、补 $a\ge0$ 均不提供新估计。③ 第三个主单位之商的括号和根基平方的位置会直接改变命题。④ 给体积下界选择一个区域、给上界另选一个区域，会令纸上的充分归约失效。⑤ 深度零、空坏处集或一条有限族容易满足，却不能验证对真实深族和所有输入的常数。工作区原稿为 `research/checkpoint/拆解的尽头-哥德巴赫研究台剩余开放任务的审计与改进建议.pdf`。

### 合并、停领与保留的收件点

- **新工作按实际交付合并。** F01–F16、P01–P18、E01–E08、R01–R14 是研究步骤和消费者索引。下表把共用定义、数据、测试及证明并入同一份交付。不同 $p,e,t$ 取值、等价重写、一个不等式的四种排版均不单独计题。开放核心只收点名挑战或障碍报告。已知库的形式化可以在迁移工程内独立验收。跨模块的 ATS、GRH、ERH 源码与平台允许导入的社区定理须分别核对。[受信模块索引][verified]
- **旧题逐条分诊。** 取样的四个原始母题保留为显式挑战。80 个旧拆题中，保留下面八个作为有具体算术对象或清晰逻辑作用的点名入口，其余 **72 条停止新领取**。既有冻结声明、验收记录、旧租约、归约边和组合证书各有独立用途。归并是把后续主动研究集中到保留的命题；若某条原组合仍需要已停领的旧 ID，要另给该 ID 的核验转换或沿保留的另一条完整组合提交。附录每行标明本轮策略，原哈希可用于对照。
- **八个点名入口。** 平方全族 `c2d73…` 与其中剩余的非平方自由分支 `53a97…` 复用已验收平方提升与补集。双大平方因子 `d0bff…` 与其单加数 $a=1$ 分支 `1ee90…` 是 P13、P17 可作不同检验的算术族。有序高质量弱 abc `f8216…` 是保留的弱估计收件点。$a=1$ 的指数 2 `1c13c…`、无常数的相邻整数检验 `87890…` 和全体固定指数 3 `a3cd0…` 各有更强或不同的量词。无常数题尤其适合直接找反例。现有两条在途题均在这八条内。八题均属挑战，不能以领到一题作为有望在一轮租约内证完的依据。
- **可直接着手的正面题。** 对同一真实 Θ 解析族，同时求实际三点的精确指数和任意三点的深度下界，见 P01。它将公开审计附录的浅层计算和深族单层缺额放在一个普遍陈述中。其下游是 P05 的密度误差或 R05 的排除机制。JA-0044 的字符恒等式、Smith 算术和实际三点格在该题内组合。其余阶段尚缺可信输入或明确更强的同对象文献对标，目前作为源码研究工作包。

| 原母题 | 旧生成题 | 关闭新领取 | 限按 ID 挑战 |
| --- | ---: | ---: | ---: |
| 完整 abc，JA-0065 | 36 | 33 | 3 |
| 固定 $\ell=7$，JA-0066 | 14 | 12 | 2 |
| 逐个 $\ell$，JA-0061 | 6 | 6 | 0 |
| 固定指数弱 abc，JA-0059 | 24 | 21 | 3 |
| **合计** | **80** | **72** | **8** |

**隔离验收。** 将生产站的 80 条原声明载入临时 SQLite，逐题读取任务详情，核对了 72 条的 `claims_closed`、8 条的 `challenge_only`、全部声明哈希和提交路径。点名、自动派题、候选列表和已有租约的重放、续租、提交与核验均有回归测试。生产目录在 16:47 的回读仍为 198 题、114 题通过；84 条待证记录均未置 `claims_closed`，其中 4 条原题已置 `challenge_only`。上线后可在任务详情核对这两个字段，在领取列表核对可领 ID，在健康接口分别核对服务修订和目录修订。[领取规则源码][claim-code] · [回归测试][claim-tests] · [待证任务第二页][open-page-2] · [线上版本][health]

**新增题面。** `L-joshi-abc-deep-theta-witness-index` 归入 `03-local-generation`，对应模块 `Conjectures.JoshiAbc.DeepThetaWitnessIndex`，声明 SHA-256 为 `5e8b4bd6e22d306048a10483cb29d99112cac8a081cac45463c67d4cf55af786`。它给 JA-0066 增加一条探索输入。目录生成、v1 Schema 和隔离站并行领取已验证。该声明的 Lean 类型检查及提交者的正式证明核验均待完成。[双语题面与完整声明][new-task] · [父题][fixed-seven]

### 实际派发单元

| 交付包 | 含哪些步骤 | 验收件与首轮并行方式 |
| --- | --- | --- |
| 原纤维和算术种子 | F01–F03、R01 | 一个真实初始数据构造及其局部标记。代数几何、337 局部曲线、模 7 全局像分别可先做，最后用同一曲线组装。 |
| 实际允许像和普通对数 | F04–F08、P02、P03、R04、R05 | 对 III 的操作列表给出各自的合法性、成员构造及穷尽性；同标记正向、红队和精度计算独立工作。 |
| 同一张量区域及测度 | F09–F13、P10、P12、R06、R07、R10 | 一份含次数、归一、包含方向、局部到全局测度的比较定理。整数序、可测性、处纤维可分工。 |
| 深层真实 Θ 格 | P01、P04、P05、R03、R08 的局部部分 | 一个参数化定理。可同时检查双边级数、Smith 因子、真实成员和超出底域系数的见证，各组回同一题。 |
| 自守检测与行列式 | P06–P11、E06–E07 的共用部分 | 给固定指标函数构造允许的提升或行列式证书。分工验证测试、质量、模单位除子、同格高度及误差。 |
| 辅助素数与数域 | P15、E01–E05、E08、R13 | 在固定或定量变化的基域给出可支付的素数和生成元。分别交付字符相容、类数/模数、单位格和挠域分类。 |
| Frey 算术与全局预算 | F14、F15、P13、P14、P16、P17、R02、R09、R11、R12 | 一张可供双方核算的全局账表和它适用的曲线族。2 处、无穷处、高重数处、其他处可同时开工。 |
| 文献、适用范围和方法的反例 | F16、P18、R14 | 一份定理类型和失败范围对照。候选反例须有非空实际数据、每条假设、被违反的界和幸存的替代路线。 |

并发量大时，可让不同团队在同一收件点独立攻证明和反例。例如在「深层真实 Θ 格」同时做双边级数余项、整格指数、任意三点的字符数界和 $337$ 进实际标记。前三项可先从冻结声明开工，第四项的结果交给「实际允许像和普通对数」。核验同一算例时保留 $q_E$ 的单位部分及所选标记，分别报出已证包含的方向。其余组按表中输入接手，从而能复用同一批算术数据。

**交付口径。** 每个代理报出实际源码路径、所用声明、变量的量词和局部归一；正向交一个可调用结论或能复核的部分估计，红队交保留全部前提的反例或一个尚未证明的穷尽性条件。用同一 $t=0$ 和 $t>0$ 例回放、逐步去掉自由选择的标记、检查 $\ell$ 的依赖、把 $R$ 两端的类型对齐。归约只要仍缺这些输入，就登记为条件归约。现阶段尚未得到无条件弱 abc、完整 abc，也未排除所有 ATS 方法。走到哪一步由真实成员、同一包络的比较和全局误差决定。

## 附录　平台待证的 84 条冻结命题

取样时间为北京时间 2026 年 11 月 30 日 16:03:06。发布清单修订为 **bb71bad7ad722e203a0392618e228a83c4c90a80**。84 条均未通过，均可按当时平台规则领取。4 条母题仅接受按 ID 挑战，80 条自动拆题支持常规领取。表中哈希为冻结 Lean 声明原始 UTF-8 字节 SHA-256 的前 12 位。在途标记取自同次分配表。末列记录第六节审计决定；实际生效时间可用任务详情和站点版本核实。点击 ID 可读取线上完整声明。[待证清单][tasks] · [公布指纹][status]

本附录记 $c=a+b$、$R=\operatorname{rad}(abc)$、$R'=\operatorname{rad}(a)\operatorname{rad}(b)\operatorname{rad}(c)$、$h=\log c$、$H=\tfrac12\log(16(a^2+ab+b^2))$、$B_\ell=1+4\ell/((\ell-3)(\ell+1))$。有序三元组取 $0<a<b$。“大和”指有一个统一自然数阈值 $N$，只要求 $c\ge N$。除另有说明，涉及 $a,b$ 的范围都取正整数且互素。表中的上界常数对整行所列范围统一。


### 完整 abc · JA-0065

平台已验证平方提升的组合。其已证输入把任意不相等的互素正加数送到平方三元组，新的和至少为 $c^2/4$，新的根基至多为 $4cR$。若平方族有指数 $1+\eta$ 的统一界，代入并消去 $\log c$ 得一般指数 $(1+\eta)/(1-\eta)$。当 $0<\eta\le\varepsilon/(2+\varepsilon)$ 即交回母题。平方族中 $v$ 和 $v^2-u^2$ 均平方自由的一支已证。[#4053](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4053) · [cut-7ed0b9c0917aa6adbbd74ec1](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-7ed0b9c0917aa6adbbd74ec1) · [cut-a6c4b3f4cec77bc0ceea988d](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-a6c4b3f4cec77bc0ceea988d)

平方族取 $0<u<v$ 且互素，$H_s=\log(v^2)$，$R_s=\operatorname{rad}(u^2(v^2-u^2)v^2)$。奇差时 $R_o=\operatorname{rad}(uv(v-u)(v+u))$，偶差时 $R_e=\operatorname{rad}(uv((v-u)/2)((v+u)/2))$。$R_s$ 按奇偶分别等于 $R_o$ 或 $R_e$。四个因子两两互素，因此相应的乘积根基也可写成四个根基的乘积。表中的平方族 abc 界指 $H_s\le(1+\varepsilon)\log R_s+C_\varepsilon$，其中每个 $\varepsilon>0$ 都有统一常数。

| ID | 冻结结论及适用范围 | 取样时的分工与已证归约 | SHA-256 前 12 位 | 审计后的领取策略 |
| --- | --- | --- | --- | --- |
| [L-joshi-abc-endpoint](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-endpoint) | 对每个 ε>0 取一个统一 C，使所有互素正三元组满足 h≤(1+ε)log R+C。 | 母题 | 46d392814a6a | 点名挑战 |
| [cut-c2d73cbc39b95b209f6519d4](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-c2d73cbc39b95b209f6519d4) | 在原始平方三元组 (u²,v²−u²,v²) 上，对每个 ε>0 取得统一的 abc 界。 | 已证平方提升的剩余输入 | 0be857bbc9c4 | 点名挑战 |
| [cut-53a9700fed425748e86d8e29](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-53a9700fed425748e86d8e29) | 平方族中 v 与 v²−u² 至少一项含非平凡平方因子时，对每个 ε>0 取得统一的 abc 界。 | 在途，见已证无平方因子分支 | 12bb34c8d84d | 点名挑战 |
| [cut-c9a2c8a43d1f184cb8c6b8db](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-c9a2c8a43d1f184cb8c6b8db) | 在 v−u 为奇数的平方族上证明 H_s≤(1+ε)log R_o+C_ε，其中 R_o 按四个因子的根基相乘。 | 奇差分支 | 94e3cc25d33d | 停领 |
| [cut-db582fd89aac09fc03a0cc3e](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-db582fd89aac09fc03a0cc3e) | 在 v−u 为偶数的平方族上证明 H_s≤(1+ε)log R_e+C_ε，其中 R_e 对差、和各除以 2 后按四个因子的根基相乘。 | 偶差分支 | e7da035d5141 | 停领 |
| [cut-0309ca5f8596af58aa5cdb06](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-0309ca5f8596af58aa5cdb06) | 奇差族且 R_o<v² 时，证明 H_s≤(1+ε)log R_o+C_ε，其中 R_o 取四项乘积的根基。 | 奇差高质量分支 | b93c5f99c19b | 停领 |
| [cut-054b06cc5fc92c4a444b27ae](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-054b06cc5fc92c4a444b27ae) | 偶差族且 R_e<v² 时，证明 H_s≤(1+ε)log R_e+C_ε，其中 R_e 取四项乘积的根基。 | 偶差高质量分支 | 4543ec96892e | 停领 |
| [cut-c932dbb6abcfe12c2f1db8e6](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-c932dbb6abcfe12c2f1db8e6) | 对全体 a≠b 的互素正三元组证明所有 ε 的 abc 界。 | 只去掉对角 | a95ccc19d15f | 停领 |
| [cut-a957e558981f69e61a6181d7](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-a957e558981f69e61a6181d7) | 对 v≠2u 的所有平方族证明所有 ε 的 abc 界。 | 仅去掉互素对 (1,2) | 5efd40567f94 | 停领 |
| [cut-a3cd0d3baca0a0da13b5369d](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-a3cd0d3baca0a0da13b5369d) | 对全体互素正三元组，证明固定指数 3，即 h≤3log R+C。 | 固定指数挑战 | 0a0a36afb054 | 点名挑战 |
| [cut-769c835ba6fae4b61eef6424](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-769c835ba6fae4b61eef6424) | 对全体互素正三元组，证明除 ε=2 外所有正 ε 的 abc 界。 | 任取更小 ε 可补该值 | 93fb3ceec9b2 | 停领 |
| [cut-2bd856333e81c62de486ecbc](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-2bd856333e81c62de486ecbc) | 对 v≠2u 的奇差平方族证明按四个根基乘积的 abc 界。 | 仅去掉互素对 (1,2) | 7a855ca751dc | 停领 |
| [cut-deac2bcc2915eaef11b15360](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-deac2bcc2915eaef11b15360) | 对 v≠3u 的偶差平方族证明按剥离 2 后四个根基乘积的 abc 界。 | 仅去掉互素对 (1,3) | a6172e150d78 | 停领 |
| [cut-5405e30311923b578b80ddd2](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-5405e30311923b578b80ddd2) | 对 R_e<v² 且 v≠3u 的偶差平方族证明 abc 界。 | 偶差高质量分支的小变体 | fd86d794fd1c | 停领 |
| [cut-238fd016fcb38e3a6fd1c9d2](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-238fd016fcb38e3a6fd1c9d2) | 对 R_o<v² 且 v≠8u 的奇差平方族证明 abc 界。 | 仅再去掉互素对 (1,8) | c70db70d3617 | 停领 |
| [cut-0119bae110d7953e0a45dd5d](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-0119bae110d7953e0a45dd5d) | 对 v≠4u 的奇差平方族证明按四个根基乘积的 abc 界。 | 仅去掉互素对 (1,4) | e64b5bff256f | 停领 |
| [cut-6096fcb20714bbb41d968d21](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-6096fcb20714bbb41d968d21) | 对 R_o<v² 且 v≠48u 的奇差平方族证明 abc 界。 | 仅再去掉互素对 (1,48) | 930a7e2b7b03 | 停领 |
| [cut-1391c322114c0bd1710d089c](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-1391c322114c0bd1710d089c) | 对 R_e<v² 且 v≠15u 的偶差平方族证明 abc 界。 | 仅再去掉互素对 (1,15) | c9c6404c5a8d | 停领 |
| [cut-5085d0bdd92e092fc1b4ec87](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-5085d0bdd92e092fc1b4ec87) | 对所有互素正三元组用 log(a+b)（先在自然数中求和）表达全部 ε 的 abc 界。 | 与母题只差正数转型 | e2fae8105693 | 停领 |
| [cut-1774e326716af39d3417e6d4](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-1774e326716af39d3417e6d4) | 奇差高质量族中 u<v≤2u，证明每个 ε>0 下充分大 v 有 v²≤R_o^(1+ε)。 | 奇差高质量的平衡区间 | 25fc52274548 | 停领 |
| [cut-af135e86506dd48c16a24539](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-af135e86506dd48c16a24539) | 奇差高质量族中 2u<v，证明每个 ε>0 下充分大 v 有 v²≤R_o^(1+ε)。 | 奇差高质量的非平衡区间 | bafcf0bce7c7 | 停领 |
| [cut-0930aede3b89b03e617e23c0](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-0930aede3b89b03e617e23c0) | 奇差高质量平衡区间中，对充分大 v 证明 v≤R_o^((1+ε)/2)。 | 1774e 的平方根式 | 136cb19a8d8a | 停领 |
| [cut-bb5cc6955719ced50a17b454](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-bb5cc6955719ced50a17b454) | 奇差高质量非平衡区间中，对充分大 v 证明 v≤R_o^((1+ε)/2)。 | af135 的平方根式 | c8c7441292ab | 停领 |
| [cut-604568be0b93331b41141a24](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-604568be0b93331b41141a24) | 对所有互素正三元组证明 c≤R^(1+ε)exp(C_ε)。 | 母题的乘法式 | 74a740baa4d7 | 停领 |
| [cut-d36b4834f1dc79f82e95eaed](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-d36b4834f1dc79f82e95eaed) | 对 R_e<v² 的偶差平方族证明 2log v≤(1+ε)log R_e+C_ε。 | 054b0 的对数平方展开 | 42abae1df11d | 停领 |
| [cut-3d8d3d4fe15a63af0c68879d](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-3d8d3d4fe15a63af0c68879d) | 对 R_e<v² 的偶差平方族证明 2log v−(1+ε)log R_e≤C_ε。 | d36b4 的移项 | 7e615d93b986 | 停领 |
| [cut-241780a29f83aaac4260f079](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-241780a29f83aaac4260f079) | 对 R_e<v² 的偶差平方族证明 2log v−log R_e−εlog R_e≤C_ε。 | 3d8d3 的展开 | ab015b7f976b | 停领 |
| [cut-7fb11455e7f7e6876da2d0b5](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-7fb11455e7f7e6876da2d0b5) | 对 R_e<v² 的偶差平方族证明 −C_ε≤log R_e+εlog R_e−2log v。 | 24178 的符号变换 | aa73a1ee95cc | 停领 |
| [cut-aaaedde0f185e690627b803f](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-aaaedde0f185e690627b803f) | 对 R_e<v² 且 v<3u 的偶差平方族证明 abc 界。 | 偶差高质量的较平衡区间 | d64eeb7839ba | 停领 |
| [cut-7ccf0b0725b7e127ef34f6f1](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-7ccf0b0725b7e127ef34f6f1) | 对 R_e<v² 且 3u<v 的偶差平方族证明 abc 界。 | 偶差高质量的较非平衡区间 | e948c1de948a | 停领 |
| [cut-9d5994a6bc69e66dd642f887](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-9d5994a6bc69e66dd642f887) | 对 R_o<v² 且 v≠4u 的奇差平方族证明 abc 界，R_o 按四个根基相乘。 | 0119b 的高质量区 | 646dcbd4cd74 | 停领 |
| [cut-49faa55bf80534a895fb994b](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-49faa55bf80534a895fb994b) | 对所有互素正三元组证明 c/R^(1+ε)≤exp(C_ε)。 | 60456 的比值式 | 8c7e76b23540 | 停领 |
| [cut-6fe43c54f9d36ad674e6a517](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-6fe43c54f9d36ad674e6a517) | 对 R_e<v² 的偶差平方族证明 0≤log R_e+εlog R_e−2log v+C_ε。 | 7fb11 的移项 | 662c0f301ad9 | 停领 |
| [cut-beb7c34802c2546292b66485](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-beb7c34802c2546292b66485) | 对 R_e<v² 且 3u<v 的偶差平方族证明 2log v≤(1+ε)log R_e+C_ε。 | 7ccf0 的对数平方展开 | d712dd8f2b8c | 停领 |
| [cut-6e800d9b739c38560307e490](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-6e800d9b739c38560307e490) | 对 R_e<v² 且 v<3u 的偶差平方族证明 2log v≤(1+ε)log R_e+C_ε。 | aaaed 的对数平方展开 | 1113ed50b6b9 | 停领 |
| [cut-1f98015fddb575abc952c8d9](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-1f98015fddb575abc952c8d9) | 奇差高质量平衡区间中，对充分大 v 证明 log v≤((1+ε)/2)log R_o。 | 0930a 的对数式 | d9042d09773f | 停领 |
| [cut-a76d672be34e5a32d886cd7d](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-a76d672be34e5a32d886cd7d) | 奇差高质量非平衡区间中，对充分大 v 证明 log v≤((1+ε)/2)log R_o。 | bb5cc 的对数式 | d68d0ec989ca | 停领 |

### 固定辅助素数的 Frey 高度 · JA-0066

“两个大平方因子条件”指存在正整数 $t,s$ 满足 $t^2\mid c$、$c^7<t^{30}$、$s^2\mid\max(a,b)$、$\max(a,b)^7<s^{30}$。平台在一个已验证组合中把任一项缺少这种大平方因子的情形交给已证的平方因子阈值估计，把双大平方因子的情形留给表中的 cut-d0bff…。另一个有效组合用已证的 $c^8\le R^{15}$ 分支，把全称母题交给 cut-bcf38…。[#4046](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4046) · [cut-00bae0d3776db6b70100c988](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-00bae0d3776db6b70100c988) · [cut-c0f2a54726554965f17c5aa6](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-c0f2a54726554965f17c5aa6)

| ID | 冻结结论及适用范围 | 取样时的分工与已证归约 | SHA-256 前 12 位 | 审计后的领取策略 |
| --- | --- | --- | --- | --- |
| [L-joshi-abc-frey-upper-at-seven](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-frey-upper-at-seven) | 取统一 K，使所有互素正三元组满足 H≤(15/8)log R+K。 | 母题 | 2e3773e0482f | 点名挑战 |
| [cut-d0bff8fa2edbe45f9123e0ae](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-d0bff8fa2edbe45f9123e0ae) | 在两个大平方因子条件均成立的三元组上，证明 h≤(15/8)log R+C。 | 已证小平方因子分支的补集 | 09aae7c66bf8 | 点名挑战 |
| [cut-1d14596537e9f383969a3029](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-1d14596537e9f383969a3029) | 在两个大平方因子条件均成立且 R¹⁵<c⁸ 的三元组上，证明 h≤(15/8)log R+C。 | 双平方因子的高质量区 | 2ec790106f02 | 停领 |
| [cut-bcf388ee0c915ed05bfd66fb](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-bcf388ee0c915ed05bfd66fb) | 在 R¹⁵<c⁸ 的所有互素正三元组上证明 H≤(15/8)log R+K。 | 直接对接母题高质量区 | 94f03b297e4c | 停领 |
| [cut-44efd205e8e8e9f4c4744bdb](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-44efd205e8e8e9f4c4744bdb) | 对全体 a≠b 的互素正三元组，证明 H≤(15/8)log R+K。 | 只去掉对角 | cfc39538d31a | 停领 |
| [cut-1ee90a51fc18cb9f5c92b41a](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-1ee90a51fc18cb9f5c92b41a) | 对 a=1 且满足两个大平方因子条件的三元组，证明 h≤(15/8)log R+C。 | 双平方因子的单参数分支 | 06dec3a63994 | 点名挑战 |
| [cut-3abfb54d1fb93f68beb5a9e9](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-3abfb54d1fb93f68beb5a9e9) | 对 a≠1 且满足两个大平方因子条件的三元组，证明 h≤(15/8)log R+C。 | 双平方因子的另一分支 | b04d7fada811 | 停领 |
| [cut-771ba4f46a289f58e1830f29](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-771ba4f46a289f58e1830f29) | 对 c>10⁶ 且满足两个大平方因子条件的三元组，证明 h≤(15/8)log R+C。 | 只去掉有限小值 | 7c99b44dc7f2 | 停领 |
| [cut-000deb7cb0761ceb9375482d](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-000deb7cb0761ceb9375482d) | 在 771ba 的同一范围证明 h≤(15/8)log R+C，另要求所得 C>0。 | 常数可直接扩大 | 036797551d05 | 停领 |
| [cut-bb2aa50f020089d27e7b4241](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-bb2aa50f020089d27e7b4241) | 在 771ba 的同一范围证明 h≤(15/8)log R+C，结论并列 a≥0。 | a≥0 已由前提给出 | a1e171aea079 | 停领 |
| [cut-3020e22b6d90429dccad4031](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-3020e22b6d90429dccad4031) | 在 771ba 的同一范围证明 log(c/R^(15/8))≤C 且 C>0。 | 000de 的比值式 | 86c4349bc4d6 | 停领 |
| [cut-925c3f99df009e7b9562a60e](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-925c3f99df009e7b9562a60e) | 对 a=1 且满足两个大平方因子条件的三元组，证明 H≤(15/8)log R+K。 | 1ee90 的 Frey 高度式 | edc5e80f580c | 停领 |
| [cut-0db92ec14225688a6e6fe976](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-0db92ec14225688a6e6fe976) | 在 925c3 的同一范围证明 H−(15/8)log R≤K。 | 925c3 的移项 | 5a51e3f45d51 | 停领 |
| [cut-8a08f178596e1aa0b030d971](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-8a08f178596e1aa0b030d971) | 在 771ba 的同一范围证明 log((c/R^(15/8))²)≤2C 且 C>0。 | 3020e 的平方后对数式 | a884a2219627 | 停领 |
| [cut-9d07e82f5e239f6a53495893](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-9d07e82f5e239f6a53495893) | 在 771ba 的同一范围证明 log(c/R^(15/8))≤C，结论并列 a≥0。 | bb2aa 的比值式 | 1c054784bb90 | 停领 |

### 对每个辅助素数的 Frey 高度 · JA-0061

已证输入给出 $R\ge c$ 的高度比较。因此对每个素数 $\ell\ge7$，在 $R<c$ 的范围取得 $H\le B_\ell\log R+K_\ell$ 即可补齐母题。预算和常数可依赖 $\ell$，对该 $\ell$ 下各三元组须统一。[cut-ca0c9b497fb8eaec1cd690b9](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-ca0c9b497fb8eaec1cd690b9)

| ID | 冻结结论及适用范围 | 取样时的分工与已证归约 | SHA-256 前 12 位 | 审计后的领取策略 |
| --- | --- | --- | --- | --- |
| [L-joshi-abc-uniform-frey-upper](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-uniform-frey-upper) | 对每个辅助素数 ℓ≥7 取 K_ℓ，使所有互素正三元组满足 H≤B_ℓlog R+K_ℓ。 | 母题 | 5c595dc52483 | 点名挑战 |
| [cut-e4833dd4f76f721db80c361a](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-e4833dd4f76f721db80c361a) | 对每个辅助素数 ℓ≥7，在 R<c 的互素正三元组上取得统一 Frey 高度界。 | 直接对接母题高质量区 | cc69d1d71367 | 停领 |
| [cut-330c171852d4fd872d856d81](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-330c171852d4fd872d856d81) | 对每个辅助素数 ℓ≥7，在 a≠b 的互素正三元组上取得统一 Frey 高度界。 | 只去掉对角 | 75f6ea061701 | 停领 |
| [cut-8789e3aa32a1551f7735bb05](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-8789e3aa32a1551f7735bb05) | 取 ℓ=7，对所有互素正三元组证明 H≤(15/8)log R+K。 | 与 JA-0066 对齐 | 37c4221ab3d6 | 停领 |
| [cut-889c9f028f662981f9fb3e94](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-889c9f028f662981f9fb3e94) | 对每个素数 ℓ≥7 且 ℓ≠7，在所有互素正三元组上取得相应 Frey 高度界。 | 其余辅助素数 | 8aa2cdb6d567 | 停领 |
| [cut-c584c0ea2218871f68e6d898](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-c584c0ea2218871f68e6d898) | 在 R<c 的互素正三元组上取得统一 Frey 高度界，辅助素数前提同时写 ℓ>6、ℓ≥7。 | e4833 的冗余前提 | 28886ccd48a0 | 停领 |
| [cut-da3d92c1ae14490e78fba400](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-da3d92c1ae14490e78fba400) | 对 ℓ>6 的辅助素数及 R<c 的互素正三元组，证明 H−B_ℓlog R≤K_ℓ。 | c584c 的移项 | f8176815fbd4 | 停领 |

### 固定指数弱 abc · JA-0059

平台已验证把剩余算术缩到 $0<a<b$、$c\ge N$、$R<c$ 的组合。小和值、对角和 $R\ge c$ 已有统一补界。继续只做 $R^2<c$ 也有已证补集 $c\le R^2$，合并取两侧指数和常数的较大值。按三项拆写根基可复用已经验证的乘积公式。[#4276](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4276) · [cut-ea99c747f79165dd77c5603d](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-ea99c747f79165dd77c5603d) · [cut-3d73bdebfbc1283aac8e6738](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-3d73bdebfbc1283aac8e6738) · [cut-b523666e3e3b1ec353be8a50](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-b523666e3e3b1ec353be8a50)

| ID | 冻结结论及适用范围 | 取样时的分工与已证归约 | SHA-256 前 12 位 | 审计后的领取策略 |
| --- | --- | --- | --- | --- |
| [L-joshi-abc-weak-abc](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-weak-abc) | 取固定 B>1 与 C，使所有互素正三元组满足 h≤B log R+C。 | 母题 | 761adb6f859c | 点名挑战 |
| [cut-f8216742adb0811e8bde7419](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-f8216742adb0811e8bde7419) | 对有序、大和且 R<c 的互素正三元组取固定 B>1、K>0，使 c≤KR^B。 | 在途，已证其余范围 | ba4e80cee158 | 点名挑战 |
| [cut-f049279414c9cb5bffb443a4](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-f049279414c9cb5bffb443a4) | 对有序、大和且 R′<c 的互素正三元组取固定 B>1、K>0，使 c≤K(R′)^B，其中 R′ 分三个根基相乘。 | f8216 的根基分解式 | c74308ba0933 | 停领 |
| [cut-e91f4e1792eeb07d827f4ddc](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-e91f4e1792eeb07d827f4ddc) | 对有序、大和的互素正三元组，在 R²<c 时取得某个固定指数的乘法界。 | 超过平方根基的区域 | 458f63562725 | 停领 |
| [cut-8fdefced32d9779a19668beb](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-8fdefced32d9779a19668beb) | 对有序、大和的互素正三元组，在 (R′)²<c 时取得某个固定指数的乘法界。 | e91f4 的根基分解式 | 9ee4857b7c4f | 停领 |
| [cut-22aca58b4b8b6f8260a2f4ca](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-22aca58b4b8b6f8260a2f4ca) | 对每个辅助素数 ℓ≥7 取得 H≤B_ℓlog R+K_ℓ，对所有互素正三元组一致。 | 同 JA-0061 的 Frey 输入 | 2e04c4710c00 | 停领 |
| [cut-340e6130845035bb6e46e7c8](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-340e6130845035bb6e46e7c8) | 在 f8216 的范围再加 c>10⁶，取得固定指数的乘法界。 | 阈值可吸收 | 1e4ddc64de64 | 停领 |
| [cut-1042cf0a17d3aa3c18a486b6](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-1042cf0a17d3aa3c18a486b6) | 对 a=1<b、大和且 R′<c 的三元组，证明 c≤K(R′)²。 | 指数 2 的单参数分支 | b0ce0f480b49 | 停领 |
| [cut-c9781d1809f860fa769772cb](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-c9781d1809f860fa769772cb) | 对 1<a<b、大和且 R′<c 的互素三元组，证明 c≤K(R′)²。 | 指数 2 的双参数分支 | 7235e0838b12 | 停领 |
| [cut-1c13cb89bb71afebf7e2d448](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-1c13cb89bb71afebf7e2d448) | 对所有 b>0，在 a=1 族上证明 log(1+b)≤2log R+C。 | 指数 2 的单参数分支 | 7b97fce1ca45 | 点名挑战 |
| [cut-875718dd8472cab4909da73e](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-875718dd8472cab4909da73e) | 对所有 a≠1 的互素正三元组，证明 h≤2log R+C。 | 指数 2 的另一分支 | 4d76352733ab | 停领 |
| [cut-7809182994e9993747444a37](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-7809182994e9993747444a37) | 在 f0492 的范围再加 c>10⁶，取得固定指数的乘法界。 | 阈值可吸收 | a8612c0b1500 | 停领 |
| [cut-1a4c18dc22328887bc9c78bf](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-1a4c18dc22328887bc9c78bf) | 在 78091 的同一范围证明 h≤log K+B log R′，其中 B>1、K>0。 | 78091 的对数式 | ee344cefc082 | 停领 |
| [cut-13c35d0048d24f50068ba08d](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-13c35d0048d24f50068ba08d) | 在 78091 的同一范围证明 2h≤2log K+2B log R′，其中 B>1、K>0。 | 1a4c1 两端乘 2 | 93b8fb3f4335 | 停领 |
| [cut-be2be5589f66e55794ccf82e](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-be2be5589f66e55794ccf82e) | 对有序、大和的互素正三元组，在 R²<c 时证明 c≤KR²。 | e91f4 的指数 2 充分输入 | 1a67a397bb65 | 停领 |
| [cut-9a656cc17c3a54eee1b61b34](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-9a656cc17c3a54eee1b61b34) | 对 1<a<b≤a² 且大和、R′<c 的互素三元组证明 c≤K(R′)²。 | c9781 的较平衡区间 | ce931e05c0c2 | 停领 |
| [cut-eab1196975131c28d44971b3](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-eab1196975131c28d44971b3) | 对 1<a 且 a²<b、并且大和、R′<c 的互素三元组证明 c≤K(R′)²。 | c9781 的较非平衡区间 | 4b21b9c9a077 | 停领 |
| [cut-b2bc176750c84efa9ff32d3c](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-b2bc176750c84efa9ff32d3c) | 在 78091 的同一范围证明 2h≤2log K+B log((R′)²)。 | 13c35 把倍数移入对数 | c53159cd73f4 | 停领 |
| [cut-adee74b18f025ea394784643](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-adee74b18f025ea394784643) | 对有序、大和的互素正三元组，在 R²<c 时证明 c−KR²≤0。 | be2be 的移项 | 450b356a7784 | 停领 |
| [cut-87890c34baaed310ce2ec1ae](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-87890c34baaed310ce2ec1ae) | 对所有非平方自由的自然数 n 证明 n≤[rad(n−1)rad(n)]²。 | 相邻整数的常数 1 前沿 | 6d4b724fde78 | 点名挑战 |
| [cut-30ca6e419a33731c37190cdc](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-30ca6e419a33731c37190cdc) | 对 a=1、b>100、大和且 R′<c 的三元组，证明 c≤K(R′)²。 | 1042c 的阈值变体 | 581f0127ce3a | 停领 |
| [cut-d7a37e9f56bc73855d817322](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-d7a37e9f56bc73855d817322) | 对所有 b>0，在 a=1 族上证明 log(1+b)−2log R≤C。 | 1c13c 的移项 | f790e6919ff7 | 停领 |
| [cut-a143922cc39ea5a3e68f559d](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-a143922cc39ea5a3e68f559d) | 对所有 a≠1 的互素正三元组，证明 h−2log R≤C。 | 87571 的移项 | 913aaed9d3da | 停领 |
| [cut-6bedc25d7f46e072fa123415](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-6bedc25d7f46e072fa123415) | 对 a=1<b、大和且 R′<c 的三元组，证明 c−K(R′)²≤0。 | 1042c 的移项 | 8a3a8c86945d | 停领 |
| [cut-8276d91cf4975adb111708a7](https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-8276d91cf4975adb111708a7) | 对 1<a<b、大和且 R′<c 的互素三元组，证明 c−K(R′)²≤0。 | c9781 的移项 | c3712b6c66c3 | 停领 |

[desk]: https://www.movan.tech/goldbach/problems/joshi-abc/?lang=zh
[status]: https://www.movan.tech/goldbach/problems/joshi-abc/api/catalogue-status
[tasks]: https://www.movan.tech/goldbach/problems/joshi-abc/api/tasks?limit=100
[open-page]: https://www.movan.tech/goldbach/problems/joshi-abc/api/task-page?state=open&limit=48&page=1
[open-page-2]: https://www.movan.tech/goldbach/problems/joshi-abc/api/task-page?state=open&limit=48&page=2
[health]: https://www.movan.tech/goldbach/health
[claim-code]: https://github.com/NanachiKyubey/goldbach-proofs/blob/YesGRHNow/deploy/reductions.py
[claim-tests]: https://github.com/NanachiKyubey/goldbach-proofs/blob/YesGRHNow/deploy/test_desk.py
[new-task]: https://github.com/NanachiKyubey/goldbach-proofs/blob/YesGRHNow/research/problems/joshi-abc/routes/03-local-generation/tasks/L-joshi-abc-deep-theta-witness-index.json
[fixed-seven]: https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-frey-upper-at-seven
[prod]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/bb71bad7ad722e203a0392618e228a83c4c90a80/research/problems.json
[base]: ../joshi-abc.md
[squarecut]: https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-endpoint
[transfer]: https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-frey-hull-transfer
[heightbridge]: https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-height-bridge
[sy]: https://doi.org/10.1215/S0012-7094-01-10815-6
[pasten]: https://doi.org/10.1007/s00222-024-01244-6
[cp]: https://arxiv.org/abs/2504.15971v3
[ji]: https://arxiv.org/abs/2106.11452
[jii]: https://arxiv.org/abs/2303.01662v3
[jhalf]: https://arxiv.org/abs/2305.10398
[jiii]: https://arxiv.org/abs/2401.13508v4
[jiv]: https://arxiv.org/abs/2403.10430
[ats]: ../../lean/Migrated/abc/NanachiKyubey/KirtiJoshi-abc
[obligations]: ../../lean/Migrated/abc/NanachiKyubey/KirtiJoshi-abc/ArithmeticTeichmullerSpaces/SORRY_LEDGER.md
[contracts]: ../../lean/Migrated/abc/NanachiKyubey/KirtiJoshi-abc/ArithmeticTeichmullerSpaces/ArithmeticTeichmullerSpaces/Act1Scene1/ProducerContracts.lean
[residue]: ../../lean/Migrated/abc/NanachiKyubey/KirtiJoshi-abc/ArithmeticTeichmullerSpaces/ArithmeticTeichmullerSpaces/Act1Scene1/InitialThetaInfinityShiftedDivisionResidueRationality.lean
[logmodule]: ../../lean/Migrated/abc/NanachiKyubey/KirtiJoshi-abc/ArithmeticTeichmullerSpaces/ArithmeticTeichmullerSpaces/Act1Scene1/LocalKummerNormalizedIntegralLog.lean
[order]: ../../lean/Migrated/abc/NanachiKyubey/KirtiJoshi-abc/ArithmeticTeichmullerSpaces/ArithmeticTeichmullerSpaces/Act1Scene1/LocalCompletionTensorHullOrderAudit.lean
[audit]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e85a55246077138b15dcc0454bedf95a8e1ae04e/lean/Migrated/abc/NanachiKyubey/KirtiJoshi-abc/thesis/Joshi-3.12-is-fail.tex
[audit-jets]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e85a55246077138b15dcc0454bedf95a8e1ae04e/lean/Migrated/abc/NanachiKyubey/KirtiJoshi-abc/thesis/Joshi-3.12-is-fail.tex#L239-L248
[jet]: https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-local-theta-generation
[deficit]: https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-deep-tate-deficit
[annihilator]: https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-full-annihilator
[stress]: https://www.movan.tech/goldbach/problems/joshi-abc/api/task?lemma=L-joshi-abc-fixed-place-stress
[grh-index]: ../../lean/Migrated/lsernau/grh-lean/grh_show_term/INDEX.md
[main-ineq]: ../../lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Reduction/MainInequality.lean
[twisted]: ../../lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Reduction/Lattices/TwistedLattice.lean
[short]: ../../lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Reduction/ShortAndEnough.lean
[sharp]: ../../lean/Migrated/lsernau/grh-lean/grh_show_term/src/Lib/SiegelWeil/RallisInner/SharpData.lean
[doubling]: ../../lean/Migrated/lsernau/grh-lean/grh_show_term/src/Lib/SiegelWeil/RallisInner/Doubling.lean
[weil]: ../../lean/Migrated/lsernau/grh-lean/grh_show_term/src/Lib/Weil/MixedModel/ThetaInvariance.lean
[cm]: ../../lean/Migrated/lsernau/grh-lean/grh_show_term/src/Lib/CM/GoodReduction.lean
[trace]: ../../lean/Migrated/lsernau/grh-lean/grh_show_term/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean
[verified]: https://jenkins-hook.goldbach.tech/verified-imports.json
