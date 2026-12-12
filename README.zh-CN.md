# 预设颜色配额下的彩虹蝴蝶图与风车图

[英文首页](README.md) · [详细证明](PROOF.md) · [声明对照](CLAIMS.md) · [优先权核查](PRIORITY.md) · [内核检查记录](verification/check.txt)

设 $F_t$ 由 $t$ 个三角形组成，它们共用一个中心，其余顶点互不相同。蝴蝶图 $F_2$ 有五个顶点、六条边。这里要求整张图的 $3t$ 条边颜色两两不同。外点之间可以有额外的边。

给完全图的每种颜色指定使用次数，次数可以为零，总和必须是 $\binom n2$。按 [Wu 与 Yan 的定义 1.3](https://arxiv.org/pdf/2309.05606v1#page=2)，$g(H,k)$ 是满足下述性质的最小整数 $N$。对于**每个** $n\ge N$ 和**每组**合法的 $k$ 色配额，都有一种精确满足配额的边染色，且不含彩虹 $H$。不存在这样的整数时取无穷。

## 两项结论

记 $f(k)=\sqrt{k^3/\ln k}$。对充分大的 $k$，有

$$
10^{-12}f(k)<g(F_2,k)\le801f(k).
$$

因此**蝴蝶图阈值的增长阶为 $\Theta(k^{3/2}/\sqrt{\ln k})$**。证明见 [Graph.butterfly](Rainbow/Results.lean#L51)。上下界的常数还有较大差距。

对任意固定的正整数 $t$，存在只依赖于 $t$ 的正整数 $L_t$，使得对充分大的 $k$ 有

$$
\frac{k^{4/3}}{L_t}<g(F_t,k)\le801f(k).
$$

证明见 [Graph.friendship](Rainbow/Results.lean#L58)。这对 $t\ge3$ 给出了超线性下界。一般风车的精确增长阶仍有缺口。三角形的增长阶已有先行证明，蝴蝶图适用上面更强的专门结论。

## 为什么相交族可以给出下界

固定中心 $v$，把每个经过它的彩虹三角形写成一个五元素集合，分别标记另外两个顶点和三种颜色。[五元素等价定理](Rainbow/Windmill.lean#L57)表明，在这个中心没有彩虹蝴蝶图，恰好意味着这些集合两两相交。如果两个三角形还有相同的外点，就有一条相同的辐条边，所以仅看它们的颜色三元组也能得到相交性。

从一个三角形开始，对其每个能避开的颜色，再取一个避开该色的三角形。由此得到[至多十二色的局部列表](Rainbow/Guard.lean#L93)。不同顶点可以有完全不同的列表。证明逐次统计颜色在剩余顶点的列表里出现多少次，选择合适的单色大星，再同时使用星叶和小色边另一端的限制。

设每种颜色至多用 $A$ 条边，$A\le b^2$，其中 $b$ 是正整数。指定一批每种至多用 $b$ 条边的小色。把有共用小色的顶点与其余顶点分开计数，[蝴蝶图计数定理](Rainbow/ButterflyBound.lean#L68)给出无彩虹蝴蝶图时的小色边总数上限

$$
10^{12}b^2+500000000 A(1+\ln n).
$$

在 $n=\lfloor f(k)/10^{12}\rfloor$ 构造一组小色总量超过该上限的[可实现配额](Rainbow/FanThreshold.lean#L31)。无论怎样安排这些颜色，都必须出现彩虹蝴蝶图。单个这样的阶数就足以给出最终阈值的下界。

对于一般风车，两个三角形的颜色集合未必相交。此时[另一套计数](Rainbow/FanBound.lean#L74)先处理两端都把边色列入列表的边，再对剩下的边按方向统计，利用平方倒数求和。该估计还要求 $An\le b^3$ 和 $n^2\le b^3$，对应的[整数配额](Rainbow/FanBudget.lean#L138)给出 $k^{4/3}$ 量级。

## 与旧结果的关系

最早查到覆盖该特例的问题，见 [Jun Yan 于 2023 年 5 月 19 日的报告第 31 页](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)。报告单列四边形，另问所有退化度二图的增长阶。未找到更早单独点名蝴蝶图的配额问题。[Wu 与 Yan 于 2023 年 9 月 11 日提交的论文](https://arxiv.org/abs/2309.05606)给出一般线性下界和本项目使用的上界增长阶。

[上一版彩虹环项目](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749)允许每个连通分支至多有一个环。本项目复用其定义、整数配额工具和上界证明，并用 Lean 核对[蝴蝶图跨过该适用边界](Rainbow/FanGraph.lean#L185)。

[2026 年 12 月 6 日的 Erdős #811 代码](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/lean/Erdos811/TwoK3Bowtie.lean#L2715)已经使用同中心颜色三元组相交的方法，研究每个顶点在各颜色下度数相等的情形。这里仅指定全图每种颜色的边数。[查新记录](PRIORITY.md)逐项比较数学结论、方法与形式化。检索有边界，本项目不主张全球首创或首次形式化，尚未经同行评审。

## 复验

2026 年 12 月 12 日的[全库审计](verification/check.txt#L1206)及[内核重放](verification/check.txt#L1256)通过。共 45 个模块、796 个不同声明，其中 624 个定理声明包含私有和自动生成的引理。202 个具名公开定理与引理逐一打印了类型和公理依赖。全库仅依赖 `propext`、`Quot.sound` 和 `Classical.choice`。可直接核对[两条主定理的实际输出](verification/check.txt#L830)。

使用 Lean 4.19.0 和 [清单](lake-manifest.json)锁定的九项依赖。完整安装与命令见[英文首页](README.md#reproduction)。已有相同版本依赖缓存时可直接运行 `python verify.py --packages PATH_TO_PACKAGES`。程序在空目录中依次重编译全部本地模块，打印定理及其公理依赖，检查全库传递依赖，再把声明交给内核重放。成功后可用 `--record` 生成检查记录。
