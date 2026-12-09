# Minimum enclosing shells in the trihexagonal tiling (OEIS A395802)

This repository gives an exact formula for the minimum number of cells in a connected shell around a connected hole of any positive size in the infinite trihexagonal tiling. Peter Exley introduced this discrete isoperimetric problem as [OEIS A395802](https://oeis.org/A395802). Cells of the 3.6.3.6 Archimedean tiling (the kagome tiling) are adjacent when they share an edge. The shell contains every external neighbor of the hole, and the exterior of their union must be connected.

[English proof (PDF)](proof-en.pdf) · [English proof (searchable LaTeX)](paper/proof-en.tex) · [Chinese proof (PDF)](proof-zh.pdf) · [Main Lean theorem](Trihex/Minimum.lean) · [Audit and numerical checks](Audit.lean)

**Exact minimum.** For a hole of $n$ cells, $a(1)=5$, $a(n)=11$ for $2\le n\le7$, and $a(8)=15$. For $n\ge9$, start with $2\lceil2\sqrt{n}\rceil+1$. Add two when $n=t^2$ for a positive integer $t$ congruent to 0 or 2 modulo 3. Subtract two when $n=9j^2-3j+1$ for a positive integer $j$. For example, $a(31)=23$ and $a(32)=25$. The Lean theorem `Trihex.minimum_all` proves attainability and optimality for every positive $n$.

**AI contribution and verification.** OpenAI Codex developed proof arguments and substantially generated the Lean source and the Chinese and English manuscripts. The formal proof was checked by the Lean 4.24.0 kernel. To reproduce the checks with the pinned toolchain, run `lake build` and then `lake env lean Audit.lean`.

## 三角六边形铺砌的最小围壳 · Lean 4 证明

对每个正整数 `n`，主定理给出能够包住恰好 `n` 个连通格子的最小连通围壳格数。使用 Lean 4.24.0 及其随附标准库。题目采用无限三角六边形铺砌中的共边邻接。[OEIS A395802 原始定义](https://oeis.org/A395802/internal)

## 结论

```lean
theorem Trihex.minimum_all {n : Nat} (hn : 0 < n) :
    Trihex.IsMinimum n (Trihex.closedValue n)
```

`IsMinimum n s` 同时断言存在一个恰好有 `s` 个壳格的构形，以及每个能包住 `n` 格连通孔洞的构形都至少需要 `s` 个壳格。几何模型、上界和下界都在工程中证明。主定理唯一的前提是 `0 < n`。

当 $n=1$ 时答案为 $5$，当 $2\le n\le7$ 时为 $11$，当 $n=8$ 时为 $15$。对 $n\ge9$，令

$$
A=\{t^2:t\ge1,\ t\equiv0,2\pmod 3\},\qquad
B=\{9j^2-3j+1:j\ge1\}.
$$

则

$$
a(n)=2\lceil\sqrt{4n}\rceil+1+2\,\mathbf1_A(n)-2\,\mathbf1_B(n).
$$

`Trihex.minimum_formula` 直接断言这个表达式是最小值。`squareCorrection_iff` 与 `hexCorrection_iff` 将代码中的两个布尔测试分别等同于上面两个集合的成员条件。平方根用整数运算，舍入不依赖浮点数。

## 如何复核

安装 `lean-toolchain` 中指定的 Lean 工具链，在包含 `lakefile.toml` 的目录运行

```sh
lake build
lake env lean Audit.lean
```

第一条命令从源码构建整条证明。第二条命令打印主定理的类型、列出公理依赖，并核查 OEIS 已列出的前 22 项以及 $a(31)=23$。`minimum_all` 与 `minimum_formula` 的依赖输出均为 `[propext, Classical.choice, Quot.sound]`。

## 证明入口

| 文件 | 所证明的内容 |
| --- | --- |
| [Trihex/Model.lean](Trihex/Model.lean) | 以整数格点表示六边形格，以基本三角面的两种朝向表示三角格。定义孔洞、围壳、外部三者的共边连通性，以及有限构形的最小性。 |
| [Trihex/Results.lean](Trihex/Results.lean) | `feasible_closedValue` 对每个正整数都构造出达到公式的围壳。构造使用平衡六边形的全部边界格点，并沿其中连续的边选择内侧或外侧的三角格。 |
| [Trihex/BoundaryParity.lean](Trihex/BoundaryParity.lean) | 对围壳所围的格点使用一条略微平移的水平射线。将整数交叉数按模 2 在有限区域内求和，得到壳上必有奇交叉障碍。 |
| [Trihex/FundamentalCycle.lean](Trihex/FundamentalCycle.lean) 和 [Trihex/Repair.lean](Trihex/Repair.lean) | 抽出只允许一条例外边的简单圈，替换该边并压成轴坐标单位格路。格路的长度至多为壳格数加一的一半，向下取整。 |
| [Trihex/RayTransport.lean](Trihex/RayTransport.lean) 和 [Trihex/WalkStrip.lean](Trihex/WalkStrip.lean) | 把一个孔洞格点的奇交叉数传到整个连通孔洞，进而证明所有格心严格位于格路三组平行支撑线之内。 |
| [Trihex/Containment.lean](Trihex/Containment.lean) 和 [Trihex/Arithmetic.lean](Trihex/Arithmetic.lean) | 逐行计数支撑线内的格点与三角面，计算容量上限并反演成整数闭式，含小周长例外。 |
| [Trihex/Minimum.lean](Trihex/Minimum.lean) | 证明短格路存在，把上下界合并为 `minimum_all` 与 `minimum_formula`。 |

例如 $n=31$ 属于 $B$（取 $j=2$），所以 $a(31)=2\lceil\sqrt{124}\rceil+1-2=23$。工程还核查了 $\lfloor(23^2+6)/18\rfloor=29<31$，故 OEIS 条目中提出的那个容量猜想在壳预算 23 时失效。此前 [Triviality 项目](https://devpost.com/software/rbc-buddies)已公开给出 23 格壳围住 31 格的反例构形，本仓库的主定理则给出所有孔洞大小的最小壳格数。

[中文证明稿](proof-zh.pdf)和[英文证明稿](proof-en.pdf)给出几何论证与公式推导。原题由 Peter Exley 提出。研究过程中使用了 OpenAI Codex 探索和发展证明、编写 Lean 源码及起草中英文证明稿。
