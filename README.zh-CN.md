# 随机游走击中时间指数的极值图

2026 年 12 月 12 日 · 计算机辅助证明工作稿 · 未经同行评议

**本稿主张**　对每个整数 $n\ge6$，在所有 $n$ 阶连通无向简单图中，击中时间指数的最大化图在同构意义下唯一。它由一个完全图 $K_p$ 和从其中一个点接出去的 $n-p$ 条边组成的链构成。这里的指数是各无序点对中较大的那个方向的期望首次到达时间之和。

**直接阅读**　[中文稿](证明稿.md) · [English manuscript](manuscript.md) · [中文 PDF](output/pdf/棒棒糖图猜想_计算机辅助证明.pdf) · [English PDF](output/pdf/Lollipop_HT_index.pdf)

**先看哪一段**　只看结论和例图可读第 1 节。评估主要论证可先读第 4 节，特别是 (8) 和 (9)，再读第 8 节的等号分析。第 10 节列出有限验证与 Lean 核查边界。汇总记录见 [results/verification.json](results/verification.json)。

**纸笔证明**　附录 A 给出了 $n\ge10\,001$ 的另一条证明，使用的都是显式不等式和有限个端点值。阅读顺序可按第 2 至 5.2 节、第 6.1 节首段的解析引理、附录 A、第 7.2 与 7.5 节、第 8 与 9 节进行。附录的 (A2) 将缺边损失写成三个主要项和一个小修正，(A3) 使总圈秩和代表块大小同时接近相应极值。此论证无需枚举、Bernstein 证书或 Lean。

## 算出答案

令 $k=\lfloor n(1+\sqrt{21})/10\rfloor$。公式 (1) 只需比较 $k$ 与 $k+1$，用一次整数多项式的符号判定即可选定。下面的命令不需要第三方包。输出中的 `clique` 是完全图的顶点数，`tail_edges` 是链的边数，`HT` 是准确的指数。

~~~powershell
py -3.14 -I -S -B optimizer.py 6 11 100 1000000
~~~

| 图的阶 | 完全图大小 | 链长 | 最大 HT |
|---:|---:|---:|---:|
| 6 | 4 | 2 | 224 |
| 11 | 6 | 5 | 11950/3 |
| 100 | 56 | 44 | 1518747835/7 |

例如 $n=11$ 时，从六个完全连通的点中的一个伸出五条边，末端不再接回核心。脚本返回 $11950/3$。如果想求随机选取一个无序点对并沿较慢方向行走的平均时间，还要把该值除以 $55$。

## 离线复核

从本文件所在目录运行。核心程序使用 Python 3.10 或更高版本的标准库，本次在 64 位 Python 3.14.6 上测试。Linux 或 macOS 可将 `py -3.14` 换成 `python3`。Windows 上不需要更改执行策略。

~~~powershell
py -3.14 -I -S -B verify.py
~~~

命令会重新执行证明用到的三个有限计算，独立重建另一组闭区间证书，核对最优核心、枚举直方图及原始分片中保存的候选图。它不会联网，也不需要编译器。它只读取已保存的图枚举记录，重新生成全部图的办法见下文。

为便于核对，可以单独运行各个主程序。

| 文件 | 核查内容 | 本次结果 |
|:---|:---|:---|
| [proof/small.py](proof/small.py) | 第 6.2 节的例外图，直接解方程并回代 | 98,604 个实例，含重复，全部严格低于目标 |
| [proof/finite.py](proof/finite.py) | 第 3、6.1 节的边数、分组、二次式和长外部比较 | 23,797 对 $(N,h)$，覆盖 105,657,930 组 $(N,h,\ell)$ |
| [proof/large.py](proof/large.py) | 第 7 节覆盖所有 $h\ge144$ 的多项式比较及两项预备估计 | 37 个终端区域，精确有理数 |
| [proof/resistance.py](proof/resistance.py) | 第 5 节的电阻上界和删点递推 | 由前两个程序调用 |
| [proof/bernstein.py](proof/bernstein.py) | 第 7.4 节的系数变换和二等分 | 由第三个程序调用 |

~~~powershell
py -3.14 -B proof\small.py
py -3.14 -B proof\finite.py
py -3.14 -B proof\large.py
~~~

**为何是有限计算**　每个非桥块在图中占用 $h+1$ 个点，圈秩为 $\ell$。式 (8) 按块相加损失，式 (9) 选出一个按圈秩加权的代表块。总圈秩 $L$ 进入一个凹二次式，给定 $N,h,\ell$ 后可直接求整数区间的最大值。对 $2\le h<144$，程序枚举 $\max(10,h)\le N<\max(144,3h)$。再大的 $N$ 由一个仿射估计处理。对 $h\ge144$，把所有参数压缩到闭区间，用严格多项式不等式和完全块附近的精细比较处理。以上分区以外的 $6\le n\le10$ 由小阶程序负责。全称结论依赖这些数学化简和证书的组合。

## 两个简短的附加检验

下列脚本在主报告之后加入，可单独运行。各自只使用标准库及随附代码。输出见 [results/supplement.txt](results/supplement.txt)。

~~~powershell
py -3.14 -I -S -B supplement\check_identities.py
py -3.14 -I -S -B supplement\intervals.py
~~~

- [supplement/check_identities.py](supplement/check_identities.py) 将附录 A 的因式分解左右两边展开成同一组有理多项式系数，重算端点、不等式余量、第 7.1 节的所有系数与第 9 节的两个渐近常数。它是纸笔计算的附加核对。
- [supplement/intervals.py](supplement/intervals.py) 不导入其他项目模块，仅使用 Python 自带的有理数类。它直接用端点放宽第 7 节各个正因子，二分后核对 12,444 个闭区域。最大深度为 27，覆盖全部大块参数。此检验可以在不阅读多项式验证程序的情况下单独检查这一部分。

## C 与 Lean 附加核查

~~~powershell
py -3.14 -I -S -B verify.py --lean --c --report results\my_run.json
~~~

- 两个开关可以单独使用。`--report` 指向新文件即可保留随附的记录。`--c` 需要支持有符号 128 位整数的 Clang 或 GCC，亦可使用本项目测试用的 Zig 0.14.1。若未使用项目内的 Zig，可用环境变量 `CC` 指定编译器可执行文件。
- [scripts/check_finite.c](scripts/check_finite.c) 使用单独实现的整数递推。它逐个访问 105,657,930 组参数，对上界向上舍入、扣减项向下舍入，以一阶差分定位最坏值，另查 487,344 个长外部的截距和斜率。它与 Python 得到相同的 435,505 个精细化点和 265 个待按完全块处理的情形。
- `--lean` 使用 [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0)。依次查找环境变量 `LEAN` 指向的可执行文件、本项目内的测试版本和系统 PATH。11 个源文件只导入核心库，不需要 mathlib。单个文件也可以手动运行，例如 `lean -j 1 -s 65536 -DwarningAsError=true lean/Optimizer.lean`。大型多项式证书 Domain.lean 的编译占用大部分检查时间。
- [scripts/check_boxes.py](scripts/check_boxes.py) 采用固定的 25 个区域加两项预备估计，以插值重建系数。`results/independent_boxes.json` 中的端点以千分之一为单位。`scripts/build_domain.py` 可在副本里重建 `lean/Domain.lean`，直接检查随附的 Lean 文件无需运行生成器。形式化文件中的 $B_1,B_2,S,U,G,J$ 依次对应 $6000\beta,6000\beta,6000s,6000U,150000G,900000000(4\beta G-cU^2)$。
- [scripts/check_optimizer.py](scripts/check_optimizer.py) 按点对的两个方向计算 7,130 个棒棒糖图的指数，并对 $11\le n\le3000$ 的 2,252,965 个候选值检查相邻差和最优核心。

**形式化边界**　Lean 证明了多个可独立表述的数学命题，包括从弱形式方程导出的击中时间估计、整数分支的树归纳、加权选块、参数化不等式、闭区间正性、等号必要条件及最优整数的唯一性。完整的原图极值定理尚未在 Lean 内从头到尾形式化。尤其要独立检查一般图到块树的对应、谱估计与流的构造、程序实现对数学陈述的覆盖，以及图同构结论。验证报告保留了各文件的公理依赖输出以及所检查源代码的 SHA-256。

## 复做全图枚举实验

这一部分用于独立交叉验证。证明所需的三个主程序都不调用图生成器。保存的实验结果可用以下脚本核对，运行 `py -3.14 -I -S -B scripts\check_audit.py` 和 `py -3.14 -I -S -B scripts\check_census.py`。后者用 Burnside 引理和无标号图的连通分量生成函数，按顶点数与边数核对全部数量。

若需从零生成，建议在单独的副本中操作，因为下列命令会写入 `results` 中的同名分片。需要 Python 3.12 以上、NetworkX、支持 GNU C 和 `__int128` 的编译器。测试使用 NetworkX 3.7 和 Zig 0.14.1。构建脚本仅首次需要从 [nauty 官网](https://pallini.di.uniroma1.it/) 获取 2.9.1 版源压缩包，校验固定 SHA-256，解包与平台适配均限制在 `.work` 中。复核包没有捆绑第三方软件。

~~~powershell
py -3.14 scripts\build_geng.py
foreach ($order in 6..10) {
    py -3.14 scripts\run_enum.py $order --parts 1 --workers 1
}
py -3.14 scripts\run_enum.py 11 --parts 48 --workers 6
py -3.14 scripts\build_geng.py --audit
py -3.14 scripts\run_audit.py --workers 5
~~~

- 第一轮覆盖 $6$ 到 $11$ 阶，11 阶共 1,006,700,565 个非同构连通简单图。对组合上界严格小于目标的图剪枝，51,356 个未被排除的图用整数线性代数精确求值。报告及每一分片的边数直方图位于 `results/enum_*`。
- 第二轮覆盖 $6$ 到 $10$ 阶，对每个图直接求值并核对电阻、块和分支。共 11,989,733 个图，回代 1,073,950,888 个方程，核查 12,100,897 个非桥块的两套上界。报告及分片位于 `results/audit`。两个实验共享 geng，求值方式不同。11 阶没有做这轮无剪枝实验。
- [scripts/check_audit.py](scripts/check_audit.py) 从 graph6 字符串重建原始分片中的每个候选图，包括每个分片的前两名，用有理消元回代方程，逐点剥离链来识别棒棒糖图。`check.py` 是最初选题时的独立 NetworkX 工具，枚举脚本引用了其中的击中时间计算。

## 文献与排版

原问题见 [Palacios 等人第 3 节](https://arxiv.org/pdf/2611.34295#page=9)。渐近结果可对照 [AFTD OP-2435](https://rainwangphy.github.io/aftd-platform/blog/2026-12-05-op-2435/) 与 [Eriksson v2](https://airr.science/papers/ARR-2026-05T59Z1S1H880ATK/versions/v2/)。二连通块的圈界见 [Sun、Yang 和 Xu](https://arxiv.org/pdf/2504.20448#page=6)，第 4.2 节给出了所需界的短证明。这里不主张首创性或已经取得同行认可。

重新排版仅需在安装依赖的单独环境中运行 `py -3.14 scripts\typeset.py zh` 和 `py -3.14 scripts\typeset.py en`。测试版本为 ReportLab 5.1.3、Playwright 1.66.0、pypdf 7.3.1、KaTeX 0.16.22 和本机 Chrome。KaTeX 位于 `.work/math/node_modules/katex`，可用 `CHROME_PATH` 指定浏览器，中文需要相应系统字体。程序仅载入本地资源。数学复核不需要这些排版组件。

## English quick start

Read [the English manuscript](manuscript.md) or [the PDF](output/pdf/Lollipop_HT_index.pdf). The manuscript proposes a computer-assisted proof for all $n\ge6$, pending independent review. This working paper has not been peer reviewed.

~~~sh
python3 -I -S -B optimizer.py 6 11 100 1000000
python3 -I -S -B verify.py
python3 -I -S -B verify.py --lean --c --report results/my_run.json
~~~

The first two commands use Python 3.10+ with its standard library. The third also needs Lean 4.36.0 and a C compiler with signed 128-bit integers. See Section 10 of the manuscript for the division of labor. The main mathematical checks in `proof/` do not rely on the geng output. The default verifier also audits the saved enumeration summaries and all saved extremal graph examples. It does not rerun the billion-graph census. Full regeneration uses the optional build and enumeration commands above.

Appendix A proves the exact statement for $n\ge10\,001$ without computer-assisted case analysis. The optional command `python3 -I -S -B supplement/check_identities.py` checks its arithmetic. For a short independent check of the comparisons in Section 7, run `python3 -I -S -B supplement/intervals.py`. This program uses only the standard-library Fraction class and does not import any other module in this project.

The Lean modules check selected theorems under explicit hypotheses. There is no single end-to-end Lean theorem about all finite graphs. The main interfaces to review are the graph-to-tree reduction, local resistance estimates, the program-to-inequality correspondence and the equality analysis. For data integrity, the repository includes `SHA256SUMS.txt` with the hashes of all packaged files other than the manifest itself.
