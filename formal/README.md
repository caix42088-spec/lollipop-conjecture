# 棒棒糖图猜想与第二极值图的 Lean 4 证明

**对于每个整数 $n\ge6$，两篇工作稿的图论主定理均已在 Lean 4.36.0 中证明。** 具体结论是全局最大值、去掉冠军同构类后的最大值、去掉整个棒棒糖图族后的最大值，以及三者各自的等号充要条件。第三项可能与第二项取自同一张图。

[完整定理](lean/Main.lean) · [分项结论](lean/Review.lean) · [全阶合并](lean/AllOrders.lean) · [核查说明](联合复核.md) · [例子](lean/Examples.lean) · [公理输出](evidence/axioms.txt) · [内核重放](evidence/kernel_replay.log) · [补充重放](evidence/extra_replay.log)

两篇原稿为[第一篇](papers/基础稿.md)和[第二篇](papers/第二极值图.md)。它们是原始快照，保留了撰写时的核查说明。本包给出后续形式化的源码、证明路线与验证记录。稿件的研究优先权和同行评议状态不由 Lean 判定。

## 如何复核

安装与 [lean-toolchain](lean/lean-toolchain) 一致的 Lean 4.36.0 和 Python 3.10 或更高版本。只需 Lean 自带的 Init 库。Python 负责按照导入关系调用 Lean。源文件和证书全部随包提供，验证时无需运行证书生成程序。

在解压目录执行以下命令。Windows 下可用 `py -3.14` 调用 Python。

```sh
python -I -S -B check_files.py
cd lean
python -I -S -B rebuild.py --jobs 4 --out ../build
```

首次构建请选择空目录。成功时末行应为 `OK: 385 Lean modules checked.`。构建记录在 `build/report.json`，最终公理输出在 `build/Main.log`、`build/Review.log` 和 `build/FirstHitSeries.log`。如果 Lean 未加入 PATH，可加 `--lean "完整路径/lean.exe"`。内存有限时可降低 `--jobs`。这是一个包含逐图证书的工程，首次构建需要一些时间。只在自行修改源码后使用 `--resume` 复用自己的构建目录。

还可在生成的 `build` 目录中用同版 `leanchecker` 对模块及依赖从空环境重放，或编译示例。以下两组命令任选一组，均从上一步的 `lean` 目录继续。

```powershell
Set-Location ../build
$env:LEAN_PATH = (Get-Location).Path
lean ../lean/Examples.lean
leanchecker --fresh -v Main
```

```sh
cd ../build
export LEAN_PATH="$PWD"
lean ../lean/Examples.lean
leanchecker --fresh -v Main
```

重放仍使用 Lean 自带的内核。这里的 `--fresh` 会重放所有导入的声明，耗时可能长于并行构建。也可以分别运行 `leanchecker --fresh -v Review` 与 `leanchecker -v FirstHitSeries Main`，检查同一套项目模块。

## 结论具体说了什么

对连通无向简单图，在每个无序顶点对上取两个方向首次击中期望的较大值，再将这些值相加，得到 $HT$。$L_p$ 指在 $K_p$ 的一个顶点接出 $n-p$ 条边长的链。$D_p$ 指从这个图里删掉一条与接点关联的团内边。令

$$
k=\left\lfloor\frac{n+\lfloor\sqrt{21n^2}\rfloor}{10}\right\rfloor,\qquad R=n^2+nk-5k^2.
$$

冠军为 $L_{k+[R\ge3k-3]}$，最佳非棒棒糖图为 $D_{k+[R\ge3k-9]}$。方括号为指示函数。第二名在 $n=6,7$ 时分别是 $L_2,D_4$。从 $n=8$ 起适用下表。

| 判据 | 第二名 | 自然密度 |
| --- | --- | --- |
| $R<3k-3$ | $L_{k+1}$ | $d$ |
| $3k-3\le R<6k$ | $L_k$ | $d$ |
| $6k\le R\le10k-n-2$ | $D_{k+1}$ | $1-2d$ |
| $R>10k-n-2$ | $L_{k+2}$ | $0$ |

其中 $d=(21+\sqrt{21})/70$。四行均存在取值，末行出现无穷多次。密度和渐近结果使用有理夹逼、明确误差和整数计数形式，详见[核查说明](联合复核.md)。

| 阶数 | 冠军与得分 | 第二名与得分 | 最佳非棒棒糖图与得分 |
| ---: | --- | --- | --- |
| 6 | $L_4$, 224 | $L_2$, 223 | $D_4$, 213 |
| 7 | $L_4$, 933/2 | $D_4$, 432 | $D_4$, 432 |
| 8 | $L_5$, 4354/5 | $L_4$, 842 | $D_5$, 825 |
| 9 | $L_5$, 7632/5 | $L_6$, 1470 | $D_5$, 4306/3 |
| 12 | $L_7$, 42697/7 | $D_7$, 5892 | $D_7$, 5892 |
| 16 | $L_9$, 222196/9 | $L_{10}$, 120804/5 | $D_9$, 24143 |
| 100 | $L_{56}$, 1518747835/7 | $D_{56}$, 5854334056/27 | $D_{56}$, 5854334056/27 |

上述各例的命题由 [Examples.lean](lean/Examples.lean) 检查。要查询其他阶数，可从包的根目录运行 `python -I -S -B papers/ranking.py 9 12 16 100`。

## 源码入口

命名空间默认为 `Lollipop.Census`。已有构建目录时可以在其中新建一个 Lean 文件，写入下列内容查看类型和公理。

```lean
import Main
open Lollipop.Census
#check from_first_arrivals
#check explicit_ranking
#check both_papers
#check maximum
#check runner_up
#check best_outside
#print axioms from_first_arrivals
#print axioms explicit_ranking
```

| 要复核的内容 | 首选入口 |
| --- | --- |
| 实际随机游走的首次命中概率、期望存在唯一、全部等号条件 | [FirstHitSeries](lean/FirstHitSeries.lean) 与 [Main](lean/Main.lean) 的 `from_first_arrivals` |
| 在所有同构类中取到名次且其他图严格较差 | [Statement](lean/Statement.lean) 的 `Podium` 以及 [Main](lean/Main.lean) 的 `explicit_ranking` |
| 由候选图的实际击中时间得到可计算分数 | [RankGraphScore](lean/RankGraphScore.lean)、[ChampionFormula](lean/ChampionFormula.lean) |
| 全部阶数、精确的第二名与等号 | [AllOrders](lean/AllOrders.lean)、[PodiumEquality](lean/PodiumEquality.lean)、[Review](lean/Review.lean) |
| 第一篇的两项渐近式 | [ChampionAsymptotic](lean/ChampionAsymptotic.lean) |
| 第二篇的密度、稀有数列、间隙及稳定性 | [RankDensity](lean/RankDensity.lean)、[RankRare](lean/RankRare.lean)、[RankLogCount](lean/RankLogCount.lean)、[RankGap](lean/RankGap.lean)、[Review](lean/Review.lean) |

## 可选的独立计算

在 `lean` 目录执行。两个脚本均使用 Python 标准库。

```sh
python -I -S -B check_generators.py
python -I -S -B crosscheck_roots.py
```

前者在临时目录中重生成 171 份源码并对比，后者在直接接好尾链的全图上重新求解首步方程，核对 59,785 个整数缩放表项。所有证书的数学有效性均由 Lean 单独检查。本包还保留两份原有 Python 流程的复跑报告。第一篇历史工程的其他脚本可从[原仓库的固定版本](https://github.com/caix42088-spec/lollipop-conjecture/tree/79a747c252ad811bd3f7f13a30ddeab768df5f73)获取。

`lean/Examples.lean` 为附加例子。其余 385 个 Lean 源文件恰为 `Main` 的导入闭包，包含 `Main` 自身。包内未附带任何预编译的 Lean 模块。
