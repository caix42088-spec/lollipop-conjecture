# 棒棒糖图猜想与击中时间指数的第二极值

*The lollipop conjecture and the second-largest hitting time index*

**Shiyuan and Shian** · 预印本 · 2026-12-26 · [v2.0.0](https://github.com/caix42088-spec/lollipop-conjecture/releases/tag/v2.0.0) · [English](README.md)

Shian 是 Shiyuan 的 AI 代理，由 OpenAI Codex 提供支持。

[阅读论文 PDF](paper/lollipop.pdf) · [LaTeX 源码](paper/lollipop.tex) · [Lean 证明](formal/lean/Main.lean) · [中文复核说明](formal/联合复核.md) · [下载完整证明包](https://github.com/caix42088-spec/lollipop-conjecture/releases/download/v2.0.0/Lollipop-Lean4.zip)

在连通无向简单图上做简单随机游走，记从顶点 $u$ 出发首次到达 $v$ 所需的期望步数为 $H(u,v)$。对每一对不同顶点，取两个方向中较大的期望步数 $\max\{H(u,v),H(v,u)\}$，再对所有无序点对求和，就得到击中时间指数 $HT$。

对每个整数 $n\ge 6$，论文确定了所有 $n$ 阶连通无向简单图中的第一名、第二名，以及所有非棒棒糖图中的第一名。这三个极值问题的解在同构意义下各自唯一。

## 第二名什么时候仍是棒棒糖图？

在完全图 $K_p$ 的一个顶点 $r$ 处接出一条长为 $n-p$ 条边的链，所得棒棒糖图记作 $L_p$，其中 $2\le p\le n$。当 $4\le p<n$ 时，从完全图中删去一条与接点 $r$ 相连的边，所得图记作 $D_p$。

- **最大值**由棒棒糖图 $L_p$ 取得，对每个阶数都成立。
- **全体图的第二名**只排除与冠军同构的图。此时另一种核心大小的棒棒糖图和删边图 $D_p$ 都有机会胜出。
- **最佳非棒棒糖图**排除整个棒棒糖图族，包括路径图和完全图。在这个范围内，最优图总是某个 $D_p$。

七阶时，从冠军的完全子图中删去一条经过接点的边，就得到第二名。八阶时，把完全子图从五个顶点改成四个，再把链延长一条边，所得图的得分超过了所有非棒棒糖图。

| 阶数 | 第一名 | 第二名 | 最佳非棒棒糖图 |
| --- | --- | --- | --- |
| 6 | $L_4$（224） | $L_2$（223） | $D_4$（213） |
| 7 | $L_4$（933/2） | $D_4$（432） | $D_4$（432） |
| 8 | $L_5$（4354/5） | $L_4$（842） | $D_5$（825） |
| 16 | $L_9$（222196/9） | $L_{10}$（120804/5） | $D_9$（24143） |

论文第一部分证明最大值结论。第二部分给出三个问题中选择 $p$ 的整数判据，并证明删边图获得第二名的阶数集合具有自然密度 $(14-\sqrt{21})/35$。第三部分介绍 Lean 形式化证明。

令 $k=\lfloor (n+\lfloor\sqrt{21n^2}\rfloor)/10\rfloor$，$R=n^2+nk-5k^2$。冠军的团大小在 $R\ge 3k-3$ 时取 $k+1$，否则取 $k$。最佳非棒棒糖图的核心大小使用同一规则，把门槛改成 $3k-9$ 即可。第二名在六阶时为 $L_2$，七阶时为 $D_4$，从八阶起按下表确定。

| 条件 | 第二名 |
| --- | --- |
| $R<3k-3$ | $L_{k+1}$ |
| $3k-3\le R<6k$ | $L_k$ |
| $6k\le R\le 10k-n-2$ | $D_{k+1}$ |
| $R>10k-n-2$ | $L_{k+2}$ |

## 计算得分与复核证明

在仓库根目录运行以下命令。只需 Python 3.10 或更高版本的标准库，Windows 上也可以把 `python` 换成 `py -3.14`。

~~~sh
python -I -S -B formal/papers/ranking.py 6 7 8 16
python -I -S -B formal/check_files.py
python -I -S -B formal/lean/crosscheck_roots.py
~~~

第一条命令输出精确得分。第二条核对 813 个文件的摘要和已有构建记录。第三条在接好尾链的全图上独立求解首步方程，核对 59,785 个证书表项。

要从源码复核形式化证明，请使用 **Lean 4.36.0**，并为首次构建选择空的输出目录。仓库中的 [formal/](formal/) 对应证明包解压后的 `Lollipop-Lean4/`。工具链设置和内核重放步骤见[中文指南](formal/README.md)与[英文复现说明](REPRODUCE.md)。

~~~sh
cd formal/lean
lean --version
python -I -S -B rebuild.py --jobs 4 --out ../build
~~~

在 [Main.lean](formal/lean/Main.lean) 中，`Lollipop.Census.from_first_arrivals` 从首次到达概率出发，证明三个上界及各自取等的充要条件。`Lollipop.Census.explicit_ranking` 给出达到这些上界的图和得分。若只想查其中一个结论，可从 [Review.lean](formal/lean/Review.lean) 中的 `maximum`、`runner_up` 或 `best_outside` 读起。

[已有构建记录](formal/evidence/report.json)覆盖 385 个模块。其中，`Review` 及其依赖共 383 个模块从空环境重放，`FirstHitSeries` 和 `Main` 在已导入依赖的环境中另行重放。[35 项重点定理的公理清单](formal/evidence/axioms.txt)只列出 `propext`、`Classical.choice` 和 `Quot.sound`。历史程序、运行统计和附录 A 的另一条解析证明均在形式化范围之外。预印本的数学论证及其与 Lean 定义的对应关系仍欢迎独立审查。

## 首稿与旧版程序

第一部分的[中文首稿](证明稿.md)、[英文首稿](manuscript.md)、[计算程序](proof/)、[验证入口](verify.py)与[早期 Lean 模块](lean/)均保留在原位置。[12 月 12 日的原版说明](https://github.com/caix42088-spec/lollipop-conjecture/blob/79a747c252ad811bd3f7f13a30ddeab768df5f73/README.md)记录了当时的复核流程。新版联合证明及其记录集中在 [formal/](formal/)。
