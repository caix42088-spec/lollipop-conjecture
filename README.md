# Extremal graphs for the hitting time index

**A proposed computer-assisted proof of the lollipop conjecture**  
Working paper · 12 December 2026 · Pending independent review

[English PDF](output/pdf/Lollipop_HT_index.pdf) · [English text](manuscript.md) · [中文 PDF](output/pdf/棒棒糖图猜想_计算机辅助证明.pdf) · [中文正文](证明稿.md) · [中文复核指南](README.zh-CN.md)

Which connected graph makes a simple random walk take the longest to travel between a uniformly chosen pair of vertices, if we always choose the slower direction in expectation?

For a connected undirected simple graph $G$, let $H(u,v)$ be the expected number of steps to first reach $v$ starting from $u$. The **hitting time index** sums the larger of the two expectations for each unordered pair.

$$
HT(G)=\sum_{\{u,v\}\in\binom{V(G)}{2}}\max\{H(u,v),H(v,u)\}.
$$

The manuscript proposes that for every $n\ge 6$ the **unique maximizer up to isomorphism** is a lollipop. Attach a single path of $n-p$ edges to one vertex of a clique $K_p$. To choose $p$, compare just two candidates, $k$ and $k+1$, where $k=\lfloor n(1+\sqrt{21})/10\rfloor$. Section 1 gives the integer test.

For example, on six vertices the clique of size four with a two-edge tail scores **224**. The six-vertex path scores **223**. The original question appears in [Palacios, Tamura, Wiberg and Petojević, Section 3](https://arxiv.org/pdf/2611.34295#page=9).

中文摘要　本文尝试证明，对每个 $n\ge 6$，击中时间指数最大的连通简单图在同构意义下唯一，由一个完全图和从其中一点接出的单条链组成。稿件仍待独立复核。[中文复核指南](README.zh-CN.md) 说明了数学论证、程序检验和 Lean 形式化各自覆盖的范围。

## Where to start

| Interest | Suggested reading |
| --- | --- |
| Main argument | Sections 3–5 reduce a graph to a bound involving one block. Section 8 treats equality and Section 9 selects the clique size. |
| A route without computer-assisted case analysis | Appendix A gives a separate argument for $n\ge 10\,001$ using the earlier structural estimates. |
| Reproducibility | Section 10, the [verification report](results/verification.json), the [supplementary checks](results/supplement.txt) and the [source files](proof/) |
| Formal verification | The [11 Lean modules](lean/) prove selected statements under explicit hypotheses. An end-to-end Lean proof of the graph theorem remains open. |

## Run the checks

Run these commands in the repository root with Python 3.10 or later. They use only the standard library and the files in this repository. On Windows, substitute the Python launcher for `python3`, for example `py -3.14`.

```sh
python3 -I -S -B optimizer.py 6 11 100
python3 -I -S -B verify.py
python3 -I -S -B supplement/check_identities.py
python3 -I -S -B supplement/intervals.py
```

| Vertices | Clique size | Tail edges | Predicted maximum HT |
| ---: | ---: | ---: | ---: |
| 6 | 4 | 2 | 224 |
| 11 | 6 | 5 | 11950/3 |
| 100 | 56 | 44 | 1518747835/7 |

The main verifier recomputes the mathematical certificates, checks the optimizer, and audits the saved enumeration records. The finite comparison covers **105,657,930 parameter triples**. The supplementary scripts check arithmetic in the analytic argument and test the large-block bounds on 12,444 closed boxes by interval arithmetic.

To check the Lean files and run a second implementation of the finite comparison, install Lean 4.36.0 and a C compiler with signed 128-bit integers, such as Clang or GCC. Set `LEAN` and `CC` to their executable paths if needed.

```sh
python3 -I -S -B verify.py --lean --c --report results/my_run.json
```

The separate graph census used an unpruned audit for orders 6 through 10 and a pruned search at order 11. The default verifier reads the saved census data. For a fresh enumeration, see the [regeneration instructions](README.zh-CN.md#复做全图枚举实验). [SHA256SUMS.txt](SHA256SUMS.txt) lists the SHA-256 of every other tracked file in this snapshot.

## Independent review

The manuscript and verification code were prepared with OpenAI Codex at the repository owner's request. The paper has not been peer reviewed. Passing the computational checks alone cannot establish the full theorem.

Especially useful checks include the passage from a general graph to inequalities (8) and (9), the resistance estimates in Sections 5 and 7.2, the correspondence between the parameter ranges and the code, and the strictness arguments in Section 8. Please [open an issue](https://github.com/caix42088-spec/lollipop-conjecture/issues) with a section or equation number, a counterexample, or a reproducible failing check.
