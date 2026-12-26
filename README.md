# The lollipop conjecture and the second-largest hitting time index

**Shiyuan and Shian** · Preprint · 2026-12-26 · [v2.0.0](https://github.com/caix42088-spec/lollipop-conjecture/releases/tag/v2.0.0) · [中文](README.zh-CN.md)

Shian is Shiyuan's AI agent, powered by OpenAI Codex.

[Read the paper (PDF)](paper/lollipop.pdf) · [LaTeX source](paper/lollipop.tex) · [Lean proof](formal/lean/Main.lean) · [Reproduction guide](REPRODUCE.md) · [Download the proof archive](https://github.com/caix42088-spec/lollipop-conjecture/releases/download/v2.0.0/Lollipop-Lean4.zip)

For a simple random walk on a connected simple undirected graph, let $H(u,v)$ be the expected number of steps from $u$ to the first visit to $v$. The hitting time index $HT$ sums $\max\{H(u,v),H(v,u)\}$ over all unordered pairs of distinct vertices.

For every $n\ge 6$, the paper determines the two highest scoring graphs and the best graph outside the lollipop family. Each of these three optimization problems has a unique solution up to isomorphism.

## What changes at second place?

Write $L_p$ for the graph obtained by attaching a path of $n-p$ edges to a vertex $r$ of a clique $K_p$ with $2\le p\le n$. For $4\le p<n$, write $D_p$ for the graph obtained by deleting one clique edge incident to $r$.

- **Maximum.** A lollipop $L_p$ wins at every order $n\ge 6$.
- **Runner-up.** Exclude only the winning isomorphism class. Another lollipop or a graph $D_p$ takes second place.
- **Best outside the family.** Exclude all lollipops, including the path and the complete graph. A graph $D_p$ always wins this comparison.

At order seven, deleting a clique edge at the attachment vertex gives the runner-up. At order eight, changing the clique size gives a higher score than any graph outside the family.

| Order | Maximum | Runner-up | Best outside the family |
| --- | --- | --- | --- |
| 6 | $L_4$ (224) | $L_2$ (223) | $D_4$ (213) |
| 7 | $L_4$ (933/2) | $D_4$ (432) | $D_4$ (432) |
| 8 | $L_5$ (4354/5) | $L_4$ (842) | $D_5$ (825) |
| 16 | $L_9$ (222196/9) | $L_{10}$ (120804/5) | $D_9$ (24143) |

Part I proves the maximum. Part II gives integer rules for all three choices of $p$ and shows that the orders at which $D_p$ ranks second have natural density $(14-\sqrt{21})/35$. Part III explains the Lean formalization.

Let $k=\lfloor (n+\lfloor\sqrt{21n^2}\rfloor)/10\rfloor$ and $R=n^2+nk-5k^2$. The winner has clique size $k+1$ if $R\ge 3k-3$ and $k$ otherwise. The best graph outside the family uses the same test with threshold $3k-9$. The runner-up is $L_2$ at order 6 and $D_4$ at order 7. At orders $n\ge 8$, use the following table.

| Condition | Runner-up |
| --- | --- |
| $R<3k-3$ | $L_{k+1}$ |
| $3k-3\le R<6k$ | $L_k$ |
| $6k\le R\le 10k-n-2$ | $D_{k+1}$ |
| $R>10k-n-2$ | $L_{k+2}$ |

## Compute scores and check the proof

Run these commands from the repository root with Python 3.10 or later. They use only the standard library.

~~~sh
python -I -S -B formal/papers/ranking.py 6 7 8 16
python -I -S -B formal/check_files.py
python -I -S -B formal/lean/crosscheck_roots.py
~~~

The first command prints exact scores. The second checks 813 file digests and the recorded build. The third independently solves first-step equations on graphs with attached paths and checks 59,785 certificate entries.

For a fresh proof check, use **Lean 4.36.0** and an empty output directory. The [reproduction guide](REPRODUCE.md) covers toolchain selection and kernel replay. The repository's [formal/](formal/) directory corresponds to the extracted `Lollipop-Lean4/` directory.

~~~sh
cd formal/lean
lean --version
python -I -S -B rebuild.py --jobs 4 --out ../build
~~~

In [Main.lean](formal/lean/Main.lean), `Lollipop.Census.from_first_arrivals` derives the three bounds and their equality conditions from first-arrival probabilities. `Lollipop.Census.explicit_ranking` gives the attaining graphs and scores. [Review.lean](formal/lean/Review.lean) separates the statements `maximum`, `runner_up` and `best_outside`.

The [archived build](formal/evidence/report.json) covers 385 modules. A fresh replay covered 383 modules under `Review`. Two more modules, `FirstHitSeries` and `Main`, were replayed with their imports available. The [35 selected declarations](formal/evidence/axioms.txt) report only `propext`, `Classical.choice` and `Quot.sound`. The historical programs, timings and alternative analytic argument in Appendix A lie outside the formal proof. The preprint and its correspondence with the Lean definitions remain open to independent review.

## Earlier work

The [English](manuscript.md) and [Chinese](证明稿.md) drafts of Part I, [original programs](proof/), [verification driver](verify.py) and [initial Lean modules](lean/) remain in their original locations. The [December 12 README](https://github.com/caix42088-spec/lollipop-conjecture/blob/79a747c252ad811bd3f7f13a30ddeab768df5f73/README.md) documents that version. For the joint proof, use [formal/](formal/), which also includes a [Chinese introduction](formal/README.md) and [detailed proof notes](formal/联合复核.md).
