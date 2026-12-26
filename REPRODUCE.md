# Reproducing the hitting-time index results

[Lollipop-Lean4.zip](https://github.com/caix42088-spec/lollipop-conjecture/releases/download/v2.0.0/Lollipop-Lean4.zip) contains the Lean sources for both parts, the finite certificates, the recorded build and replay logs, and the earlier Chinese manuscripts. The Lean proof can be rebuilt offline with Lean 4.36.0 and Python 3.10 or newer. It uses Lean's bundled `Init` library and the Python standard library. All project modules are supplied as source.

The SHA-256 digest of the archive is

```text
821213df20584f8e0ea4b49abd2798b21a5732cc217857eca384d7de0be601f8
```

## Checking a repository checkout

The [formal](formal/) directory is byte-for-byte identical to the extracted `Lollipop-Lean4` directory. In a checkout you can skip the two archive commands and start with `cd formal`. For the paper, compile [paper/lollipop.tex](paper/lollipop.tex) with Tectonic or XeLaTeX. With XeLaTeX, run the engine twice for page references.

## Checks repeated for this distribution

Place the ZIP in an empty directory and run these commands there. On Windows, `py -3.14` can replace `python`.

```sh
python -I -S -B -c "import hashlib, pathlib; print(hashlib.sha256(pathlib.Path('Lollipop-Lean4.zip').read_bytes()).hexdigest())"
python -I -S -B -m zipfile -e Lollipop-Lean4.zip .
cd Lollipop-Lean4
python -I -S -B check_files.py
python -I -S -B lean/crosscheck_roots.py
python -I -S -B papers/ranking.py 6 7 8 9 12 16 100
```

These checks passed on Python 3.14.6. The two numerical outputs matched `evidence/roots.txt` and `evidence/ranking.txt` line by line.

- **Integrity.** The archive has 814 files including the manifest. The checker verified all 813 listed digests and compared the sources, imports, recorded exit codes and log digests for the 385 modules reachable from `Main`. The only additional Lean source is `Examples.lean`.
- **Root certificates.** The diagnostic reads the Lean matrices, attaches a path at each eligible root and solves the first-step equations on the full graph by exact elimination. It covered 23 parameter cells, 177 core instances, 170 eligible instances, 1,183 roots and 59,785 table entries. The smallest margins below the comparison threshold were 533/15 for the upper bound and 190/3 for the actual graph.
- **Rankings.** For example, at order 6 the maximum, runner-up and best score outside the lollipop family are 224, 223 and 213. At order 7 the last two scores coincide at 432.

The source build, kernel replay, generator comparison and historical Python verification runs below were not repeated when preparing this distribution. Their archived reports describe earlier runs.

## Rebuild the proof from source

Start in the extracted `Lollipop-Lean4` directory. Use the same Lean 4.36.0 toolchain for every command, including subprocesses in the build directory. With Elan, set `ELAN_TOOLCHAIN` to `leanprover/lean4:v4.36.0` for the session. The version is pinned in `lean/lean-toolchain`.

```sh
cd lean
lean --version
python -I -S -B rebuild.py --jobs 4 --out ../build
```

Use a fresh output directory and reduce `--jobs` if memory is limited. A successful run ends with `OK: 385 Lean modules checked.` Inspect `build/report.json` and the logs for `Main`, `Review` and `FirstHitSeries`. The build driver schedules compilation. Lean checks the supplied certificates directly, so regeneration is optional.

To check the examples and replay the complete import graph from a fresh environment, continue from `lean` with either command block.

**POSIX shell**

```sh
cd ../build
export LEAN_PATH="$PWD"
lean ../lean/Examples.lean
leanchecker --fresh -v Main
```

**PowerShell**

```powershell
Set-Location ../build
$env:LEAN_PATH = (Get-Location).Path
lean ../lean/Examples.lean
leanchecker --fresh -v Main
```

The archived replay used two commands. `leanchecker --fresh -v Review` covered 383 project modules. Then `leanchecker -v Main FirstHitSeries` replayed the two remaining modules with their imports available. Both exit codes were zero, as recorded in `evidence/kernel_replay.log` and `evidence/extra_replay.log`. Replay uses the same Lean kernel.

## What to inspect in Lean

For every connected simple undirected graph of order at least six, the index sums the larger of the two directed expected hitting times over each unordered vertex pair. Start with `lean/Main.lean` and the definition of `Podium` in `lean/Statement.lean`.

| Question | Lean declaration |
| --- | --- |
| Existence and uniqueness of the limiting first moment, then the three bounds and equality cases | `Lollipop.Census.from_first_arrivals` |
| Three attained scores and the explicit integer rule | `Lollipop.Census.both_papers`, `Lollipop.Census.explicit_ranking` |
| Part I maximum and optimizer | `Lollipop.Census.maximum`, `Lollipop.Census.winner_rule` |
| Part I two-term expansion | `Lollipop.Census.Expansion.two_terms` |
| Part II runner-up after excluding the winning isomorphism class | `Lollipop.Census.runner_up` |
| Part II maximum after excluding every lollipop | `Lollipop.Census.best_outside`, `Lollipop.Census.outside_attained` |
| Gap to the best graph outside the family and stability | `Lollipop.Census.gap_formula`, `Lollipop.Rank.Gap.gap_estimate`, `Lollipop.Census.stability`, `Lollipop.Census.eventual_lollipop` |
| Frequencies and rare orders | `Lollipop.Rank.Phase.natural_density`, `Lollipop.Rank.Rare.runner_orbits`, `Lollipop.Rank.Rare.log_count` |

**Scope of verification.** All 35 selected declarations in `evidence/axioms.txt` report only `propext`, `Classical.choice` and `Quot.sound`. Hash checks establish consistency with the recorded files. A fresh build checks the formal statements. Readers should also compare the graph, expectation and equality definitions with the paper. The asymptotic statements use rational bounds and quadratic integers. The historical timing and enumeration reports and the separate analytic argument in Appendix A of Part I lie outside the formal claims.

## Optional computational checks

Run these commands from the extracted `Lollipop-Lean4` directory, using an unused filename for the new report.

```sh
python -I -S -B lean/check_generators.py
python -I -S -B papers/verify.py --report part-II-rerun.json
```

The generator check regenerates sources in a temporary directory. The archived run matched 171 Lean files after newline normalization.

**Part II.** `papers/verify.py` runs the second-extremum calculations with `bernstein.py`, `classification.py`, `finite.py`, `large.py`, `ranking.py`, `resistance.py` and `small.py` in the same directory. Compare the output with `evidence/second_recheck.json`. The recorded finite comparison covered 105,658,134 parameter triples.

**Part I.** The historical Python workflow is separate. Its scripts and data are available at [the fixed Part I revision](https://github.com/caix42088-spec/lollipop-conjecture/tree/79a747c252ad811bd3f7f13a30ddeab768df5f73). From the root of that checkout, run `python -I -S -B verify.py`. The corresponding report in this archive is `evidence/first_recheck.json`, with 105,657,930 parameter triples. This workflow checks saved enumeration records. The joint Lean build requires no external checkout.
