# Replaying the additive-one calculations

[References](REFERENCES.md) · [Independent Lean bounds](../formal/README.md)

On 30 December 2026 we reproduced the numerical comparisons for Junru Li's [proposed additive-one proof](https://hexagonmath.org/pdf/2612.09243v1), using the author's [supplement at revision `47bcbbe`](https://github.com/junruli2000/directed-girth-checks/tree/47bcbbe340c7d035f57852851aa3c00f752ae756). No data from the supplement enter the Lean project.

**Conclusion of the replay.** The computed coverage index agrees with the supplied one for all 498 individual girths from 2 through 499 and its single entry for the induction starting at 500. The supplemental programs also finished the rebuilds that check all 139 raw rank tables. This verifies reproducibility of the reported computations using the supplied algorithms. Correctness of the graph reductions and completeness of the algorithms require separate mathematical review.

## Reproduction

Use a fresh copy of that revision. The [upstream instructions](https://github.com/junruli2000/directed-girth-checks/blob/47bcbbe340c7d035f57852851aa3c00f752ae756/REPRODUCING.md) provide a POSIX launcher. Keep Python assertions enabled.

~~~sh
python3 -B reproduce.py --records
python3 -B reproduce.py --full --plan
python3 -B reproduce.py --full --jobs 3
~~~

For a shorter run, `--terminal` reuses the stored rank tables. The archive, table generators and logs belong to the upstream project. This repository does not vendor them.

## Scope of the local comparison

The local run used Python 3.13.1 and MinGW-w64 GCC 16.1.0. It ran the stages separately on Windows. It checked the manifest and recorded coverage, unpacked all 12 archive levels, ran the data audit, repeated the terminal computations and rebuilt the relevant input tables and profiles. It used the supplement's widened intermediate products. The optional undefined-behaviour sanitizer run was outside this replay.

| Girth | Comparison |
| --- | --- |
| 2–6 | Elementary entries at 2 and 3, ordinary growth checks at 4–6 |
| 7–25 | Replayed the given subdivision trees. Totals were 111,467 rectangles and 54,241 closed boxes |
| 26–92 | Eight weighted final comparisons, two preliminary comparisons and 59 further girths. Every final margin was positive |
| 93–499 | All 407 output rows agreed. The least margin was $1394187\cdot10^{-7}$ |
| 500 and up | The assertions in `check/large/analytic.py` passed |

The weighted runs had the following results. The table counts are raw inputs, before the pairwise merge at 30.

| Girth | Preliminary tables | Final tables | Minimum final margin in units of $10^{-9}$ |
| --- | ---: | ---: | ---: |
| 26 | 0 | 19 | 514003 |
| 27 | 0 | 12 | 3312721 |
| 28 | 0 | 22 | 1376128 |
| 29 | 10 | 11 | 2842819 |
| 30 | 10 | 20 | 3024936 |
| 31 | 0 | 11 | 1925983 |
| 32 | 0 | 10 | 13528756 |
| 34 | 0 | 14 | 553292 |

The preliminary margins at 29 and 30 were $-19254702$ and $-51284995$ in those units. They exceed the respective intermediate thresholds $-20000000$ and $-52000000$. Only the subsequent positive margins count toward the additive-one conclusion.

## Portability details

Some upstream checks compare text as bytes. The initial Windows runs at 26 and in the nested depth-3 replay failed on line endings. For those checks we normalized the generated CRLF to LF before comparison and ran them again. This includes both nested Python output comparisons in the depth-3 run. The C++ launcher used the supplied `wide-cxx` wrapper with binary standard output and a 32 MiB stack. The tree on disk containing the original release remained unchanged after the replay.

The local `check.coverage` comparison used the newly generated local, middle and large outputs and the analytic run. The SHA-256 digests after LF normalization are

| File | Digest |
| --- | --- |
| `check/coverage.csv` | `f847c6fb3c6dd73d2bd6a5cd8c0e37aeff5d2dcceb4daedf9a471a2cf0d240d4` |
| `check/large/results.txt` | `1df041998d536caf22d03e8462c573939e20cd6ded8601d6f13dd764fea59d43` |

The author describes the result as a proposed computer-assisted proof. Repeating a computation with the original program can repeat an error. The unrestricted exact ceiling would also require another step beyond the proposed bound.
