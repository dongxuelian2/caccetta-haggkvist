# Research map

[Overview](README.md) · [References](docs/REFERENCES.md)

## Two thresholds

For an integer $m$, the inequality $\lceil x\rceil\ge m$ holds exactly when $x>m-1$. Hence the strict inequalities below also cover $r\mid n$.

| Goal | Cycle length | Order of the graph |
| --- | --- | --- |
| Full conjecture | $g\le\lceil n/r\rceil$ | $n>(g-1)r$ |
| Additive one | $g\le\lceil n/r\rceil+1$ | $n>(g-2)r$ |

The [December 2026 preprints](docs/REFERENCES.md) report bounds of $\lfloor n/r\rfloor+4$ and $n/r+5/2$. The latter implies $g\le\lceil n/r\rceil+2$. A bound of $n/r+2$ alone would still allow $g=n/r+2$ when $r$ divides $n$.

## First route

The [distance-layer argument](research/distance-layers.md) gives an upper bound for the sum of two average reachability counts at complementary radii. The missing step is a lower bound on that sum for at least one pair of radii.

A first test is to restrict to a smallest counterexample to the additive-one target. It is strongly connected, since a proper sink component retains all outgoing arcs of its vertices and has girth at least $g$. We can also retain just $r$ outgoing arcs at every vertex. Deleting arcs cannot shorten a cycle, so the resulting graph is still a counterexample of minimum order. Recompute its girth before using the distance layers.

The full conjecture remains the main question if this sufficient condition fails.
