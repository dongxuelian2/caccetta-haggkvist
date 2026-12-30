# References

[Research map](../main.md)

1. L. Caccetta and R. Häggkvist. *On minimal digraphs with given girth*. Congressus Numerantium 21 (1978), 181–187. Original conjecture.
2. J. Shen. *On the Caccetta–Häggkvist conjecture*. Graphs and Combinatorics 18 (2002), 645–654. Additive bound $n/r+73$.
3. M. Liu. [An additive-four bound for directed girth](https://hexagonmath.org/2612.04285v2). Preprint, version 2, 19 December 2026. Counts present and missing arcs between consecutive distance layers to obtain $\lfloor n/r\rfloor+4$.
4. H. Arendacz, A. Grzesik, P. Kuc and W. W. Sikora. [Every digraph with minimum out-degree $r$ has a directed cycle of length at most $n/r+2.5$](https://hexagonmath.org/2612.04042v1). Preprint, version 1, 18 December 2026. Theorem 1.1 gives a weighted bound specializing to $n/r+5/2$.

5. J. Shen. [On the girth of digraphs](https://doi.org/10.1016/S0012-365X(99)00323-4). Discrete Mathematics 211 (2000), 167–181. Proves $g\le\max\{\lceil n/r\rceil,2r-2\}$ and hence the exact ceiling for $n\ge2r^2-3r+1$.
6. J. Li. [Directed Girth Within One of the Caccetta–Häggkvist Bound](https://hexagonmath.org/pdf/2612.09243v1). Preprint, version 1, 27 December 2026. Proposed computer-assisted proof of the additive-one bound for all $n,r$. See the [supplement](https://github.com/junruli2000/directed-girth-checks) and our [reproduction notes](LI-REPLAY.md).

The December results are stated as reported by the authors. The reproduction notes concern the last paper only. They record a numerical replay and its limitations. The [Lean project](../formal/README.md) derives its own restricted results from the graph hypotheses. It uses ideas from the growth and deletion arguments of Arendacz, Grzesik, Kuc and Sikora and of Li. It does not take their bounds as premises. The [proof of the subquadratic condition](../research/bounded.md) indicates exactly where the weighted estimates enter the two counts.
