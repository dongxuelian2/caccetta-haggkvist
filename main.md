# Research map

[Overview](README.md) · [References](docs/REFERENCES.md)

## Two thresholds

For an integer $m$, the inequality $\lceil x\rceil\ge m$ holds exactly when $x>m-1$. Hence the strict inequalities below also cover $r\mid n$.

| Goal | Cycle length | Order of the graph |
| --- | --- | --- |
| Full conjecture | $g\le\lceil n/r\rceil$ | $n>(g-1)r$ |
| Additive one | $g\le\lceil n/r\rceil+1$ | $n>(g-2)r$ |

For background see the [literature](docs/REFERENCES.md) and the [replay of Li's additive-one computations](docs/LI-REPLAY.md). The results below are organized by what can be checked in the present repository.

## Results proved in Lean

For the proof notes we use $N$ for the order so that $m,n$ can denote the complementary radii. Write $q=\lceil N/r\rceil$.

| Scope | Result | Proof |
| --- | --- | --- |
| $g\ge10^{384},\ r^{32}\le3^{32}g^{33}$ | $N>(g-1)r$ | [Two counts of ancestors](research/bounded.md) |
| $q+1\ge10^{384},\ r^{32}\le3^{32}(q+1)^{33}$ | A simple cycle of length at most $q$ | [Polynomial.lean](formal/CH/Polynomial.lean) |
| $q+1\ge10^{384},\ r^{65}\le3^{32}N^{33}$ | A simple cycle of length at most $q$ | [Chinese proof](output/pdf/subquadratic-zh.pdf) |
| $g\ge10^7,\ 5r\le6g$ | $N>(g-1)r$ | [Counting ancestors](research/reverse.md) |
| $q\ge9\,999\,999,\ 5r\le6(q+1)$ | A simple cycle of length at most $q$ | [Reverse.lean](formal/CH/Reverse.lean) |
| $g\ge480,\ r\le g$ | $N>(g-1)r$ | [Integer layers and common exits](research/sparse.md) |
| $q\ge479,\ r\le q+1$ | A simple cycle of length at most $q$ | [Sparse.lean](formal/CH/Sparse.lean) |
| $g\ge480$ | $N/r>g-2-400/g$ | [Growth through half the girth](research/finite.md#2-ordinary-balls) |
| $g\ge10^7$ | $N/r>g-2+1/32000$ | [Counting slow layers](research/finite.md#5-counting-the-gains) |
| $q\ge9\,999\,998$ | A simple cycle of length at most $q+1$ | [Cycles.lean](formal/CH/Cycles.lean) |

The last margin also proves the exact ceiling for $\lfloor N/r\rfloor\ge9\,999\,998$ and $0<N\bmod r\le r/32000$. The [Chinese proof](output/pdf/finite-bounds-zh.pdf) works through both finite results. The [paper on counting ancestors](output/pdf/reverse-count-zh.pdf) explains the wider exact range. For the definitions, full theorem statements and build commands see the [Lean guide](formal/README.md).

Shen's order condition $N\ge2r^2-3r+1$ and the condition $N>\max(478,r-2)r$ here are both sufficient. For example, when $r=1000$, the latter covers $N=1\,000\,000$. The reverse count gives a sufficient quadratic threshold with leading coefficient $5/6$ for large $r$. For example, take $r=12\,000\,000$ and $N=9\,999\,999r$. The resulting $q=9\,999\,999$ gives equality in $5r\le6(q+1)$, which the [formal statement](formal/CH/Reverse.lean) includes. At the much higher threshold $q+1\ge10^{384}$, the order condition $N\ge 3^{-32/33} r^{65/33}$ has exponent strictly below two. For instance $q=10^{384}$ and $r=10^{396}$ give $N=qr=r^{65/33}$ and $N/r^2=10^{-12}$. No priority claim is intended.

## Research drafts

A [second approach](research/three-halves.md) proposes $N/r\ge g-1-O(g^{-1/2})$ uniformly in $r$, and $N>(g-1)r$ for $r\le c g^{3/2}$ at large $g$ with a sufficiently small absolute $c>0$. Its [small-outdegree lemma](research/cheapest.md) estimates the sum of the cheapest $(g-1)D$ rows in a graph of minimum outdegree $D$. The two arguments remain drafts. [Copies](formal/CH/Copies.lean) and [Discount](formal/CH/Discount.lean) check the initial integer-weight and sampling steps.

The [draft](research/asymptotic.md) argues that $N/r>g-1-g^{-1/34}$ for all sufficiently large $g$, uniformly in $r$. Its ingredients are [weighted growth](research/growth.md), [growth close to the girth](research/end-growth.md), and [simultaneous control of both directions](research/incoming.md). Only some parts of the argument have been checked in Lean. The [Chinese paper](output/pdf/directed-girth-zh.pdf) is also available.

## A reduction by matrix interpolation

For $k=g-1$, an $N$-vertex graph of minimum outdegree $r$ and girth at least $g$ gives a real linear map from $r$ by $r$ matrices to $(N-r)$ by $(N-r)$ matrices. It negates traces of arbitrary ordered products of lengths one through $k$. The [proof](research/trace.md) explains why a non-strict lower bound $(k-1)r$ on the output size would suffice. The reduction is [verified in Lean](formal/CH/TraceReduction.lean). The dimension question is open here for $k\ge3$. A [rational example](formal/CH/TraceExample.lean) rules out asking for a strict bound from the trace identities alone.

## The remaining question

The [distance-layer argument](research/distance-layers.md) gives an upper bound for the sum of two average reachability counts at complementary radii. For the exact result we need the sum to reach $(g-1)r$ at some split, under the counterexample assumption. In the range $r<g$ covered above every root has the required lower bounds at the two central radii. At $r=g$ an individual ball can fall short. The proof in that case controls the sum over all roots by exchanging the two endpoints of a path.

For a general argument one can restrict to a smallest counterexample to the full conjecture. It is strongly connected, since a proper sink component retains all outgoing arcs of its vertices and has girth at least $g$. We can also retain just $r$ outgoing arcs at every vertex. Deleting arcs cannot shorten a cycle, so the resulting graph is still a counterexample of minimum order. Recompute its girth before using the distance layers.

For $r>g$, a last layer can contain both a shortest cycle and other vertices. The common-exit conclusion used at the boundary can then fail. For $r\le6g/5$ with large $g$, enough vertices of the layer still have common exits to restart the argument three times. At $r\ge2g$ even a layer of size $r$ can have minimum internal outdegree two. The estimate on the number of vertices with a single internal neighbour then becomes ineffective. The [polynomial argument](research/bounded.md) uses the largest deficit $d$ at eligible positions, proves a strict lower bound of $(g-1)d+1$ on the number of low rows and forces a pair of positions with the same deficit. For unrestricted $r/g$ we lack the corresponding bound on low rows and the short paths from earlier layers to rows of degree $d$. The asymptotic estimate would still permit $N=(g-1)r$, and a proof for every graph must also handle the triangle case $g=4$.
