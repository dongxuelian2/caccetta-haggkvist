# The Caccetta–Häggkvist conjecture

How short a directed cycle must exist if every vertex has at least $r$ outgoing neighbours?

Let $D$ be a finite loopless simple digraph on $n$ vertices, with minimum outdegree $r\ge 1$ and directed girth $g$. Opposite arcs are allowed. The conjecture states that

$$
g\le \left\lceil \frac nr\right\rceil.
$$

This bound is sharp. On the residues modulo $n$, draw arcs from each $x$ to $x+1,\ldots,x+r$ for $1\le r<n$. A closed walk must advance by a positive multiple of $n$. Taking steps of size $r$ followed by the remaining positive step of size at most $r$ gives a shortest cycle.

**The unrestricted conjecture remains open here.** The following results have [Lean proofs](formal/README.md). Write $q=\lceil n/r\rceil$.

* **A subquadratic sufficient condition.** If $q+1\ge10^{384}$ and $r^{32}\le 3^{32}(q+1)^{33}$, the conjectured bound holds. For the same range of $q$, the order condition $n\ge3^{-32/33}r^{65/33}$ suffices. The exponent is $2-1/33$. The [proof](research/bounded.md) counts ancestors twice, using a maximum loss over all allowed lists of layers. The [Lean statements](formal/CH/Polynomial.lean) include the very large numerical threshold.
* **Exact ceiling for large ratios.** If $q\ge9\,999\,999$ and $5r\le 6(q+1)$, the conjectured bound holds. The [reverse count](research/reverse.md) proves $n>(g-1)r$ for $g\ge10^7$ and $r\le 6g/5$. In particular, $n>9\,999\,998r$ and $6n>(5r-7)r$ suffice.
* **Exact ceiling at a smaller threshold.** If $n>478r$ and $n>r(r-2)$, the conjectured bound holds. The [proof](research/sparse.md) counts how often a distance layer can lose one vertex. The corresponding girth statement is $n>(g-1)r$ for $g\ge480$ and $r\le g$.
* **One extra step.** If $g\ge10^7$, then $n/r>g-2+1/32000$. This gives a cycle within one step of the conjecture whenever $\lceil n/r\rceil\ge9\,999\,998$. The [proof](research/finite.md) also gives $n/r>g-2-400/g$ for $g\ge480$.

The Chinese papers on [the subquadratic bound](output/pdf/subquadratic-zh.pdf), [counting ancestors](output/pdf/reverse-count-zh.pdf) and [the other finite bounds](output/pdf/finite-bounds-zh.pdf) include guides to the Lean statements.

## Research drafts

The [latest draft](research/three-halves.md) proposes a uniform error of order $g^{-1/2}$ below $g-1$ and the exact ceiling for $n\ge C r^{5/3}$ with a sufficiently large constant $C$. It relies on an [estimate for the sum of small outdegrees](research/cheapest.md). Both arguments still need independent review. The [earlier draft](research/asymptotic.md) and its [Chinese manuscript](output/pdf/directed-girth-zh.pdf) pursue a separate asymptotic argument.

The [matrix reduction](research/trace.md) gives a sufficient dimension inequality. Lean verifies the reduction and a counterexample to the strict version of the inequality. The proposed non-strict inequality remains open here.

## Related computations

The original first target is **one extra step** for all $n$ and $r$, or equivalently $n>(g-2)r$. Li's December 2026 preprint proposes a computer-assisted proof. We [replayed its numerical checks](docs/LI-REPLAY.md). The Lean proofs above are independent of those computations.

[Research map](main.md) · [Distance layers](research/distance-layers.md) · [References](docs/REFERENCES.md)
