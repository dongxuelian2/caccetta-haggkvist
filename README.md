# The Caccetta–Häggkvist conjecture

How short a directed cycle must exist if every vertex has at least $r$ outgoing neighbours?

Let $D$ be a finite loopless simple digraph on $n$ vertices, with minimum outdegree $r\ge 1$ and directed girth $g$. Opposite arcs are allowed. The conjecture states that

$$
g\le \left\lceil \frac nr\right\rceil.
$$

This bound is sharp. On the residues modulo $n$, draw arcs from each $x$ to $x+1,\ldots,x+r$ for $1\le r<n$. A closed walk must advance by a positive multiple of $n$. Taking steps of size $r$ followed by the remaining positive step of size at most $r$ gives a shortest cycle.

The first target is **one extra step** for all $n$ and $r$, or equivalently $n>(g-2)r$. Both this target and the full conjecture are open in this project.

[Research map](main.md) · [Distance layers](research/distance-layers.md) · [References](docs/REFERENCES.md)
