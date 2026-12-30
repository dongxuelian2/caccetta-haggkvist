# Complementary distance layers

[Research map](../main.md)

Let $B_k^+(v)$ contain the vertices reachable from $v$ in at most $k$ steps, including $v$. Define $B_k^-(v)$ by reversing all arcs. Write

$$
F(k)=\frac1n\sum_v (|B_k^+(v)|-1).
$$

## An upper bound by double counting

For nonnegative integers $i+j=g-1$,

$$
F(i)+F(j)\le n-1.
$$

Indeed, a vertex other than $v$ in both $B_i^+(v)$ and $B_j^-(v)$ would give a positive closed walk of length at most $g-1$. Such a walk contains a directed cycle, contradicting the definition of $g$. The two balls therefore intersect only at $v$. Sum their sizes over all roots and use

$$
\sum_v |B_j^-(v)|=\sum_v |B_j^+(v)|,
$$

since both sums count ordered pairs at directed distance at most $j$.

## What lower bounds suffice

Set $\Delta(k)=kr-F(k)$. If some complementary pair satisfies

$$
\Delta(i)+\Delta(g-1-i)\le r,
$$

then $n-1\ge (g-2)r$, proving the additive-one target for this graph. Replacing $r$ on the right of the displayed inequality by zero would give the full conjecture for the graph.

A counterexample to the additive-one target would have $\Delta(i)+\Delta(g-1-i)\ge r+1$ for **every** split. Can this simultaneous deficit be excluded in a minimum-order counterexample? The [finite estimates](finite.md) exclude this simultaneous deficit for $g\ge10^7$. The [integer argument](sparse.md) gives the stronger zero threshold at the central split for a putative counterexample when $g\ge480$ and $r\le g$.

A [stationary-distribution variant](stationary.md) of the proposed lower bound already fails at complementary radii one and two. The example is outregular and uses only 288 vertices.

## Sharp example

In the circular construction from the [overview](../README.md), the nonzero forward displacements reachable within $k$ steps are exactly $1,\ldots,kr$ for $0\le k\le g-1$, since $(g-1)r<n$. Thus $\Delta(k)=0$ throughout this range. When $n=(g-1)r+1$, every split attains the upper bound.
