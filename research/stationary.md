# Why the stationary average alone falls short

[Research map](../main.md) · [Distance layers](distance-layers.md)

This is a counterexample to an auxiliary inequality. The graph satisfies the Caccetta–Häggkvist conjecture.

For a strongly connected $r$-outregular digraph of order $N$, take $X,Y$ independently with the stationary distribution $\pi$ of the walk that chooses a uniform out-neighbour. Write $s_i=\Pr(\operatorname{dist}(X,Y)=i)$. If the directed girth is at least four, then
$$
 2s_1+s_2\le1-\sum_v\pi_v^2<1.
$$
Indeed the three events $X\to Y$, $Y\to X$ and $\operatorname{dist}(X,Y)=2$ are pairwise disjoint. Also $s_1=r\sum_v\pi_v^2\ge r/N$ by stationarity. A tempting next step would be
$$
                     2s_1+s_2\stackrel{?}{\ge}3r/N .
$$
This would settle the triangle case. The following example shows why this approach needs another hypothesis.

## Construction

Use four parts $X_0,X_1,X_2,X_3$ of sizes $5,5,4,4$. Include every edge from a part to the next, cyclically. Inside each of $X_1,X_2$ add one directed cycle through all its vertices. There are no other edges. This gives a graph $B$ of order $18$, outdegree $5$ and girth four.

Let $C$ be the directed four-cycle. In $C[H]$ replace each vertex by a copy of $H$, using every arc from one copy to the next. Take $G=C[C[B]]$. A cycle that leaves a copy must use at least four arcs between copies. The graph is strongly connected and
$$
             N=288,\qquad r=72+18+5=95,\qquad g=4=\lceil N/r\rceil.
$$

## Exact calculation

For $B$ let $M_{ij}$ be the number of first out-neighbours in $X_j$ of one vertex of $X_i$. Define $L_{ij}$ using exact distance two. Write $D=\operatorname{diag}(5,5,4,4)$. Directly,
$$
 M=\begin{pmatrix}0&5&0&0\\0&1&4&0\\0&0&1&4\\5&0&0&0\end{pmatrix},
 \qquad
 L=\begin{pmatrix}0&0&4&0\\0&1&0&4\\5&0&1&0\\0&5&0&0\end{pmatrix}.
$$

All sixteen copies of $B$ have equal stationary mass by symmetry. Conditional on one copy, the four part masses form a column $p$. Each part is uniform within itself. Of the $95$ choices at a vertex, $90$ leave that copy and their destinations are uniform within the receiving copy. Consequently
$$
 (95I-M^\mathsf{T})p=5D\mathbf{1},\qquad
 p=\frac1{8055}(2213,2260,1810,1772)^\mathsf{T}.
$$
Substitution verifies the equation and the normalization. Conditional on both vertices being in the same copy, the contribution to twice the first plus the second probability is
$$
 x=p^\mathsf{T}(2M+L)D^{-1}p
   =\frac{53983607}{64883025}
   =\frac56-\frac{171161}{129766050}.
$$
Outside that copy every vertex has five whole copies at distance one and five whole copies at distance two. Thus
$$
        2s_1+s_2-\frac{3r}{N}
        =\frac{15+x}{16}-\frac{285}{288}
        =-\frac{171161}{2076256800}<0.
$$
This example has a visible decomposition into copies. Any proof using a minimum counterexample can exploit that extra restriction, which the averaging inequality by itself ignores.
