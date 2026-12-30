# Two finite bounds from slow layers

[Research map](../main.md) · [Basic estimates](growth.md) · [Formal proofs](../formal/README.md)

Throughout this note the graph is finite and nonempty, with girth at least $g$, positive vertex masses, and outgoing mass at least one at each vertex. Write $W$ for the total mass. Set

$$
G=g,\qquad K=G-25,\qquad H=\lceil g/2\rceil-25,\qquad c=1/2+1/G.
$$

We use the [initial estimates and compression lemma](growth.md). For $g\ge480$, the coefficients $K,H$ are valid at girths $g,\lceil g/2\rceil$ respectively and $c\ge1/(2-1/K)$.

We prove

$$
\begin{array}{ll}
W>(g-1)\left(1-\frac1{g-25}-\frac{192}{(g-132)^2}\right)\ge g-2-\frac{400}g
& (g\ge480),\\[5pt]
W> g-2+\frac1{32000}
& (g\ge10^7).
\end{array}
$$

In the unweighted setting give each vertex mass $1/r$, where $r$ is the minimum outdegree. The second bound gives the additive-one target in the indicated range. Neither statement proves the full conjecture. These arguments use no numerical certificates.

## 1. A transition estimate

Let $P$ consist of an initial segment of consecutive levels. All edges rise at most one level. Write $B,A,Q$ for its last one, two and three levels respectively, including earlier levels when fewer than three levels are available. All rows except those in $B$ send at least one into $P$. Rows in $B$ send at least $\delta$ there. Assume $P\setminus B$ is nonempty. For $0<\theta\le1$ and $\rho>0$ with $\rho+|B|/K\le\delta$, we have

$$
H\le c|P|+|Q|+|A|/\theta+
       (|B|-1+\theta)_+/\rho . \tag{1}
$$

Indeed trim $\min(|B|,1-\theta)$ from $B$ by the ordering argument in [Growth estimates](growth.md#1-two-preliminary-bounds). The preceding level still sends at least $\theta$, and each surviving top row sends at least $\rho$. Mark both of the last levels and apply compression, counting the base rate $c$ everywhere, an extra one on $Q$, another $1/\theta$ on $A$ and another $1/\rho$ on the retained part of $B$. These rates suffice also if a row bound exceeds one.

Here is a version for trial lower bounds. Suppose the segment through level $j$ has mass $b_j$ and we know $b_j\ge\beta_j$. Put $v=b_j-\beta_j$. Assume

$$
|B|\le1+v,\qquad |A|\le2+v,
\qquad c b_j+|Q|+2L < H\quad\text{whenever }v<1.
$$

Take $L\ge3$, $\theta=3/L$, $\epsilon=3/L^2$, $t=1/K+\epsilon$. If the whole unit from each row in $B$ is available through the next level, then

$$
b_{j+1}\ge \beta_j+1-t . \tag{2}
$$

Otherwise $0\le v<1$, and $\delta=1-(b_{j+1}-b_j)>v+t$. We can use $\rho=v/2+\epsilon$ in (1), since $K\ge2$. The last two terms in (1) are bounded by $3/\theta=L$ and $(v+\theta)/(v/2+\epsilon)\le L$, a contradiction.

## 2. Ordinary balls

Use $L=(G-132)/8$, giving $t=1/K+192/(G-132)^2$. Write $b_j$ for the positive out-ball mass. Take $\beta_j=j(1-t)$. We claim $b_j\ge\beta_j$ through radius $n=\lfloor g/2\rfloor$. The first two steps use $b_1\ge1$ and $b_2\ge b_1+1-b_1/K\ge2-1/K$. At a first failure at $j+1$ with $j\ge2$, we have $v<1$ and $b_j\le G/2+1$. Subtract the trial bounds at preceding indices to get $|B|\le1+v$, $|A|\le2+v$, $|Q|\le3+v$. Since

$$
c b_j+|Q|+2L < G/4+2+4+(G-132)/4 < H,
$$

(2) is a contradiction. The same argument permits **any** trial sequence with $\beta_0=0$, successive increments at most one, the first two values justified separately, and larger increments than $1-t$ used only when already justified by graph information.

Put $m=\lfloor(g-1)/2\rfloor$. Averaging $b_m+b_n$ gives a strict upper bound of $W$ by [complementary balls](distance-layers.md). Thus $W>(G-1)(1-t)$. For the simpler estimate write $(G-1)t-1=24/K+3(G-1)/L^2$. For $G\ge480$, $K\ge 8G/9$ and $L\ge9G/100$, which bound this by $400/G$.

## 3. Starting a ball next to a prefix

For the rest of the proof suppose $G\ge10^7$. We first need a version of growth starting with an old set of mass $p\le G/32$. Let $S_0\subseteq S_1\subseteq\cdots$ be nested nonempty sets, $|S_0|=p$, $|S_1|\ge p+1$. Each vertex of $S_j$ sends at least one into $S_{j+1}$ and has no out-neighbour beyond $S_{j+1}$. This can be in a subgraph obtained by omitting some arcs. Write $z_j=|S_j|$. With $L'=G/16$, $t'=1/K+3/(L')^2$ we claim

$$
z_j\ge p+j(1-t')-8/G\qquad(1\le j\le n). \tag{3}
$$

First, if $z_2<p+2-8/G$, the top $S_1\setminus S_0$ has mass at most two and sends more than $8/G$ into $S_1$. The one-mark bound gives
$H\le(c+1)(p+2)+G/4$, impossible. This proves (3) at $j=2$. For later steps use (2) with $P=S_j$, $B=S_j\setminus S_{j-1}$, $A=S_j\setminus S_{j-2}$, $Q$ the last three levels including $S_0$ if $j=2$. At a first failure $v<1$ we have $|Q|\le p+4$, $z_j\le p+G/2+1$, so $cz_j+|Q|+2L'<H$. The bounds on $|A|,|B|$ follow by subtraction as before. The nonempty difference $P\setminus B$ contains $S_0$.

## 4. A slow layer forces growth from many vertices

Fix an ordinary root $x$. Let $F$ be its positive ball through $i$, with $2\le i< n$, $T$ the last layer and $Z$ the next layer. Suppose

$$
|F|\le G/35,\qquad |Z|\le 1-1/(2G).
$$

Every vertex of $F$ sends at least $1/(2G)$ into $F$, and vertices of $F\setminus T$ send their full unit there. Put $U=\{y\in F:|N(y)\cap F|\le1/16\}$. We have $U\subseteq T$ and $|U|\ge1/32$. Otherwise on $F\setminus U$ all rows send at least $1/32$, forcing $|F|\ge K/32>G/35$. The set $F\setminus U$ contains the nonempty first layer.

For every $y\in U$, applying Section 2 after scaling by $2G$ on the induced graph on $F$ gives at least $n(1-t)/(2G)$ mass reached internally by time $n$. For the exterior take $S_j=F\cup B_j^+(y)$. From $F$ keep only arcs into $S_1$, and multiply the mass on $S_1$ by $16/15$. Every row on $F$ retains the unit lower bound. Indeed the only lost neighbours lie in $Z\setminus N(y)$ of mass at most $1/16$, since $y$ covers at least $15/16$ of $Z$. Rows outside $F$ already satisfy the requirement, and the level condition holds. In the new weights $p=16|F|/15\le G/32$ and the first added level has mass at least one. Applying (3) and returning to the old weights loses at most $1/15$ on this first added level, since $|Z|\le1$. The two disjoint contributions give

$$
b_n(y)\ge \frac{n(1-t)}{2G}+n(1-t')-8/G-1/15
\ge n(1-t)+1/8. \tag{4}
$$

For the last comparison, $n\ge(G-1)/2$, $t\le 2/G$ and $t'-t\le768/G^2$ suffice.

## 5. Counting the gains

Define $X=\{y:b_n(y)\ge n(1-t)+1/8\}$. If $W>G$ the assertion already holds. If $|X|\ge G/1600$, then the average of $b_m+b_n$ is at least $(G-1)(1-t)+1/12800$. The simpler estimate in Section 2 and $G\ge10^7$ give the claimed strict bound.

Suppose $|X|<G/1600$. For an arbitrary root $x$ use the ordinary layers and let $F_j$ be the positive ball through $j$, so $F_0=\varnothing$. Put $J=\lfloor G/40\rfloor$ and for $j\ge2$ use

$$
\beta_j=j(1-t)+\frac{\min(j-2,J)-32|X\cap F_{j-1}|}{2G}.
$$

Take $\beta_0=0,\ \beta_1=1-t$. The increments are at most one, and the first two indices are justified by Section 2. If the increment out of $j\ge2$ is larger than $1-t$, then $j\le J+1$, $|X\cap(F_j\setminus F_{j-1})|<1/32$, and the increment is at most $1-1/(2G)$. If $b_j>G/35$, the next trial bound already holds since $\beta_{j+1}\le j+1\le J+2<G/35$. Otherwise (4) forces the next layer to have mass greater than $1-1/(2G)$, so the next trial bound holds again. All remaining steps follow from (2).

At radius $n$ this gives a uniform gain of at least $(J-32|X|)/(2G)>1/12800$ over $n(1-t)$. Use the ordinary lower bound at $m$ and average as before. In either case we obtain

$$
W>G-2-400/G+1/12800\ge G-2+1/32000 .
$$

This argument controls a positive constant beyond the additive-one threshold for a specified range of girths. The [asymptotic argument](asymptotic.md) seeks the sharp limiting constant by a different choice of roots.
