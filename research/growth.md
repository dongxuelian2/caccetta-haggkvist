# Growth estimates for long directed girth

[Research map](../main.md) · [End growth](end-growth.md) · [Asymptotic bound](asymptotic.md)

All graphs below are finite. A vertex has positive mass, and the mass of a set $X$ is denoted by $|X|$. Girth at least $g$ includes the acyclic case. The neighbourhood $N(v)$ is open and directed outwards. A positive closed walk contains a cycle of no greater length.

We will need uniform estimates as $g\to\infty$, allowing the graph, its order, and all masses to vary. The proofs below are included to avoid any numerical certificate dependency. The deletion and shortcut arguments are adaptations of [Li, Sections 5–6](https://hexagonmath.org/pdf/2612.09243v1), building on [Arendacz, Grzesik, Kuc and Sikora](https://hexagonmath.org/pdf/2612.04042v1). The purpose of the estimates here is to handle a bounded number of exceptional layers and prepare for radii very close to the girth.

## 1. Two preliminary bounds

Say $K$ is valid at $g$ if every graph of girth at least $g$ with all outgoing masses at least $a>0$ has total mass at least $Ka$. This applies also to any nonempty induced graph under any positive weighting. In particular some vertex of any nonempty set of mass $b$ sends at most $b/K$ into it.

Write $b_j(v)$ for the mass at distances $1,\dots,j$, excluding $v$. Write $b_j^-(v)$ for the reverse quantity. For $i+j\le g-1$ we have

$$
b_i(v)+b_j^-(v)+| \{v\} |\le |V|.
$$

The mean over roots sampled proportional to their mass has $\mathbb E b_j^-=\mathbb E b_j$ by exchanging the endpoints. In particular, with $m=\lfloor(g-1)/2\rfloor$ and $n=\lfloor g/2\rfloor$,

$$
\mathbb E(b_m+b_n)<|V|. \tag{1}
$$

**Initial estimate.** For $g\ge40$, $K=5g/8$ is valid. Otherwise take a counterexample of least order with outgoing masses at least one and total mass below $K$. On each proper nonempty subset some vertex sends at most its mass divided by $K$ into the subset, by minimality. Apply this to the positive ball through $i\le m$. The next layer has mass at least $1-b_i/K$ since the root is excluded and no short walk can return to it. Starting at $b_1\ge1$ gives

$$
b_i\ge K(1-q^i),\qquad q=1-1/K.
$$

To see that $q^m\le 1/2$ without asymptotic notation, use
$q^{-m}\ge(1+1/K)^m\ge1+m/K+m(m-1)/(2K^2)\ge 2$.
Indeed $m\ge19g/40$ and $m-1\ge18g/40$. Now (1) implies $W>K$, a contradiction.

**Trimming a level.** Suppose $K>0$ is valid and $T$ has mass $b$. For any $0\le f\le b$ one can remove mass $f$ from $T$ so that every vertex with any mass left in $T$ loses at most $b/K$ outgoing mass to the removal. The numerator is the **initial** mass $b$. This weaker version suffices here and has a direct finite proof.

Order the vertices of $T$ by repeatedly taking a vertex that sends at most the current mass divided by $K$ into the current set, then taking it out of that set. Retain the first $b-f$ units of mass in this order, retaining only part of the last vertex if necessary. All the removed mass lies in the set that was still present when any retained vertex was chosen. The stated bound follows. Splitting a vertex into independent copies with identical incidences cannot reduce the girth.

## 2. A layer inequality

Consider a nonempty graph on levels $1,\ldots,j$ with arcs going up by at most one level and possibly down arbitrarily far. Empty levels are allowed. All vertices below level $j$ have outgoing mass at least one, except on a set $E$ of marked lower levels. On level $e\in E$ the lower bound is $c_e\in(0,1]$. On top it is $\rho\in(0,1]$. All bounds here count arcs in the graph under consideration.

Let $K>1$ be valid at $g$ and $H$ valid at $\lceil g/2\rceil$. Set $D=2-1/K$. Assign each level a multiplier by the following rules, always taking the larger multiplier when rules overlap.

* Start with $1/D$ everywhere.
* Use at least one on $j-1,j$ and on $e-1,e,e+1$ for $e\in E$.
* Use at least $1/c_e$ on $e,e+1$ and at least $1/\rho$ on $j$.

Ignore nonexistent levels. If the original graph has girth at least $g$, **the sum of the multiplied masses is at least $H$**.

Count the top as a mark too, and let $p(v)$ be the number of marks at or below $v$. On the same vertex set give each vertex its multiplied mass. Include an auxiliary arc $xy$ whenever there is a positive original walk of length at most $2+p(x)-p(y)$ from $x$ to $y$. Telescope around a cycle. The auxiliary girth is at least $\lceil g/2\rceil$, and in particular there is no loop for $g>2$.

Every original arc is present since it increases $p$ by at most one. The auxiliary graph also contains all two-step walks through a vertex of multiplier $1/D$, since neither step can increase $p$. If a vertex has an original out-neighbour of smaller potential, it inherits every auxiliary out-neighbour of that vertex by prepending the arc. So it suffices to check rows having no original arc to smaller potential.

Such a top vertex only uses the top, and such a marked vertex only uses its own and the next level. Their outgoing mass is at least one after multiplication. For any other row let $X$ be its original out-neighbours of multiplier $1/D$ and put $a=|X|$. When $X$ is empty the direct arcs suffice. Otherwise some $v\in X$ sends at most $a/K$ into $X$, and its full outgoing mass is at least one. Thus $X\cup N(v)$ has mass at least $a+1-a/K$. The original neighbours outside $X$ give an additional multiplier of at least $1-1/D$ on mass at least $1-a$. The outgoing mass is at least

$$
\frac{a+1-a/K}{D}+(1-1/D)(1-a)=1.
$$

The order bound $H$ proves the claim. This is formalized in [Layers.lean](../formal/CH/Layers.lean).

A useful special case will have just a small set $B$ of exceptional vertices with outgoing mass at least $c$, and a small set $A$ containing all senders into $B$ from outside $B$. Give $B$ the top level, $A$ the preceding level and everything else the bottom level. If all other vertices send at least one and the total mass is $W$, we have

$$
H\le W/D+|A|+|B|/c. \tag{2}
$$

## 3. From layer inequalities to ordinary growth

In an ordinary positive out-ball write $\lambda_i=b_i-b_{i-1}$. For $g\ge240$ we claim

$$
b_i\ge\beta_i=i(1-24/g)\qquad (0\le i\le n)
$$

whenever all outgoing masses are at least one. Use $K=5g/8$, $H=5\lceil g/2\rceil/8$ and $1/D\le1/2+1/g$. If the first failure is at $j+1$, then $1\le j<n$. Put $r'=b_j-\beta_j$ and $\delta=1-\lambda_{j+1}$. Then $0\le r'<1$ and $\delta>r'+24/g$. The prefix through $j$ has all outgoing masses at least one except on top, where they are at least $\delta$. Indeed the next layer contains every possible exit and an arc back to the root is forbidden. The top mass is at most $1+r'$. The last two levels together have mass at most $2+r'<3$ by the preceding lower bounds. Applying (2) gives

$$
5g/16\le H\le (1/2+1/g)(g/2+1)+3+\frac{1+r'}{r'+24/g}
<g/4+5+g/24\le5g/16,
$$

which is impossible. By (1) we have proved $W>(g-1)(1-24/g)>g-25$. See [Order.lean](../formal/CH/Order.lean) for an independent formal derivation from the graph hypotheses. For $g\ge480$ we may therefore use

$$
K=g-25,\qquad H=\lceil g/2\rceil-25.
$$

We also retain the preliminary estimates $b_i\ge i(1-24/g)$ up to $n$. In particular, if $W\le g$ and $C=b_m+b_n-(g-2)$, then $C\ge-24$ and (1) yields $\int\max(C,0)\,d\mu\le26W$.

The [next note](end-growth.md) uses the layer inequality and the trimming lemma to obtain a cumulative loss with leading coefficient one.
