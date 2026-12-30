# Growth up to a radius of $g-o(g)$

[Research map](../main.md) · [Preliminary estimates](growth.md) · [Incoming balls](incoming.md) · [Asymptotic bound](asymptotic.md)

Use the notation and lemmas of [Growth estimates](growth.md). All limits are along sequences with $g\to\infty$. Here we need the lower bounds to within $O(1/s)$ even at a radius $L=g-1-s$ where

$$
s\to\infty,\qquad s/g\to0.
$$

The two order estimates we use are $K=g-25$ at girth $g$ and $H=\lceil g/2\rceil-25$ at girth $\lceil g/2\rceil$. Recall $D=2-1/K$.

## 1. Two kinds of initial data

All vertices send mass one. For (A) on an ordinary list, it is enough for every vertex to send at least one. We work with a root $x$ and one of the following lists of levels.

* **Ordinary list.** Take the ordinary directed distance layers $Z_i$ of $x$, omitting $x$ itself. One may specify a single index $1\le k\le g/4$ and a number $0\le a\le1$ such that $b_k(x)\ge k+a$. Without a specified index use $k=1,a=0$.
* **List outside a set.** Let $S$ contain $x$, have bounded mass, and have all its vertices sending at least a fixed $c>0$ into $S\cup N(x)$. Use $S$ as a first, marked level before the $Z_i$. Put $Z_1=N(x)\setminus S$, and form $Z_{i+1}$ from the out-neighbours of $Z_i$ by excluding $S$ and all $Z_1,\ldots,Z_i$. Put $\alpha=|N(x)\cap S|$. In this case $|Z_1|=1-\alpha>0$ for large $g$, since some vertex of $S$ sends at most $|S|/K$ into $S$.

Write $\lambda_i=|Z_i|$, $z_i=\sum_{j=1}^i\lambda_j$, and

$$
d_i=\min\{1,g(1-\lambda_{i+1})_+\}.
$$

All $Z_i$ are disjoint, and $z_i\le b_i(x)$, with equality in the ordinary case. For ordinary levels, an arc back to the omitted root is impossible at the indices in use. Rows on $Z_j$ send their whole unit into the list through $Z_{j+1}$.

**Growth estimate.** In the two cases, respectively,

$$
\begin{aligned}
b_L(x)&\ge L+a-\frac1g\sum_{i=k}^{L-1}d_i-O(1/s),\\
z_L&\ge L-\alpha-\frac1g\sum_{i=1}^{L-1}d_i-O(1/s).
\end{aligned} \tag{A}
$$

If $b_L(x)\le L+1$, both lists also satisfy

$$
z_i=i+O(1)\quad(1\le i\le L),\qquad
\sum_{1\le i\le L}|\lambda_i-1|=O(\log g)
\tag{B}
$$

uniformly. Constants can depend on the bounds for $|S|,1/c$. Integer indices in sums are understood.

## 2. Proof of (A)

Here are details of the induction at the far end of the list. We maintain trial lower bounds $\beta_i$ on $z_i$. Take $\beta_1=1$ for ordinary lists, and $\beta_1=\lambda_1$ outside a set. At an index $k$ specified in the ordinary case, raise the trial bound there to $k+a$ if needed. This uses the assumed inequality at $k$. All trial bounds are at most $i+O(1)$ and all successive increases are bounded by a constant. These assertions also follow directly from the increments below.

At the step out of $j$, use the larger of the actual increment capped at one and

$$
1-\frac1g-\frac{B}{(g-j)^2} \tag{C}
$$

for a sufficiently large fixed $B$. Exceptions at $j=1$ and the step out of a raised bound at $k$ may use $1-B_0/g$ in place of (C), for a fixed sufficiently large $B_0$. The exceptions have $j\le g/4$. The cost of all the error terms beyond $d_j/g$ is $O(1/g)+O(1/s)=o(1)$, since $\sum_{u\ge s}u^{-2}=O(1/s)$. The trial bounds are thus at least $i-3$ for large $g$, and all bounds on their jumps can be taken independently of the eventual fixed $B,B_0$.

Suppose an increment fails at $j+1$ and write $r'=z_j-\beta_j$. Necessarily $0\le r'<1$. The top $Z_j$ has mass at most $1+r'$ except at a raised bound, where it is still bounded. The few preceding layers are bounded by subtracting their earlier trial bounds from $z_j$. In the outside case $S$ and its neighbour are bounded as well.

Every vertex of the top sends at least $\delta=1-\lambda_{j+1}$ into the list through $Z_j$. At an exceptional step $\delta>B_0/g$. The layer inequality of [Section 2](growth.md#2-a-layer-inequality) gives

$$
H\le (j+O(1))/D+O(1)+O(1)g/B_0.
$$

The bounded contributions include $S$ if present. Since $j\le g/4$ this is impossible for large fixed $B_0$.

At a remaining step put $u=g-j\ge s$ and choose $\theta=A/u$ with $A$ fixed, so $0<\theta<1$ for large $g$. Failure implies
$\delta>r'+1/g+B/u^2$. Delete mass $f=\min(\lambda_j,1-\theta)$ in $Z_j$ by the trimming lemma. The preceding level retains outgoing mass at least $\theta$. Each remaining top vertex retains at least

$$
\delta-\lambda_j/K>r'/2+(B-50)/u^2,
$$

using $\lambda_j\le1+r'$ and $1/K\le1/g+50/g^2$ for large $g$. The remaining top has mass at most $r'+\theta$. The list is nonempty since $j\ge2$ and $Z_1$ was nonempty. Mark the preceding level and keep the old mark, if present. Section 2 of the preliminary estimates gives a fixed constant $C_0$ such that

$$
\begin{aligned}
g/2-25\le H
&\le j/2+C_0+C_0/\theta+
       \frac{r'+\theta}{r'/2+(B-50)/u^2}\\
&\le j/2+C_0+2+
       \left(\frac{C_0}{A}+\frac{A}{B-50}\right)u.
\end{aligned}
$$

Indeed the unmarked contribution is at most $(j+O(1))/D=j/2+O(1)$, and only bounded layer masses take the additional multiplier $1/\theta$. Take $A$ large enough, then $B$ large enough, that the coefficient of $u$ is below $1/4$. This contradicts $u\ge s\to\infty$.

This proves all the trial bounds. At each ordinary step the actual increment capped at one, or (C), loses at most $d_j/g+B/(g-j)^2$ from one. Summing from the specified starting bound proves (A).

## 3. Proof of (B)

The lower estimates follow from the same induction. For the upper bound, suppose $z_p\ge p+6$ for some $p\le L$. Raise the trial bound at $p$ to $p+6$ and omit any later optional raise. Use an exceptional increment $1-B_1/(g-p)$ out of $p$ if $p<L$. A failure at that step would have $\delta>B_1/(g-p)$ with bounded top and adjacent masses. The crude estimate now reads

$$
g/2-25\le p/2+O(1)+O(1)(g-p)/B_1.
$$

It fails for large fixed $B_1$ since $g-p\ge s$. All later steps (C) work with enlarged fixed constants, as their adjacent layer bounds are still absolute for the given initial data. We get $z_L\ge L+6-1-o(1)>L+1$, impossible. This proves the first part of (B), including boundedness of all level masses.

Finally if $1\le i<L$ and $\lambda_{i+1}<1$, use the original list through $Z_i$ with top outgoing mass at least $1-\lambda_{i+1}$. The layer inequality gives

$$
g/2-25\le i/2+O(1)+O(1)/(1-\lambda_{i+1}).
$$

Hence $(1-\lambda_{i+1})_+=O(1/(g-i))$. The possible first-layer loss is bounded. Since the sum of the signed differences is bounded, the positive parts have sum $O(\log g)$ too. This proves (B).



## 4. Two estimates with varying parameters

We record the dependence needed in the sequel. Write

$$
\gamma=g^{-1/34},\qquad \nu=\gamma^{37/2},\qquad
Q=\lceil\gamma^{-15}\rceil,
$$

and use $m,n$ from the growth note. Put $C(w)=b_m(w)+b_n(w)-(g-2)$ and $C_+=\max(C,0)$.

**Upper control.** If $C_+(w)\le Q$ then $b_j(w)\le j+C_+(w)+O(1)$ for $1\le j\le n$, with an absolute constant. To see this, raise an ordinary trial bound at $p\le n$ to $p+C_+(w)+B_2$ whenever possible, with an absolute $B_2$ to be chosen. Through $n$ the gap in the crude layer inequality is at least $g/4-O(Q+B_2)$. At the first three steps after the raise, a first failure has top and preceding layer masses $O(Q+B_2+1)$, so use increments $1-O((Q+B_2+1)/g)$. At every later step the top at a first failure has mass at most two and the preceding layer has mass at most three by subtraction of the trial bounds. Hence the crude increment $1-C_1/g$ works with an absolute $C_1$ independent of $B_2$. The same argument works before the raise. This gives $b_n(w)\ge n+C_+(w)+B_2-C_1-o(1)$, while $b_m(w)\ge m-1$ by the preliminary estimates. A large enough fixed $B_2$ makes this impossible.

**Appending a short list.** Suppose a prefix of total mass at most $g-\gamma g/64$ has bounded masses at its last three levels and at a bounded number of marked levels and their neighbours. Suppose the row bounds on marks, counting the next level if present, are at least $\nu/2$. All other rows before the last send one. Append disjoint fresh levels, disjoint also from the prefix, with first mass $t\in(0,1]$. Require the combined list to satisfy the row bounds and the one-level advance condition, allowing a subset of the arcs to be retained. Let $z_j$ be the mass of the first $j$ fresh levels. For $1\le j\le\gamma g/128$ its cumulative mass satisfies

$$
z_j\ge t+j-1-j/g-O(1/(\gamma g)). \tag{C1}
$$

If at some $p\le j$ we also have $z_p\ge p-\omega$ with $0\le\omega\le1$, then

$$
z_j\ge j-\omega-(j-p)/g-O(1/(\gamma g)). \tag{C2}
$$

Here the constants depend only on the fixed mass and mark-count bounds. Indeed run the proof of (A), raising the trial bound to $p-\omega$ if beneficial. In place of $g-i$ at each step use the common lower bound $u=\gamma g/128$ on the gap from $g$ of the prefix mass plus the fresh index. In the upper bounds for $H$ replace $i/2$ by half the prefix mass plus $i/2$. The bounded marked levels and their neighbours now cost an extra $O(1/\nu)=o(u)$. At the initial step and out of the raise the crude increment $1-B_1/u$ works. At all other steps the deletion with $\theta=A/u$ works with the same argument. The additional multiplier on a level affected by two rules is at most their sum. The error is $O(1/u+j/u^2)=O(1/(\gamma g))$. This proves both claims.
