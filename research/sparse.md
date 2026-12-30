# The exact ceiling for bounded outdegree relative to girth

[Research map](../main.md) · [Finite estimates](finite.md) · [Lean project](../formal/README.md)

Let $D$ be finite and nonempty, have girth at least $g\ge480$, and have minimum outdegree at least $r$.

**Claim.** If $1\le r\le g$, then $N>(g-1)r$. In particular the exact cycle bound $\lceil N/r\rceil$ follows if $N>478r$ and $N>(r-2)r$.

This note counts **vertices**. In the inequalities imported from the [growth](growth.md) and [finite](finite.md) notes assign each vertex mass $1/r$. Put $c=1/2+1/g$, $K=g-25$, $H=\lceil g/2\rceil-25$ and $n=\lfloor g/2\rfloor$.

## 1. Locating the only possible loss

Take nested sets $F_0=\varnothing,F_1,\ldots$ such that all arcs from $F_i$ end in $F_{i+1}$. For example take the positive balls of any vertex. Write $b_i=|F_i|$, $T_i=F_i\setminus F_{i-1}$. Suppose $b_1\ge\max(1,r-1)$, and $1\le j\le n$. Let $a$ be an integer with

$$
a\le jr,\qquad b_{j-k}\ge a-kr\quad(0\le k\le\min(3,j)).
$$

Suppose $b_{j+1}<a+r$. Put $v=b_j-a$, $B=T_j$, $Z=T_{j+1}$, and $\Delta=r-|Z|$. Then $0\le v<r$ and $\Delta\ge v+1$. All vertices of $B$ send at least $\Delta$ arcs into $F_j$. The last one, two and three layers have sizes at most $r+v,2r+v,3r+v$, respectively.

We claim that necessarily

$$
v=0,\qquad \Delta=1,\qquad r=g,\qquad |B|=g,
\qquad D[B]\text{ is a directed }g\text{-cycle}. \tag{1}
$$

Here are the details. Say $d$ is available if each nonempty subset of $B$ has a vertex sending at most $d$ arcs into that subset. Except in (1) we may take $d$ such that

$$
\Delta-d\ge1,\qquad (v+24)/(\Delta-d)\le25. \tag{2}
$$

Indeed, for $v=1,2$ we have $r+v<2K$, so $d=1$ is available by validity and integrality. For $v\ge3$ we have $r+v<3K$, so $d=2$ works. For $v=0$ and $\Delta\ge2$ take $d=1$. Finally for $v=0$ and $\Delta=1$ one can take $d=0$ unless there is a cycle in $B$. Since $|B|\le r\le g$, such a cycle must use all $g$ vertices, and any chord would give a shorter cycle.

If $j=1$, (2) is impossible since $F_j=B$ is nonempty. Otherwise use [the trimmed cut](finite.md#1-a-transition-estimate) with $\theta=24/g$ and $\rho=(\Delta-d)/r$. In trimming one can use the available $d/r$ as the loss allowance, by the very same removal ordering. It follows that

$$
\begin{aligned}
H
&\le c\, b_j/r+(3+v/r)+(2+v/r)g/24+
              (v+24r/g)/(\Delta-d)\\
&< g/4+2+4+g/8+25 < g/2-25,
\end{aligned}
$$

a contradiction. This proves (1).

In particular, for $r<g$, take the positive out-balls and $a=jr$ at a first failure. We obtain $b_i(x)\ge ir$ for every root through $n$. Averaging at the [complementary radii](distance-layers.md) proves the claim in this case. The proof in [DiscreteGrowth.lean](../formal/CH/DiscreteGrowth.lean) uses real-valued loss allowances for the same step.

## 2. A common set of exits

Assume (1). No vertex of $B$ has an arc into $F_{j-1}$. Indeed, if one does, then $j\ge2$. Keep just the 24 consecutive vertices of the cycle ending there. Each retained vertex sends at least one arc into the new prefix. The preceding layer still sends at least 24 arcs there. Apply the two-mark estimate directly with $\theta=24/g$ and $\rho=1/g$. The bound above now holds with the last term replaced by 24 and $v=0$, the same contradiction.

Consequently every vertex of $B$ sends one arc inside $B$ and sends to **all** of $Z$, since $|Z|=g-1$. Let $X$ consist of vertices on any directed $g$-cycle with a set of $g-1$ common out-neighbours disjoint from the cycle. Every vertex of $B$ belongs to $X$.

## 3. Accounting for all losses

Now $r=g$. For $1\le h\le n+1$ we have

$$
b_h\ge (h-1)r+b_* - \#\{1\le j<h: |T_j|=r,\ T_j\subseteq X\}, \tag{3}
$$

for any $b_*\in\{r-1,r\}$ with $b_1\ge b_*$. At a first failure take $a$ equal to the right side at $h-1$. Its increments are at most $r$, so Section 1 applies. But then $b_{h-1}=a$, the next layer has size $r-1$, and Section 2 forces the subtraction of one at that very step, a contradiction. Disjointness bounds the count by $|F_{h-1}\cap X|/r$, and also by $h-1$.

Write $b_h^+(x)$ for the number of vertices at positive distance at most $h$ from $x$. We claim

$$
b_h^+(x)\ge hr+(h-1)\mathbf 1_X(x)
       -\frac{|B^+_{h-1}(x)\cap X|}{r}, \tag{4}
$$

where the ball on the right excludes the root. Also $b_h^+(x)\ge hr$ for $x\in X$. For $x\notin X$, (4) follows directly from (3). For $x\in X$ choose a witnessing cycle $C$ and common exit set $Z$. Take $F_1=Z$ and $F_{i+1}=F_i\cup N^+(F_i)$ for $i\ge1$. Each $F_h$ is reached within $h$ steps from **every** vertex of $C$, so $F_h$ is disjoint from $C$ for $h<g$. We can add $h$ distinct vertices along the cycle to the $b_h$ vertices in (3), with $b_*=r-1$. This proves both statements. There is no need to choose disjoint witnessing cycles for different vertices.

## 4. Turning the count around

Suppose $N\le(g-1)r$. Take $h\in\{m,n\}$, with $m=\lfloor(g-1)/2\rfloor$. As $g-h\le n+1$, for any $y\in X$ the incoming positive ball of radius $h-1$ has size at most

$$
b^-_{h-1}(y)\le N-1-b^+_{g-h}(y)
\le (h-1)r-1.
$$

Sum (4) over $x$. The double count on the right is exactly $\sum_{y\in X} b^-_{h-1}(y)$. Thus $\sum_x b_h^+(x)\ge Nhr$ for both radii. Adding and using $m+n=g-1$ contradicts the strict complementary-ball bound. This proves the claim.

For the stated cycle corollary set $q=\lceil N/r\rceil$. Absence of a cycle of length at most $q$ gives girth at least $q+1\ge\max(480,r)$ but $N\le qr$.

**Boundary of this method.** When $r>g$, a layer of size at most $r$ containing a cycle need no longer consist of just that cycle. Additional vertices and internal arcs can prevent a common set of $r-1$ exits. The argument above uses these exits to obtain (4). The [reverse count](reverse.md) extends the result to $r\le6g/5$ for $g\ge10^7$ by using exits common to only a subset of the layer.
