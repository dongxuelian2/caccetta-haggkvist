# Extra steps and a large incoming ball

[Research map](../main.md) · [End growth](end-growth.md) · [Asymptotic bound](asymptotic.md)

The main issue in changing the root is to control both directions at the new root. This note proves a selection lemma inside a long list of distance layers. We first estimate where a walk can arrive with a few extra steps. Four indices will then give control of the two ends of the interval.

## 1. Setup and statement

All vertices send one unit, the total mass is $W\le g$, and the girth is at least $g$. Use [Growth estimates](growth.md) and [End growth](end-growth.md). Put

$$
\begin{gathered}
\gamma=g^{-1/34},\quad \eta=\gamma/32,\quad
\tau=2^{-24}\gamma^3,\quad \nu=\gamma^{37/2},\quad
\epsilon=\gamma^4/\log g,\\
R=\lceil\gamma^{-5}\log g\rceil,\qquad Q=\lceil\gamma^{-15}\rceil .
\end{gathered}
$$

All estimates are uniform as $g\to\infty$. We use one of the two lists in [End growth](end-growth.md), satisfying (B), with $L\ge g-1-Q$. For the outside list assume $|S|\le2$ and $c\ge1/2$. Write $T_j=Z_j$ and let $F_j$ be all levels through $T_j$, including $S$ when present. Write

$$
\beta_j(w)=|N(w)\cap F_j|,\quad f(w)=1-\beta_j(w)\quad(w\in T_j).
$$

Then $f(w)=|N(w)\cap T_{j+1}|$ at the indices in use. We use $C(w)=b_m(w)+b_n(w)-(g-2)$ and $C_+=\max(C,0)$. Preliminary growth gives $C\ge-24$, and the complementary-ball inequality gives $\int C_+\,d\mu=O(g)$.

**Selection lemma.** Let $\mathcal I\subset [\eta g,(1-\eta)g]$ have at least $\gamma g/4$ integer indices. There exist $i\in\mathcal I$, integers $s,q\in[R,Q]$, and $H_i\subseteq T_i$ such that $\lambda_i,\lambda_{i+1}=1+o(\gamma^4)$, and, writing $A_i=|H_i|$,

$$
\begin{gathered}
A_i\ge\tau-o(\gamma^4),\qquad
\{y\in T_i:\beta_i(y)\le\tau/2\}\subseteq H_i,\\
\int_{H_i}(s-b_s^-(y))_+\,d\mu(y)\le\tau A_i+o(\gamma^4), \tag{D}\\
\int_{H_i}\big(q-\tau-|B_q^+(y)\setminus F_i|\big)_+\,d\mu(y)
=o(\gamma^4). \tag{E}
\end{gathered}
$$

We also have $|\{y\in T_i:f(y)<\tau/4\}|\le\tau/4+o(\gamma^4)$. Here $B_q^+(y)$ is the closed ball in the original graph. The two radii may differ.

## 2. Choosing regular intervals

Partition $[0,2]$ into $B=\lceil 2/\epsilon\rceil$ intervals of length at most $\epsilon$. Define

$$
P=\left\lceil 200(B+2)^2 R/\gamma\right\rceil
=O(\gamma^{-14}\log^3 g)<Q .
$$

For all but fewer than half the candidates $a\in\mathcal I$ we can require both

$$
\sum_{|j-a|\le 2P+4}|\lambda_j-1|\le E,\qquad
\int_{T_{a-1}\cup T_a} (1+C_+)\,d\mu=O(1/\gamma), \tag{F}
$$

where $E=C_0 P\log g/(\gamma g)$ and $C_0$ is a sufficiently large absolute constant. Indeed the sum of the left sides of the first inequality over indices is $O(P\log g)$ by (B), and for the second it is $O(g)$ by disjointness. Use the two bounds with large constants. The windows are inside the list, since $P,Q=o(\gamma g)$. We will use

$$
E=O(\gamma^{19}\log^4 g)=o(\nu),\qquad
P(E+\nu)=o(\gamma^4),\qquad
P/(\gamma g)=O(E). \tag{G}
$$

Among the remaining indices find $(B+1)B+2$ in a single interval of length $P$, with successive gaps at least $R$. Otherwise, partitioning the index range into consecutive intervals of length $P$ and selecting greedily from left to right would give at most $(g/P+1)((B+1)B+2)R$ remaining indices, fewer than $\gamma g/8$ for large $g$. Work in this interval and adjacent layers in (F).

## 3. Which paths are counted?

When counting paths along the list we keep just the vertices of the list, and in the outside case delete the arcs from $S$ to vertices outside $S\cup Z_1$. Call this the restricted graph. Arcs in it advance by at most one level. All interior rows on $T_j$ are unchanged. Every path counted in this graph is present in the original graph.

For $U\subseteq T_j$ with $|U|\ge\nu/2$ some vertex of $U$ sends at most $O(1/(\gamma g))$ into $F_{j-1}\cup U$. In fact the preceding layer sends at least $1-\lambda_j+|U|\ge\nu/3$ there. In the [layer inequality](growth.md#2-a-layer-inequality) mark this preceding layer, keeping $S$ marked if present, and take $U$ as the top. If every top row sends at least $\rho>0$ inside, that inequality gives

$$
g/2-25\le j/2+O(1/\nu)+O(1)/\rho .
$$

Here $g-j\ge\gamma g/64$ for large $g$ and $1/\nu=o(\gamma g)$. This proves the observation, also when the minimum is zero. In particular for $\nu\le u\le1$,

$$
|\{w\in T_j:f(w)\le u\}|\le u+O(E). \tag{H}
$$

Indeed use this set as $U$ if it has mass at least $\nu/2$. The selected row sends at most $\lambda_j-|U|+u+O(1/(\gamma g))$ in total.

For a source $w\in T_a$ let $U_{\ell,b}(w)$ be the set in $T_{a+\ell}$ reachable by at most $\ell+b$ restricted steps, for $\ell\ge1$, $b\ge0$. Write $u_{\ell,b}=|U_{\ell,b}|$ and $e_{\ell,b}=\lambda_{a+\ell}-u_{\ell,b}$. In particular $u_{1,0}=f(w)$ and when $b=0$ every step advances one layer. Use indices with $\ell+b\le P$ inside the windows under discussion.

If $f(w)\ge\nu$, then throughout this range

$$
u_{\ell,b}\ge\nu/2,\qquad
u_{\ell+1,b}\ge u_{\ell,b}-(\lambda_{a+\ell}-1)_+-O(1/(\gamma g)). \tag{I}
$$

Indeed the selected row in $U_{\ell,b}$ has at most $\lambda_{a+\ell}-u_{\ell,b}$ mass available in the rest of its own layer, and sends only $O(1/(\gamma g))$ to $F_{a+\ell-1}\cup U_{\ell,b}$. This proves the step in (I). The total losses in the induction are $O(E)=o(\nu)$ by (G). Monotonicity in $b$ suffices to start each such induction. The same propagation works starting at any later layer with $u_{\ell,0}\ge1-\tau$, without a condition on $f(w)$.

A neighbour of the selected row in the rest of its own layer is reachable with **one more step**. Its neighbours in the next layer are already counted in $u_{\ell+1,b}$. Consequently

$$
e_{\ell,b+1}+e_{\ell+1,b}
\le e_{\ell,b}+(\lambda_{a+\ell+1}-1)_++O(1/(\gamma g)). \tag{J}
$$

For $d\le P$ sum (J) over $\ell\ge1,b\ge0,\ell+b<d$. Each term with $\ell\ge2,b\ge1,\ell+b\le d$ occurs at least once more on the left than on the right. The only unmatched right term is $e_{1,0}$. Hence

$$
\sum_{\ell\ge2,\ b\ge1,\ \ell+b\le d}e_{\ell,b}
\le e_{1,0}+O(P E)=O(1).
$$

For $2\le k\le d-1$ each term in the rectangle $2\le\ell\le k$, $1\le b\le d-k$ is at least $e_{k,d-k}-O(E)$, by (I), (F), and monotonicity in $b$. We conclude that

$$
e_{k,d-k}\le \frac{O(1)}{(k-1)(d-k)}+O(E). \tag{K}
$$

Even when a different source is used at each $k$, the bounds sum to $O(\log d/d+dE)$, which is $o(\gamma^4)$ for $R\le d\le P$.

## 4. A bound for walks that stay in an old prefix

Fix $w\in T_a$ with $f(w)\ge\nu$ and $C_+(w)\le Q$. For $1\le d\le P$, the mass of the ordinary ball of radius $d$ in $F_a$, including $w$, is $O(1+C_+(w))$. To see this, append to $F_a$ the ordinary distance layers of $w$ outside $F_a$. Keep the arcs on $S$ into $S\cup Z_1$, and on $T_a$ into $F_a\cup N(w)$. Each vertex of $T_a$ retains at least $1-\lambda_{a+1}+f(w)\ge\nu/2$. The appended rows before the last send one into the allowed levels. The prefix has mass $a+O(1)\le g-\gamma g/64$ and the marked levels and their neighbours have bounded mass, the first appended level having mass $f(w)$. By (C1) in [End growth](end-growth.md) the exterior has mass at least $d-1-o(1)$. Subtract this from the upper control there for $b_d(w)$ and add the mass of $w$, at most $\lambda_a$.

We will use the following consequence. Start at such a $w$ and follow arcs inside a subset $Y\subseteq F_a$ containing $w$. If every vertex reached by time $d-1$ sends at least $p$ into $Y$, then

$$
p=O((1+C_+(w))/d). \tag{L}
$$

Indeed at each step the closed reached set has a vertex sending at most its mass divided by $g-25$ into it. Thus the mass increases by at least $p-O((1+C_+(w))/g)$ per step, and the total is bounded as above. For $C_+(w)>Q$ the bound (L) holds automatically for $p\le1$.

In particular the mass of $T_{a+1}$ missed by $w$ in $d$ steps is at most

$$
O(E)+O((1+C_+(w))/d). \tag{M}
$$

For if this missed mass is $m_0$, all rows reached by time $d-1$ inside $F_a$ send at least $\min(1/2,m_0-E)$ there. On $T_a$ this is because none can send to the missed vertices, and all possible exits are in $T_{a+1}$. Apply (L), using $m_0\le2$. This argument works for restricted paths.

## 5. Selecting four indices

For two selected indices $a<b$ define

$$
H(a,b)=\{w\in T_a:\max_{1\le\ell\le b-a}u_{\ell,0}(w)\ge1-\tau\},
\qquad A(a,b)=|H(a,b)|.
$$

We need four selected indices $t<i<j<l$ such that

$$
A(t,i)\ge A(i,l)-\epsilon,\qquad A(j,l)\ge A(i,l)-\epsilon. \tag{N}
$$

For each index $v$ other than the first, put $M_v=\max_{u<v} A(u,v)$ over earlier selected indices. Among the indices other than the first there are at least $B+2$ whose $M_v$ belong to one of the $B$ intervals in Section 2. Let $l$ be their last. Among the others choose $i<j$ with $A(i,l)$ and $A(j,l)$ in the same interval. Taking $t$ attaining $M_i$ gives (N), since $A(i,l)\le M_l$. Notice that $((B+1)B+1)/B>B+1$.

Use $s=i-t$, $q=l-i$, $H_i=H(i,l)$, and $A_i=A(i,l)$. Then $s,q\in[R,P]$. The size and inclusion claims of the lemma follow from (H) and $u_{1,0}=f(w)$. The bound on $f<\tau/4$ follows as well.

For $X=T_i\setminus H_i$, every restricted path from $w\in X$ advancing one level per step to $T_j$ misses $H(j,l)$. Otherwise concatenate with a qualifying path from that layer. By (I), if $f(w)\ge\nu$, this gives $f(w)\le1-A(j,l)+O(E)$. If $f(w)<\nu$, just use $A(j,l)\le1+E$. In both cases every row in $X$ sends at least $A_i-O(\epsilon)$ into $F_i$ by (N).

Now fix $w\in X$ with $f(w)\ge\nu$. Consider the graph on $Y=F_{i-1}\cup X$, and let $m_0$ be the mass in $H_i$ missed in $s$ restricted steps from $w$. A vertex reached in $Y$ by time $s-1$ sends at most $A_i-m_0$ into $H_i$. Its retained mass in $Y$ is thus at least $m_0-O(\epsilon)$ if it is in $X$ or in the preceding layer. All other rows retain at least $1/2$. By (L),

$$
m_0\le O(\epsilon)+O((1+C_+(w))/s).
$$

Discard sources with $f<\nu$, at cost $O(\nu+E)$. Integrating the preceding bound over the remaining sources in $X$ gives a total missed mass of ordered pairs at most

$$
O(\epsilon+\nu+E+1/(\gamma R))=o(\gamma^4)
$$

by (F).

## 6. Counting in the two directions

For (D) use the following disjoint sets of sources of paths to $H_i$.

* $T_i\setminus H_i$ contributes all but the pair loss just bounded.
* $T_{i-1}$ contributes all but $o(\gamma^4)$ in pairs, by (M), (H) and (F).
* For $2\le k<s$ use $T_{i-k}$. By (H), sources with $f<\nu$ cost at most $O(P(\nu+E))$ in pairs. For all others (K) with $d=s$ bounds the total loss by $o(\gamma^4)$, since layer masses are at most two.
* In $H(t,i)$ use a submeasure of mass $\min(A(t,i),A_i)$. One can simply scale all source weights in this set by the same factor at most one. Each such source reaches mass at least $1-\tau-O(E)$ in $T_i$ by time $s$ by (I) starting at the qualifying layer. Its missed mass in $H_i$ is at most $\tau+O(E)$.

None of these sources equals a target $y\in H_i$. By (N) and (F) their total available mass is at least

$$
\lambda_i-A_i+\sum_{k=1}^{s-1}\lambda_{i-k}+A_i-\epsilon
\ge s-O(E+\epsilon).
$$

Subtract the misses, integrate over $H_i$, and exchange the two finite sums. This proves (D).

For (E) start at $y\in H_i$. Through $q$ steps the mass reached in $T_{i+q}$ is at least $1-\tau-O(E)$ by qualification. For sources with $f(y)\ge\nu$ use (M) on $T_{i+1}$ and (K) on $T_{i+k}$ for $2\le k<q$. The integrated loss is $o(\gamma^4)$ by (F) and (K). Discarding the sources with $f<\nu$ costs at most $O(P(\nu+E))$ in the integral. The sum of the layer masses differs from $q$ by at most $E$. All these endpoints lie outside $F_i$, proving (E) and the lemma.
