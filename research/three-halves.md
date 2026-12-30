# Exact and approximate directed-girth bounds from two counts of ancestors

[Research map](../main.md) · [Earlier proof with explicit parameters and Lean verification](bounded.md) · [Sum of the smallest outdegrees](cheapest.md)

**Statement.** For absolute constants $c>0$ and $C>0$ and all sufficiently large integers $g$, let $G$ be a nonempty finite digraph on $N$ vertices of girth at least $g$ and minimum outdegree at least $r\ge1$. Outdegrees count distinct neighbours. Then
$$
 \begin{aligned}
 &N/r\ge g-1-C/\sqrt g &&\text{for all }r,\\
 &N\ge(g-1)r+1 &&\text{if }r\le c g^{3/2}.
 \end{aligned} \tag{1}
$$
Taking $g=\lceil N/r\rceil+1$ in the second part gives the corresponding sufficient condition for a directed cycle of length at most $\lceil N/r\rceil$. In particular, a sufficiently large constant times $r^{5/3}$ is a sufficient order threshold.

**Status.** This is a mathematical proof draft. The earlier, weaker theorem linked above is machine-checked. This strengthening still requires independent verification. It leaves the conjecture with no relation between the parameters open.

We use the compression and trimming estimates in [Growth](growth.md), following the ideas of [Arendacz, Grzesik, Kuc and Sikora](https://hexagonmath.org/pdf/2612.04042v1) and [Li](https://hexagonmath.org/pdf/2612.09243v1). The previous [integer argument](bounded.md) gives background on the two counts of ancestors. The main changes here are the [bound on the cheapest rows](cheapest.md), a variable allowance for returns, a test on subsets of a layer, and a way to charge returning vertices to the excess of their layer. The last two changes allow the second count to run across a long interval.

## 1. Scale, lists and cuts

Put
$$
             R=r/g,\qquad \sigma=r/\sqrt g,\quad
             H=\lceil\sqrt g\rceil,\qquad J=H+10.
$$
Suppose we have a sequence with $g\to\infty$ such that
$$
       B=(g-1)r-N\ge0,\qquad \sigma=o(B+g).
$$
This includes a failure of the first part of (1) with unbounded $B/\sigma$ and a failure of the second with $r/g^{3/2}\to0$. Ruling out such a sequence proves both assertions, by taking $C\to\infty$ or $c\to0$ in a diagonal sequence if necessary. The [small-degree theorem](sparse.md) allows us to assume $r\ge g$. Thus $R\ge1$, $HR=O(\sigma)$ and $\sigma=o(r)$. We do **not** yet assume $\sigma=o(g)$. All estimates are uniform over choices of sets, lists, vertices and positions. We use $C$ for sufficiently large absolute constants in intermediate estimates. To avoid confusion with the deficit $B$, sets in Sections 6–8 are local to each argument.

Use increasing sets $F_i$, $F_0=\varnothing$, $F_1\ne\varnothing$, with all arcs from $F_i$ ending in $F_{i+1}$. We permit a restriction of the outgoing arcs of $F_1$ if $|F_2|\le4r$ and these rows retain at least $r/2$ arcs each. All other rows are intact. Write
$$
 f_i=|F_i|,\qquad T_i=F_i\setminus F_{i-1},\qquad
 \lambda_i=|T_i|,\qquad \Delta_i=(r-\lambda_{i+1})_+.
$$
Use empty sets for nonpositive levels. Positive balls (walk lengths 1 through $i$ from a root) are lists without restriction. An ordinary expansion from a nonempty set $Y$ starts at $F_1=Y$ and takes $F_{i+1}=F_i\cup N^+(F_i)$.

A restart on disjoint $S,Z$ takes $F_1=S$, $F_2=S\cup Z$, restricting the rows of $S$ to these two sets. After that, expand by the retained arcs. Every point of $F_i\setminus S$ is reached from $Z$ within $i-2$ steps. Each vertex of $T_i$, $i\ge3$, has a predecessor in $T_{i-1}$.

The [weighted order bound](growth.md) gives a vertex with at most $|B|/(g-25)$ neighbours in each nonempty induced set $B$. In particular this is $O(R)$ on sets of size $O(r)$. We use the following consequence of the [two-mark estimate](reverse.md#1-a-cut-with-two-exceptional-sets).

In a nonempty portion of a prefix of size at most $(g-u)r$, let $X\subseteq D\subseteq Q$ be the last one, two and three layers (or nested sets with only $D$ sending to $X$ and only $Q$ sending to $D$). Suppose $|Q|\le 10r$, and the outdegree bounds within the portion are $r,b,p$ on the ordinary rows, $D\setminus X,X$ respectively. In applying this convention to restricted first rows, keep $F_2$ intact and count the first rows as ordinary. For $u\to\infty$ it is impossible that both
$$
                   b\ge C r/u,\qquad p\ge C |X|/u \tag{2}
$$
for a sufficiently large absolute $C$, with $p>0$. Indeed double the masses on $F_2$ in the restricted case, so the ordinary rows send mass at least $r$. With all other masses one, the estimate gives
$$
 g/2-25\le (1/2+1/g)(g-u+4)+20+20r/b+2|X|/p,
$$
a contradiction. An empty $X$ costs zero. The one-mark version, with only $X$ at a reduced bound and its preceding layer included in $Q$, gives the same obstruction using just $p$. One may take $D=X$ and $b=r$ in (2).

Suppose $f_i\le(g-u)r$ and the last three layers total at most $6r$. Whenever $i\ge2$ or the list is unrestricted, the one-mark version gives
$$
                          \Delta_i=O(r/u). \tag{3}
$$
Indeed the top sends at least $\Delta_i$ inside. In the restricted case $i=2$ the intact $F_2$ can still be doubled.

Here are two refinements for $i\ge3$ or unrestricted lists. Let $b=\lceil C r/u\rceil$ and $c_i=(\lambda_i-r)_++b$.

* **Trimming.** We have
$$
             \Delta_i=O\big(R+(\lambda_i-r)_+/u+r/u^2\big). \tag{4}
$$
If $\lambda_i\ge c_i$, keep $c_i$ points of $T_i$ by successively choosing a point with $O(R)$ neighbours in the remaining set. Each kept row loses only $O(R)$ arcs. All preceding rows retain at least $b$. Apply (2) to this prefix with $X$ the kept set. If $\lambda_i<c_i$, use the one-mark estimate on the intact top. These estimates also give the claim if $T_i$ is empty, since a nonempty prefix with no exits and all rows ordinary is excluded by the same bound. For index 1 an unrestricted list has nonempty first level.
* **Peeling.** Given an integer $p\ge1$ with $p\ge C c_i/u$, remove points of $T_i$ for as long as a point sends at least $p$ arcs to $F_{i-1}$ and the previously removed points combined. Fewer than $c_i$ points are removed. Otherwise keep just the first $c_i$ points removed on this top. Each sends at least $p$ inside, and the preceding rows retain at least $b$, contradicting (2). The remaining set $S_i$ sends at least $r-p+1$ per row into $S_i\cup T_{i+1}$. At $p=1$ it is exactly the set unable to reach $F_{i-1}$ inside $F_i$. Call this the sealed set and the removed points returning vertices.

At $i=1$ the unrestricted top cannot return. At $i=2$ unrestricted the same proof uses the preceding layer as usual. In all uses of (2) with a modified top and restricted first rows, the preceding layer is disjoint from $F_1$.

## 2. Cheap rows and an exact count

Let $V_0$ be a nonempty induced set of size at most $3r$ with all internal degrees (here and below these are outdegrees) at least $D$, where $1\le D=O(R)$. By the [sum of smallest outdegrees](cheapest.md) one can select a set $M$ of its vertices satisfying
$$
    |M|\ge gD-O(\sigma),\qquad
    d_{V_0}^+(x)\le\sigma\ (x\in M),\qquad
    \sum_{x\in M} d_{V_0}^+(x)=O(\sigma^2). \tag{5}
$$
Indeed take the cheapest $(g-1)D$ rows, including padding if needed. Their total degree is $O(r^2/g)=O(\sigma^2)$. Discard real rows of cost greater than $\sigma$ and all padded rows. At most $O(\sigma)$ real rows and at most $24D=O(R)$ padded rows are discarded by the order estimate. We will refer to any selection satisfying (5) as cheap rows.

When $\sigma=o(g)$ we use three refinements.

* Up to $O(R)$ exceptional vertices in $V_0$ may have just one guaranteed internal successor. Apply (5) after adjoining $D$ independent copies of a chosen successor of each exception. At most $O(R^2)=O(\sigma)$ copies are added since $R=o(\sqrt g)$. Project walks back to the original graph to see that the girth does not decrease. Drop the exceptional vertices and extra copies from the selection. This gives (5) on nonexceptional rows since original degrees are bounded by clone degrees. The same argument for (5) works with any constant times $r$ as the order bound.
* If there are no exceptions, let $A$ be the rows of internal degree exactly $D$. Add one copy at a chosen successor of each of these rows, obtaining minimum degree at least $D+1$. Apply (5) at $D+1$ and discard extra copies. We obtain a selection satisfying the degree and sum bounds in (5) with at least $g(D+1)-|A|-O(\sigma)$ original vertices.
* The following count keeps the last unit. With no exceptions and $x=gD/4$ one has
$$
               |\{v\in V_0:d^+_{V_0}(v)\le x\}|\ge (g-1)D+1. \tag{6}
$$

To prove (6) call the displayed vertices low, and the others high. Suppose there are at most $(g-1)D$ low vertices. Use the [sampling construction](cheapest.md#1-sampling-and-shortening-walks) with $b=\lceil\sigma/D\rceil$ to hit the high rows. There are at most $9r^2/(bx)=O(\sigma)$ missed high rows. Keep the sampled set $Z$, the low rows and all missed high rows. Discard the other high rows, add shortcuts through them ending in $Z$, and add $D$ copies at each point of $Z$. The resulting graph has minimum outdegree at least $D$, order at most $(g-1)D+O(\sigma)$ and girth at least $g'=g-|Z|$.

Before taking copies, a sink strongly connected component of the shortcut graph contains a point $v$ which is high or has an original high neighbour in $V_0$. Otherwise the component consists of low points and contains every original neighbour in $V_0$ of each of its points. This contradicts the [small-degree theorem](sparse.md) since $D<g$. Fix a high $y$ at distance at most one from $v$.

In $O(r/x+1)$ steps $y$ reaches at least $x/3$ low points $Y$ inside $V_0$. While fewer than $x/3$ low points have been reached even after the next step, some reached high point has only $O(R)$ neighbours among reached high points and so adds at least $x/2$ more high points. This cannot continue longer. If $x\ge |V_0|$ the existence of a high point is already impossible.

Put $b_*=\lceil C_1\sigma\rceil$ and $i=g-2b_*$, with a sufficiently large absolute $C_1$. Here $b_*=o(g)$, $D^2=o(\sigma)$ and the walk from $v$ to any point of $Y$ has positive length at most $b_*/4$ for large $g$. Trace predecessors of $v$ within its sink component, obtaining $b_*$ distinct points of the shortcut graph reaching $v$ within $b_*$ steps. None is reachable in that graph from $Y$ within $i-1$ steps. Otherwise expand two shortest paths, adding at most $2|Z|$ steps, to obtain a positive closed walk of length at most $b_*/4+i-1+b_*+2|Z|<g$.

Start ordinary expansion in the clone graph at level one with one copy of each point of $Y$. Through level $i$ its size is at most
$$
         (g-1)D+O(\sigma)-b_* \le (g'-10^4 D)D
$$
by the choice of $C_1$, since $|Z|D=O(\sigma)$. The small graph growth bound [(5) of the earlier proof](bounded.md#2-controlling-a-suffix) gives size at least $|Y|+(i-3)D$. This contradicts $|Y|\ge gD/12$ since $b_*=o(g)$. The argument proves (6).

## 3. A trial slope and the history of a failure

For a step out of $j$ put $u=g-j-2$. Only steps $j+1\le g-H$ are used, so $u\ge H-1$. Fix large absolute constants $A_0,C_2,C_5$ as specified below. Define
$$
                    P(u)=\lfloor C_5 r/u^2\rfloor .
$$
Fix a possible increase position $2\le p\le\lfloor g/2\rfloor+1$. Start an allowance at $E_0=0$ and increase it at each step by
$$
 E_{j+1}-E_j=2P(g-j-2)+\lceil C_2 R\rceil
                (\mathbf1_{j<J}+\mathbf1_{p\le j<p+J}).
$$
Uniformly over $p$ and all levels through $g-H$,
$$
                     E_i=O(HR+r/H)=O(\sigma). \tag{7}
$$
Indeed $\sum_{u\ge H-1}u^{-2}=O(1/H)$.

For an integer $a\in[0,r]$ the trial requires
$$
         f_i+Q+E_i\ge ia+U\mathbf1_{i\ge p}\qquad(0\le i\le g-H) \tag{8}
$$
for every list, every $p$ as above, every $0\le U\le r$, and every $Q\ge0$ for which
$$
            f_1+Q\ge a,\qquad f_2+Q\ge2a,\qquad f_p+Q\ge pa+U .
$$
The letter $Q$ now denotes a number. We take integer $Q,U$.

At a first failure at $j+1$ write $v=f_j+Q+E_j-ja-U\mathbf1_{j\ge p}\ge0$. Then $j\ge2$, $j+1\ne p$, and
$$
 \Delta_j\ge r-a+1+v+E_{j+1}-E_j,\qquad f_j\le(j+2)r.
$$
Every suffix through $j$ has size at most its length times $r$ plus $v$ and a possible $U$ if it crosses $p$. Thus the last three levels total at most $5r$. If $j<J$ or $p\le j<p+J$, then $u\ge g/4$ and (3) excludes failure. Otherwise there is no extra $U$ for suffixes of lengths through $H+6$, and $\lambda_j\le r+v$. Apply (4), absorbing the term $O(v/u)$ since $v<\Delta_j$. We obtain
$$
 \Delta_j=O(R+r/u^2).
$$
Choose $C_2$ large enough for the two early ranges. Choose $A_0$ as a sufficiently large constant for the backward induction below. Then choose $C_5$ sufficiently large to exclude failure when $u<A_0H$, since in that range $R=O(A_0^2r/u^2)$. In the remaining range $\Delta_j=O(R)$ with a constant independent of $C_5$. This proves (8) at $a=r-\lceil C_3R\rceil$ with an absolute $C_3$ large enough.

Let $d$ be the **least** nonnegative integer such that (8) holds at $a=r-d$, and henceforth use this $a$. We have $d=O(R)$. If $d>0$, a first failure for $a+1$ gives a position $j$ satisfying
$$
\begin{gathered}
 j\ge J,\quad u\ge A_0H,\quad f_j\le(g-u)r,\quad
 \Delta_j\ge d+2P(u)+v,\quad \Delta_j=O(R),\\
        f_j-f_{j-k}\le kr+v\qquad(0\le k\le H+6). \tag{9}
\end{gathered}
$$

**Reading backwards.** The history estimates apply more generally when $j\ge J$, $f_j\le(g-u)r$, $A_0H\le u\le g$ and the suffix condition in (9) holds with $v=O(R)$. For $0\le s\le H+1$,
$$
 r-O(R)\le\lambda_{j-s}\le r+O(HR). \tag{10}
$$
Indeed, if the $s$ layers already read have size at least $s(r-C_4R)$, subtraction gives the upper bound $r+v+sC_4R$ on the next one, and the sum of the next four is at most $4r+v+sC_4R$. Use (3) at $j-s-1$ with the same $u$ to get $\lambda_{j-s}\ge r-O(r/u)$. Subtract this bound from the two-layer sum to get
$$
            \lambda_{j-s-1}\le r+v+s C_4R+O(r/u).
$$
Now (4) gives $\Delta_{j-s-1}\le C'(R+r/u^2+(v+sC_4R)/u)$ for an absolute $C'$. Choose $A_0\ge 10(C'+1)$ and then $C_4$ sufficiently large. Since $r/u^2\le R$, this closes the induction.

For the last layer itself, $\lambda_j\le r+v$ gives $c_j=O(r/u)$, with the notation of (2). Use peeling with $p_*=1+P(u)$, increasing $C_5$ in the initial choice if needed to ensure $p_*\ge C c_j/u$. Thus $|S_j|\ge r-O(\sigma)$, and every member sends at least $r-P(u)$ to $S_j\cup T_{j+1}$. Here $P(u)=O(R)$. When $u$ is a positive proportion of $g$ and $\sigma=o(g)$, one has $P(u)=0$.

**An improved size estimate for the preceding layers.** The bound $r-O(r/u)$ on its own would cost too much over $H$ layers. For every $i=j-s$, $1\le s\le H$, we construct $S_i\subseteq T_i$ of size at least $r-O(R)$ whose members send at least $r-O(R)$ each to $S_i\cup T_{i+1}$.

Take $p_0=\lceil C_8 R\rceil$ and peel $T_i$ with threshold $2p_0$, keeping $S_i$ and calling the removed set $B_0$. By (10), $c_i=O(\sigma)$ and $c_i/u=O(R)$, so for sufficiently large $C_8$ the result gives $|B_0|\le c_i=O(\sigma)$ independently of $C_8$. Each member of $B_0$ has at least $2p_0$ neighbours in $F_{i-1}\cup B_0$.

Now regard $T_{i-1}\cup B_0$ as a single top over $F_{i-2}$. Peel this top with threshold $p_0$. Fewer than
$$
       m=(\lambda_{i-1}-r)_++\lceil C r/u\rceil+|B_0|=O(\sigma)
$$
vertices are removed. Otherwise keeping the first $m$ removed would keep at least $m-|B_0|$ from $T_{i-1}$, so the preceding layer retains at least $\lceil C r/u\rceil$ arcs per row. Each kept point sends at least $p_0$ inside, contrary to (2) since $p_0\ge Cm/u$ for sufficiently large $C_8$. The estimates here use (10) and the suffix bounds for the last three layers. The earlier rows can send to this enlarged top only from its immediately preceding layer.

The remaining top $W$ is nonempty by (10) and $\sigma=o(r)$. It has size at most $2r$ for large $g$. Every remaining point originally in $B_0$ sends at least $p_0$ arcs into $W$ by the two thresholds. The weighted order estimate gives some row of $W$ with at most $3R$ neighbours in $W$. It belongs to $T_{i-1}$, hence sends only to $W$, the removed points, $F_{i-2}$ or $S_i$. It sends fewer than $p_0$ to the removed points and $F_{i-2}$ combined. Consequently $|S_i|\ge r-3R-p_0$, as required.

## 4. The first count of ancestors

Here is a reusable test at a position $j\ge J$. Assume the $H$ preceding layers have subsets $S_{j-s}\subseteq T_{j-s}$, $1\le s\le H$, such that
$$
\begin{aligned}
 |S_{j-s}|&\ge r-O(R),\\
 |N^+(x)\cap (S_{j-s}\cup T_{j-s+1})|&\ge r-O(R)
                           \qquad(x\in S_{j-s}),\\
 f_j-f_{j-k}&=kr+O(\sigma)\quad(1\le k\le H+1).
\end{aligned} \tag{11}
$$
These hold under the history estimates by (10), the suffix upper bounds and the preceding construction. In particular all these layers and $T_j$ have sizes $r+O(\sigma)$.

Take a nonempty $S\subseteq T_j$ of size at least $r-g/3-O(\sigma)$, and a disjoint set $Y$ outside $F_{j-1}$, with $r-O(\sigma)\le |Y|\le r$. Suppose each row of $S$ sends at least $r-O(R)$ into $S\cup Y$. Let $M\subseteq S$ have $\sigma=o(|M|)$, and suppose the total number of missed exits is
$$
                  \sum_{x\in M}|Y\setminus N^+(x)|=O(\sigma^2).
$$
We claim that
$$
                |M|+B\le gd+(r-|S|)_++O(\sigma). \tag{12}
$$
Moreover, if $|M|\ge gd-O(\sigma)$ and $|S|\ge r-O(\sigma)$ we obtain a restart with
$$
             f_i=ia+O(\sigma)\qquad(1\le i\le\lfloor g/2\rfloor+1). \tag{13}
$$

Choose an integer $q=\lceil C_9\sigma\rceil$ with $C_9$ large enough to dominate the constants in (11). Keep the exits $Z$ missed by fewer than $q$ members of $M$. Then $|Y\setminus Z|=O(\sigma)$. Every point of
$$
              A=\{x:|N^+(x)\cap M|\ge q\}
$$
reaches **every** member of $Z$ in two steps. Each point of $S_{j-1}\setminus A$ sends at least $z=|M|-3q$ into $S_{j-1}$ by (11), and $\sigma=o(z)$, $z\le r$.

Write $P_s=S_{j-s}$ and $R_{s,k}$ for its subset at distance at most $s-1+k$ from $A$. Write $z_{s,k}=|R_{s,k}|$ and take $R_{s,-1}=\varnothing$. Distance zero is allowed. If $R_{1,k}\ne P_1$, a point of the complement sends $O(R)$ into that complement, avoids $R_{1,k-1}$ and sends at least $z$ within $P_1$. Thus
$$
                  z_{1,k}\ge z_{1,k-1}+z-O(R).
$$
For $s\ge2$ when $R_{s,k}\ne P_s$, the same argument gives
$$
         z_{s,k}\ge z_{s,k-1}+z_{s-1,k}+r-\lambda_{j-s+1}-O(R). \tag{14}
$$
The chosen row avoids both previous sets in this formula. This reasoning also applies at $k=0$.

It follows that $z_{s,0}\ge z-O(\sigma)$ throughout. To check the accumulated error, start at $s=1$ or at the last full set. A full set has size at least $r-O(R)$. The sum of the $O(R)$ terms is $O(HR)=O(\sigma)$. The sum of layer excesses over any subinterval is $O(\sigma)$ by subtracting two of the prefix differences in (11).

For $k\ge1$, a nonfull set at $s\ge2$ gains at least $z/2$ over $z_{s-1,k}$ by (14) and the bound at $k=0$. In particular $R_{s-1,k}$ cannot be full since $\sigma=o(z)$. At $s=1$ the size gains at least $z/2$ for every increase of $k$ until full. Thus every $R_{s,H-s}$ for $s<H$ is full, since $Hz/r\to\infty$ and all sets have size at most $2r$. Including $R_{H,0}$ gives at least
$$
                      (H-1)r+|M|-O(\sigma)
$$
points in $F_{j-1}$ reaching every point of $Z$ within $H+1$ steps.

Restart at $S,Z$. Its first rows retain at least $r-O(\sigma)$, so it is permitted. Its level $g-H$ is disjoint from those points. Any overlap outside $S$ gives a positive closed walk of length at most $(g-H-2)+(H+1)=g-1$. Therefore, writing $b_i$ for the new prefix sizes,
$$
                b_{g-H}+|M|+B\le (g-H)r+O(\sigma).
$$
Apply (8) with $U=0$, $p=2$ and $Q=(r-|S|)_++(r-|Z|)_+$. This proves (12). Under the extra hypotheses for (13) it gives $b_{g-H}=(g-H)a+O(\sigma)$, since $Hd=O(\sigma)$ and $B\ge0$. At any permitted $p$ take $U=\min(r,(b_p-pa)_+)$ in (8), with the same $Q=O(\sigma)$. It forces $U=O(\sigma)$, proving (13) together with the lower bounds and $|S|\le\lambda_j$.

## 5. The uniform bound and the restart for the exact case

At every root, $f_1\ge r$ and $f_2\ge2r-O(R)$ by (3) at the first position if $f_1\le2r$, and by inclusion otherwise. Thus (8) with $Q=O(R)$ and $U=0$ gives $f_i\ge ia-O(\sigma)$ at both central radii $\lfloor(g-1)/2\rfloor,\lfloor g/2\rfloor$. The two averages sum to less than $N$ by [exchanging endpoints](distance-layers.md). It follows that
$$
                       B\le gd+O(\sigma).
$$

Suppose $d\ge1$. Then $\sigma=o(B+g)$ implies $\sigma=o(gd)$. Use (9), and put $S=S_j$, $Y=T_{j+1}$ with peeling parameter $p_*=1+P(u)$ as in Section 3. The internal minimum in $S$ is at least
$$
             D=\Delta_j-P(u)\ge d+v+P(u)\ge1.
$$
The set $S$ has size $r+O(\sigma)$ and every row in $S$ sends at least $r-O(R)$ into $S\cup Y$. The cheap rows $M$ from (5) have total missed exits $O(\sigma^2)$, since each misses at most its internal degree plus $O(R)$ exits and $rR=\sigma^2$. Their number is at least $gD-O(\sigma)$ and $\sigma=o(gD)$. Consequently (12) implies
$$
                     B+g(D-d)\le O(\sigma).
$$
We have proved $B=O(\sigma)$ also when $d=0$ by the central bound. This already proves the uniform part of (1). Under the sequence assumption it forces $\sigma=o(g)$, or $R=o(\sqrt g)$. When $d\ge1$, integrality also forces $D=d$ and $P(u)=v=0$, hence $\Delta_j=d$. Formula (13) gives the promised restart.

**Excluding $d=0$ when $\sigma=o(g)$.** Call $x$ marked if it belongs to some set $S$ with
$$
         r-C_6R\le|S|\le2r,\quad
         1\le d_S^+(y)\ (y\in S),\quad d_S^+(x)\le\sigma,\quad
         |N^+(S)\setminus S|\le r,
$$
where $C_6$ is sufficiently large. Let $\mathcal M$ be the marked set. For the positive balls from any root $x$ we claim
$$
             f_i(x)+(2/g)|F_J(x)\cap\mathcal M|\ge ir
                         \qquad (i\le\lfloor g/2\rfloor). \tag{15}
$$
In the trial use the floor of the allowance, with $J$ replaced by $\min((i-1)_+,J)$. At a first failure at $j+1$ the excess $v$ at $j$ satisfies $0\le v<\Delta_j$. We have $j\ge1$, $f_j\le(j+1)r$ and all suffixes through $j$ have size at most their length times $r$ plus $v$. By (3) with $u=\lfloor g/4\rfloor$ we have $\Delta_j=O(R)$ and $\lambda_j\ge r-O(R)$, using the previous step if $j>1$. Also $\lambda_j\le r+v$. Peeling with $p=1$ yields $|S_j|\ge r-O(R)$, all its exits lie in $T_{j+1}$, and its internal minimum is at least $\Delta_j$.

If $j\le J$, apply (5) to $S_j$ with $D=\Delta_j$. At least $g\Delta_j-O(\sigma)$ points of $T_j$ are marked, so the floor allowance grows by at least $\Delta_j$. This excludes failure. If $j>J$, (10),(11) apply with $u=\lfloor g/4\rfloor$. Take cheap rows in $S_j$ with $D=1$ in (5). We have $|M|\ge g-O(\sigma)$ and the total missed exits to $T_{j+1}$ are $O(\sigma^2)$. Now (12) with $d=0$ is impossible, proving (15).

At a marked $x$ and $i\in\{\lfloor(g-1)/2\rfloor,\lfloor g/2\rfloor\}$ we have
$$
                           f_i(x)\ge ir+g/3. \tag{16}
$$
Indeed restart using a witness $S$ and $Z=N^+(x)\setminus S$. Then $|Z|\ge r-\sigma$ and at most $\sigma$ exits are omitted. Use (8) with $p=2$, $Q=(r-|S|)_++(r-|Z|)_+=o(g)$ and $U=(|S|+|Z|-2r)_+\le r$. Subtracting $|S|$ at level $i+1$ gives at least $ir-o(g)$ points of $F_i(x)$ outside $S$. Inside $S$, at least $i$ points are reached since $x$ starts a walk of length $i$ there and no vertex can repeat. This proves (16).

Every positive incoming $J$-ball has size $o(g^2)$. Indeed apply (8) at a root with $Q=O(R)$ and $U=0$ to obtain $f_{g-J-1}\ge(g-J-1)r-O(\sigma)$. The positive incoming $J$-ball is disjoint from this forward ball, so its size is at most $Jr+O(\sigma)=o(g^2)$.

Add $(g/3)\mathbf1_{\mathcal M}(x)$ to the right of (15) at the two central radii using (16). On summing over $x$, the cost per marked point is at most $(2/g)o(g^2)=o(g)$ by the incoming bound. Thus the average of $f_i$ is at least $ir$ at both radii. The sum of the two averages is strictly below $N$ by [exchanging endpoints](distance-layers.md), a contradiction.

Thus $d\ge1$ and we have the list in (13).

## 6. A test on subsets and the cost of returns

Fix this new restart list. Call an index early if it lies between $2J$ and $\lfloor g/4\rfloor$, inclusive. For clarity we use the same estimates at indices within a bounded distance of this interval. By (13), $\lambda_i=r+O(\sigma)$ uniformly for $3\le i\le\lfloor g/2\rfloor+1$. The one-mark estimate with $u=\lfloor g/4\rfloor$ gives $\lambda_i\ge r-O(R)$ there. At these positions peeling with $p=1$ gives
$$
                |S_i|\ge r-O(R),\qquad
                |T_i\setminus S_i|\le(\lambda_i-r)_++O(R). \tag{17}
$$
For use in (11), subtract the prefix estimates in (13) and use $Hd=O(\sigma)$. All early positions therefore satisfy those hypotheses.

The following consequence of (12) will be used several times. At an early $k$ the following configuration is impossible.

* $S\subseteq T_k$, $|S|\ge r-g/3$. All but $O(R)$ outgoing arcs in each row of $S$ end in $S\cup Y$, where $Y$ is outside $F_{k-1}$, disjoint from $S$ and $|Y|\le a-1$.
* We can add $O(R)$ exceptional vertices to $S$ so that in their union $B$ every row of $S$ has at least $d+1$ neighbours and each exception has at least one.

In fact apply (5) to this union, with the exceptions allowed in Section 2, using $D=d+1$. This gives at least $g(d+1)-O(\sigma)$ nonexceptional rows, each missing at most its internal degree in the union plus $O(R)$ of the exits in $Y$. Also $|Y|\ge r-\sigma-O(R)=r-O(\sigma)$ from any one of them. Their total missed exits are $O(\sigma^2)$. Formula (12) bounds their number by $gd+g/3+O(\sigma)$, impossible.

**Consequences.** First, $\lambda_{k+1}\ge a$ by taking $S=S_k$, $Y=T_{k+1}$, without exceptions. Write
$$
                  \alpha_i=\lambda_i-a\ge0 .
$$
The sum of these excesses over the early interval is $O(\sigma)$ by subtraction in (13). Second, when $\lambda_{k+1}=a$, at least $g-O(\sigma)$ members of $S_k$ send to **all** of $T_{k+1}$. Indeed the internal minimum in $S_k$ is at least $d$. Let $A$ be its rows of internal degree $d$. If $|A|\le g$, the second refinement of (5) gives at least $g(d+1)-|A|-O(\sigma)$ rows with total missed exits $O(\sigma^2)$. Apply (12) to these rows with $Y=T_{k+1}$. Their number is at most $gd+O(\sigma)$, so $|A|\ge g-O(\sigma)$. Every row in $A$ must use all of the $r-d$ exits.

Third, for any $X\subseteq T_{k+1}$ and $U=\{x\in S_k:N^+(x)\cap X\ne\varnothing\}$ we have
$$
                    |U|\ge\min(g/4,|X|-\alpha_{k+1}). \tag{18}
$$
Otherwise $S=S_k\setminus U$ has size at least $r-g/3$, and all its exits are in $Y=U\cup(T_{k+1}\setminus X)$ of size strictly below $a$. This violates the test without exceptions.

Finally we claim, for early $i$,
$$
                c=|T_i\setminus S_i|=O(\alpha_i). \tag{19}
$$
In particular $T_i=S_i$ whenever $\lambda_i=a$. The case $\alpha_i\ge R$ follows from (17). Suppose $\alpha_i<R$ and $c>\alpha_i$. Then $c=O(R)$. Denote the returning set by $B_0$. Each point of $B_0$ can follow a path inside $B_0$ until one step into $F_{i-1}$, since any vertex along a shortest return is returning.

Consider $T_{i-1}\cup B_0$ as a single top above $F_{i-2}$. Remove the vertices of this top that can reach $F_{i-2}$ inside the enlarged prefix. Only $(\lambda_{i-1}-r)_++O(R)$ vertices are removed. Indeed, if there were at least
$$
                   m=(\lambda_{i-1}-r)_++\lceil C_7 R\rceil+c
$$
such vertices, keep exactly $m$ of them in increasing order of distance to $F_{i-2}$. Each has a kept arc into the prefix. At least $m-c$ points of $T_{i-1}$ were kept, so the preceding layer retains at least $\lceil C_7R\rceil$ arcs per row. With $u=\lfloor g/4\rfloor$, (2) applies since $m=o(g)$, $C_7$ is sufficiently large and only the preceding layer or the top can send to the top. This proves the bound.

Let $B$ be what remains of the enlarged top and $S=B\cap T_{i-1}$. We have $|S|\ge r-O(R)$. A member of $B\cap B_0$ has a successor in $B$ along a return to $F_{i-1}$. Each member of $S$ sends all its arcs to $B\cup S_i$, as it cannot hit a removed point or $F_{i-2}$. But $|S_i|=a+\alpha_i-c<a$. Apply the test at $k=i-1$ with $Y=S_i$ and exceptional vertices $B\cap B_0$. This contradiction proves (19). It follows that the **total** number of returning vertices over the early interval is $o(g)$.

## 7. Two positions and the forward count

There are two positions $i<j$ with $g/32\le i\le g/16$, $g/8\le j\le g/6$, for which
$$
       \lambda_i=\lambda_{i+1}=\lambda_{i+2}=\lambda_{i+3}
                    =\lambda_j=\lambda_{j+1}=a. \tag{20}
$$
Indeed the nonnegative integer excesses sum to $o(g)$ there. Put $h=j-i$. Thus $h$ is a positive proportion of $g$. Let $A_v$ be the set of points of $S_v$ sending to all of $T_{v+1}$. By Section 6, $|A_{i+2}|,|A_j|\ge g-o(g)$.

Start an unrestricted expansion $W$ at $W_1=T_j$. We claim
$$
                       |W_{g-h}|\ge(g-h)a. \tag{21}
$$
For $k\le J+1$ we have $W_k\supseteq T_j\cup\cdots\cup T_{j+k-1}$ by the predecessor property of the restart list. All those layers have size at least $a$. At a first failure at $k+1\le g-h$, let $v=|W_k|-ka\ge0$, so the loss $\Delta_k$ for this expansion is at least $d+1+v$. All suffixes through $k$ have size at most their length times $r$ plus $v$. Here $k\ge J$, $|W_k|\le (k+1)r\le(g-h)r$ and we may use $u=h$, a positive proportion of $g$. Formula (3) gives $\Delta_k=O(R)$, and the history estimates (10)–(11) hold with sealed sets. Take $S$ the sealed set at $k$, $Y$ the next layer, $D=d+1$, and the cheap rows from (5). By (12) their number is at most $gd+o(g)$, whereas (5) gives $g(d+1)-o(g)$. This proves (21).

We also need the following exclusion of backward arcs.
$$
             N^+(T_k)\cap F_{i+1}=\varnothing\qquad(i+2\le k\le j). \tag{22}
$$
At $k=i+2$ this follows from (19),(20). For larger $k$ we show that **every** point of $F_{i+1}$ reaches $A_{i+2}$ within $2i+o(g)$ steps.

First consider $S_{i+1}$. Each row missing $A_{i+2}$ sends at least $g-o(g)$ into this set $S_{i+1}$. From any start there, as long as no reached point sends to $A_{i+2}$, some reached point has $O(R)$ neighbours among reached points and so adds at least $g/2$ new ones. This gives a path in $O(R)$ steps. For $3\le s\le i$, every point of $S_s$ reaches $S_{s+1}$ in at most two steps. Indeed the points without such an arc each send at least $r-o(g)$ into $S_s$ by (17). If any exist, one of them sends only $O(R)$ into their own subset, so at least $r-o(g)$ points of $S_s$ do have such an arc. The exceptional subset has size $o(g)$, and each of its rows hits the other subset. This proves the two-step assertion.

The points of $F_{i+1}$ outside all $S_s$ for $3\le s\le i+1$ number $o(g^2)$ by (13),(17) and $r=o(g^2)$. Each of them has at least $r/2$ retained neighbours inside $F_{i+1}$ since $T_{i+1}=S_{i+1}$. While a reached set stays in this remainder, some reached point has $o(g)$ neighbours in the reached set by the weighted order bound. Thus one of the sets $S_s$ is reached within $o(g)$ steps. This proves the assertion for the whole prefix.

Now every point of $A_{i+2}$ sends to the whole of $T_{i+3}$, and all later points have immediate predecessors. A backward edge in (22) for $k\ge i+3$ would close a positive walk of length at most $2i+o(g)+(k-i-2)+1<g$, which proves (22).

## 8. The final count

For $0\le s\le h$ let $P_s=S_{j-s}$ and for $k\ge0$ let
$$
                  R_{s,k}=\{x\in P_s:\operatorname{dist}(x,A_j)\le s+k\}.
$$
At $s=0$ we have $|R_{0,k}|\ge g-o(g)$. From (18) with $X=R_{s-1,0}$ we get
$$
     |R_{s,0}|\ge\min(g/4,|R_{s-1,0}|-\alpha_{j-s+1})\ge g/4-o(g)
                                       \qquad(1\le s\le h), \tag{23}
$$
by the total excess bound. The bound with one or more extra steps follows as in (14). More explicitly, for $s,k\ge1$ a nonfull $R_{s,k}$ satisfies
$$
        |R_{s,k}|\ge |R_{s,k-1}|+|R_{s-1,k}|+r-\lambda_{j-s+1}-O(R).
$$
At $s=1$ this gives a gain of at least $g/2$ in $k$ until full. For $s>1$, (23) gives a gain at least $g/8$ over $|R_{s-1,k}|$, which could therefore not be full either. Since $h/R\to\infty$ and the panels have size at most $2r$, we obtain
$$
              R_{s,k}=P_s\qquad(s,k\ge1,\ s+k\ge h-1). \tag{24}
$$

At the last two steps of (23) we improve the count. The layer $T_{i+1}=S_{i+1}$ has internal minimum at least $d$ because the next layer has size $a$. By (5) it has at least $gd-O(\sigma)$ points with internal degree at most $\sigma<g/8$. All of them send to $R_{h-2,0}$, since this target in $T_{i+2}$ has size at least $g/4-o(g)$, the layer has size $a$ and no other exits are possible. Thus
$$
                      |R_{h-1,0}|\ge gd-o(g).
$$
Now $T_i=S_i$ also has internal minimum at least $d$. By (6) at $x=gd/4$ at least $(g-1)d+1$ points there have internal degree at most $gd/4$. All of them must hit $R_{h-1,0}$ for the same reason. Hence
$$
                        |R_{h,0}|\ge(g-1)d+1. \tag{25}
$$

Every point of $T_{i+1}$ reaches $A_j$ in at most $h$ steps by (24) with $k=1$. In $Y=F_{j-1}\setminus F_{i+1}$ all points of the sealed sets reach $A_j$ in at most $h-1$ steps by (24). The total number of other points in $Y$ is $o(g)$ by (19). A vertex of $Y$ sends only to $Y\cup T_j$ by (22). The exceptional points together with $T_j\setminus A_j$ total at most $o(g)+a-g+o(g)<r$, so every point of $Y$ reaches $A_j$ in at most $h$ steps.

Consequently all points of
$$
                    U=R_{h,0}\ \cup\ (F_{j-1}\setminus F_i)
$$
reach **every** point of $T_{j+1}$ within $h+1$ steps. No such point lies in $W_{g-h}$. Indeed a walk from $T_j$ to it must leave $T_j$ through $T_{j+1}$ by (19),(20). At most $g-h-2$ steps remain in the walk from that exit, giving a positive closed walk of length at most $g-1$. Finally (21),(25) and the lower bound $a$ on the intervening layers give
$$
             N\ge |W_{g-h}|+|U|\ge(g-h)a+(h-1)a+(g-1)d+1
                                     =(g-1)r+1.
$$
This contradicts (1).
