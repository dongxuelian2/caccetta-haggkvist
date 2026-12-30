# An exact directed-girth bound below the quadratic order threshold

[Research map](../main.md) · [Chinese paper](../output/pdf/subquadratic-zh.pdf) · [Lean statements](../formal/CH/Polynomial.lean) · [Build and audit](../formal/README.md) · [Earlier integer argument](reverse.md)

**Theorem.** Let $G$ be a finite nonempty digraph on $N$ vertices of minimum outdegree at least $r\ge1$, with distinct out-neighbours. Suppose every positive closed walk has length at least $g$. Then
$$
 g\ge 10^{384},\qquad r^{32}\le 3^{32}g^{33}
 \quad\Longrightarrow\quad N\ge(g-1)r+1. \tag{1}
$$

**Cycle form.** Write $q=\lceil N/r\rceil$. If $q+1\ge10^{384}$ and $r^{32}\le3^{32}(q+1)^{33}$, there is a simple directed cycle of length at most $q$. Otherwise apply (1) with $g=q+1$, contradicting $N\le qr$. In the same range of $q$, the hypothesis $r^{65}\le 3^{32}N^{33}$ suffices by $N\le qr$. In particular the sufficient order condition has exponent $65/33<2$. The numerical threshold on $q$ is very large. For smaller $q$ see the [separate finite results](../formal/README.md).

The proof is formalized in Lean. This note gives the argument in ordinary mathematical language. It uses [weighted growth](growth.md) and the [small-degree theorem](sparse.md). The compression and growth estimates build on the work of [Arendacz, Grzesik, Kuc and Sikora](https://hexagonmath.org/pdf/2612.04042v1) and [Li](https://hexagonmath.org/pdf/2612.09243v1). No external computation or numerical certificate enters the Lean proof. We make no priority claim.

**Plan.** A small next layer forces the current layer to contain many vertices with few internal out-neighbours. Use the greatest loss $d$ among suitable steps of *all* permitted lists. The first count of ancestors before such a step forces a new list to grow very close to slope $a=r-d$. Two record minima then give short runs of layers of size exactly $a$. Counting ancestors between those runs gives the strict inequality in (1).

## 1. Parameters and lists

The small-degree theorem handles $r\le g$. Suppose there is a counterexample with $g\le r$, $N\le(g-1)r$. With $m=\lfloor g^{1/32}\rfloor$, it suffices to work under
$$
 m\ge10^{12},\qquad m^{32}\le g\le 2m^{32},\qquad g\le r\le4m^{33}. \tag{2}
$$
Indeed $g<(m+1)^{32}$ and $r\le 3(m+1)^{33}$. For $i\le 33$ we have $3(m+1)^i\le4m^i$, by $1000(m+1)\le1001m$ and $3\cdot1001^{33}\le4\cdot1000^{33}$. See [PowerScale](../formal/CH/PowerScale.lean).

Use the following integers throughout.
$$
\begin{array}{lll}
 w=20m^{23},& H=m^{24},& t=m^{29},\\
 J=H+10,& s_0=10^4m^{30},& L_0=6s_0,\\
 K=10^4m,& B=10^4m^4,& C=10^4m^9,\\
 \epsilon=500m^{30},& M=10^6m^{30}.&
\end{array}
$$
In particular $L_0+100\le M$, $1000M\le g$, $100(J+t+50m+10)\le s_0$. The sizes $|X|$ below count vertices.

A **list** consists of an increasing family $F_i$ with $F_0=\varnothing$, $F_1\ne\varnothing$, together with a subrelation $R$ of the arcs of $G$. From $F_i$ all $R$-arcs go to $F_{i+1}$. All outgoing arcs are retained outside $F_1$, and each vertex retains at least $r-w$ out-neighbours. Write
$$
 f_i=|F_i|,\quad T_i=F_i\setminus F_{i-1},\quad
 \lambda_i=|T_i|,\quad \Delta_i=(r-\lambda_{i+1})_+.
$$
Use empty levels for nonpositive indices. The positive balls from a vertex $x$, obtained by walks of one through $i$ steps, form an ordinary list with $R=G$. Another ordinary list expands from any nonempty $T$ by taking $F_1=T$ and $F_{i+1}=F_i\cup N^+(F_i)$.

A **restart** at disjoint sets $S,Z$ has $F_1=S,\ F_2=S\cup Z$. Restrict the outgoing arcs of $S$ to $S\cup Z$ and retain all other arcs. After the second step add all available out-neighbours. We use this only when the degree conditions above hold. Every vertex of $F_i\setminus S$ is reached from $Z$ within $i-2$ steps. Every vertex of $T_i$, $i\ge3$, has a predecessor in $T_{i-1}$.

[Levels](../formal/CH/Levels.lean) defines the lists and [NewList](../formal/CH/NewList.lean) checks the restart.

## 2. Controlling a suffix

The [weighted order estimate](growth.md#3-from-layer-inequalities-to-ordinary-growth) gives a vertex with at most $|X|/(g-25)$ out-neighbours in any nonempty induced subgraph $X$. For $|X|\le2r$ this bound is at most $10m$. We call this the small-row estimate. The weighted form can also be used on any induced subgraph of girth at least $g'\ge240$, with coefficient $g'-25$.

Here are the integer cut bounds from [WideCut](../formal/CH/WideCut.lean) and [WideGrowth](../formal/CH/WideGrowth.lean). In a nonempty prefix $P$, let $X\subseteq D\subseteq Q$ be the last one, two and three layers, respectively. The same argument works for arbitrary nested sets if within $P$ only $D$ can send to $X$ and only $Q$ can send to $D$. Suppose the internal outdegree bounds on $P\setminus D,(P\cap D)\setminus X,P\cap X$ are $r_0,b,p>0$. For $1024\le u\le g$ the inequalities
$$
 2|P|+ur_0\le2gr_0,\quad 32|Q|\le ur_0,\quad
 32|D|\le ub,\quad 32|X|\le up \tag{3}
$$
are incompatible. Indeed the [two-mark estimate](reverse.md#1-a-cut-with-two-exceptional-sets) gives
$$
 g/2-25\le (1/2+1/g)|P|/r_0 + |Q|/r_0+|D|/b+|X|/p
 \le g/2+1-u/4+3u/32.
$$
This gives a contradiction. The mark proof permits any positive $b,p$, since taking larger multipliers wherever two rules overlap only helps the row estimates.

Use the three pairs
$$
 (u,b)=(\lfloor g/4\rfloor,K),\quad(t,B),\quad(H-1,C).
$$
In each case $300r\le ub$ and $1000(w+b)\le u$. Apply the cut bound to the retained relation $R$, whose girth is at least $g$. Assume $f_i+ur\le gr$. The first inequality of (3) holds for $P=F_i,\ r_0=r-w$, since $2gw\le ur$. If $i\ge2$, or all arcs are retained when $i=1$, then
$$
             u\Delta_i\le64(\lambda_i+\lambda_{i-1}). \tag{4}
$$
For a positive loss all top rows send at least $\Delta_i$ inside. Use (3) with $X$ empty, $D=T_i$, $Q=T_i\cup T_{i-1}$, and the middle degree $\Delta_i\le 2r_0$. In particular two layers totalling at most $4r$ give $\Delta_i\le b$.

**A small graph consequence.** In an ordinary expansion starting at $F_1=Y$ with minimum degree at least $d$ on rows used for expansion, suppose through level $i$ that $f_i+ud\le g'd$ in a graph of girth at least $g'$, with $1024\le u\le g'$ and $192d<u$. Then
$$
                         f_i\ge |Y|+(i-3)d. \tag{5}
$$
Indeed at a first failure at $j+1$ we have $j\ge3$, $f_j-f_{j-2}<3d$ and a loss of at least one. Formula (4) with $w=0$, $r=d$ contradicts $192d<u$. The proof only needs the rows in the reached set.

Let $S_i$ be the set of points of $T_i$ that cannot reach $F_{i-1}$ inside $F_i$ in $G$. Equivalently it is the largest subset of $T_i$ closed under arcs with endpoint in $F_i$. Whenever $i\ge2$ or $R=G$, its out-neighbours lie in $S_i\cup T_{i+1}$.

**Return estimate.** Suppose $i\ge3$ or $R=G$, the last three layers total at most $5r$, $f_i+ur\le gr$, and $100(\lambda_i-r)_+\le u$. Put $c=(\lambda_i-r)_++b$. Then fewer than $c$ vertices of $T_i$ can return. Each such vertex can return within $c$ steps. Indeed, if possible keep exactly $c$ returning vertices in order of increasing distance to $F_{i-1}$ and drop the rest of $T_i$. Each kept vertex has a retained internal arc. Each preceding-layer vertex still has at least $b$ outgoing arcs inside. The earlier rows retain at least $r-w$. Now (3) applies with $X$ the kept set, the last two and three original layers as $D,Q$, and $p=1$. This is impossible. A shortest return through fewer than $c$ returning vertices takes at most $c$ steps. In particular when $\lambda_i\ge r-b$,
$$
          |S_i|\ge r-2b,\qquad \Delta_i\le10m. \tag{6}
$$
The latter follows by the small-row estimate on $S_i$.

**Suffix control.** We will use segments specified by
$$
 j\ge l+6,\quad f_j+ur\le gr,\quad 100(e+lb)\le u,\quad
 f_j-f_{j-k}\le kr+e\quad(0\le k\le l+3). \tag{7}
$$
For $0\le s\le l$, we have
$$
 r-b\le\lambda_{j-s}\le r+e+sb,\qquad |S_{j-s}|\ge r-2b. \tag{8}
$$
Read backwards. If the preceding $s$ layers in this count total at least $s(r-b)$, the next three together have size at most $3r+e+sb\le4r$, by subtraction from (7). The next one has size at most $r+e+sb$. Apply (4) at $j-s-1$ for the lower bound and then (6) at $j-s$. This proves (8) by induction. The relevant files are [Seal](../formal/CH/Seal.lean) and [History](../formal/CH/History.lean).

Call $j$ **eligible** when (7) holds with $(l,u,b,e)=(H,t,B,B)$. A useful test is the following. Suppose $j\ge H+6$, $f_j+tr\le gr$, and for $k\le H+3$ all suffix sizes are at most $kr+v$ where $0\le v<\Delta_j$. The last two layers total less than $3r$, hence $v<\Delta_j\le B$ by (4). Since $100(B+HB)\le t$, this proves eligibility.

## 3. An exact count of low rows

Let $S$ be a nonempty induced graph on at most $2r$ vertices with all internal outdegrees at least $d\ge1$, so $d\le10m$. Write
$$
 L=\{x\in S:d^+_S(x)\le2m^{19}\},\qquad A=\{x\in S:d^+_S(x)=d\}.
$$
We will prove the two assertions
$$
\begin{aligned}
 |L|&\ge(g-1)d+1, \tag{9}\\
 |L|\le gd+\epsilon\quad&\Longrightarrow\quad
 |A|\ge g-2\epsilon\ \text{ and every vertex of }S
 \text{ reaches }A\text{ within }g-M\text{ steps}. \tag{10}
\end{aligned}
$$
Length zero is allowed in the second assertion.

### 3.1. A small hitting set and shortcuts

Choose $Z\subseteq S$ with $|Z|\le5000m^{16}$ meeting every high row $x\in S\setminus L$ in at least $d+1$ distinct out-neighbours. Here is a deterministic construction. Run $d+1$ passes, covering each row still in need of a new neighbour. In pass $k+1$ require coverage only for rows with exactly $k$ previously selected neighbours. There are at least $m^{19}$ unselected choices per required row. For any current family of $p$ such rows, at most $8m^{15}$ greedy choices reduce the unhit family to size at most $p/m$. Indeed while more than $p/m$ remain, some point hits more than $p/(8m^{15})$ of them by incidence counting and $|S|\le8m^{33}$. Repeat this reduction 34 times. The original number of rows is less than $m^{34}$, so all are covered. This uses at most $(10m+1)34\cdot8m^{15}\le5000m^{16}$ points.

On $B_0=L\cup Z$ retain the original internal arcs and add an arc $x\to z$ for any two-step walk $x\to y\to z$ through a high vertex with $z\in Z$. Denote the graph by $D_0$. If a row has lost an original neighbour, that neighbour is high and supplies $d+1$ targets. Thus the minimum degree is at least $d$, and every vertex outside $A$ has degree at least $d+1$. Every point of $S$ is in $B_0$ or sends to it. A simple cycle or simple path uses at most $|Z|$ shortcut arcs, whose targets are distinct. It expands to a walk costing at most $|Z|$ extra steps. In particular $D_0$ has girth at least $g'=g-|Z|$.

See [Sampler](../formal/CH/Sampler.lean), [ShortPaths](../formal/CH/ShortPaths.lean) and [Little](../formal/CH/Little.lean). The implementation also permits a shortcut through any other intermediate point.

### 3.2. Keeping the final unit in (9)

Suppose $|L|\le(g-1)d$. A sink strongly connected component $C_0$ of $D_0$ has an internal predecessor at every vertex. Some $x\in C_0$ is high or has a high neighbour in $S$. Otherwise $C_0\subseteq L$ and all original neighbours inside $S$ of vertices of $C_0$ lie in $C_0$. The [small-degree theorem](sparse.md) applied with $d<g$ contradicts $|C_0|\le(g-1)d$.

Every high vertex $y$ reaches a set $Y$ of at least $m^{19}$ low vertices within $10m^{14}$ steps. Indeed, as long as fewer have been reached, some reached high vertex sends at most $10m$ arcs into the reached high set. Thus we gain at least $m^{19}-10m$ fresh high vertices in a step if the low count is still below the target after that step. This cannot continue for $10m^{14}$ steps. Use a high $y$ reached from $x$ in at most one step.

Put $b_0=10^5m^{17}$, $i=g-2b_0$. At least $b_0$ vertices in $C_0$ reach $x$ within $b_0$ steps in $D_0$ by tracing predecessors, since $b_0<g'$. None can be reached from $Y$ within $i-1$ steps in $D_0$. Otherwise two shortest paths in $D_0$ and the original walks give a positive closed walk of length at most
$$
 1+10m^{14}+i-1+b_0+2|Z|<g.
$$
The walk is positive since $y$ is high and $Y$ is low.

Expand from $Y$ with initial index 1 in $D_0$. At level $i$ the size is at most $(g-1)d+|Z|-b_0$, which is at most $(g'-10^4m)d$. Here $(|Z|+10^4m)d+|Z|\le b_0$. Apply (5) with $u=10^4m$ to get at least $m^{19}+(i-3)d$ vertices. This is impossible since $(2b_0+3)d+|Z|<m^{19}$. This proves (9). See [InnerCore](../formal/CH/InnerCore.lean) and [LowCount](../formal/CH/LowCount.lean).

### 3.3. Many rows of minimum degree

Give each vertex of $D_0$ unit mass and add one unit at a chosen successor of each vertex in $A$, counting each chosen successor at most once. Every row now has mass at least $d+1$. Therefore
$$
 (g-|Z|-25)(d+1)\le |L|+|Z|+|A|.
$$
As $(|Z|+25)(d+1)+|Z|\le10^5m^{17}\le\epsilon$, this proves the size bound in (10).

If a start in $D_0$ avoids $A$ through level $i=g-2M$, the expanded set has size at most $gd+\epsilon+|Z|$. This is at most $(g'-10^4m)(d+1)$, so (5) with degree $d+1$ gives at least $1+(i-3)(d+1)$ vertices. This exceeds the upper bound, since $(2M+|Z|+10^4m+3)(d+1)\le33\cdot10^6m^{31}$ and $g\ge m^{32}$. Expand a shortest path and allow one step to enter $B_0$. Its length is at most $g-2M+|Z|\le g-M$. This proves (10). See [ManyMin](../formal/CH/ManyMin.lean) and [ReachMin](../formal/CH/ReachMin.lean).

## 4. A trial bound with one increase

Assume $0\le a\le r$ and **at every eligible index of every list**, $\lambda_{j+1}\ge a$. For any particular list with
$$
 f_1+t\ge a,\quad f_2+t\ge2a,\quad
 f_p+t\ge pa+U,\qquad 2\le p\le\lfloor g/2\rfloor+1,\quad 0\le U\le r,
$$
we have
$$
                   f_i+20m^{30}\ge ia+U\quad(p\le i\le g-H). \tag{11}
$$
Use the trial inequality $f_i+E_i\ge ia+U\mathbf1_{i\ge p}$ from $i=0$ onwards, with
$$
 E_i=t+K\big(\min(i,J)+\min((i-p)_+,J)\big)+10m(i+2+t-g)_+.
$$
Clearly $E_i\le20m^{30}$ through the required range. Suppose there is a first failure at $j+1$. We have $j\ge2$ and $j+1\ne p$. Let $v=f_j+E_j-ja-U\mathbf1_{j\ge p}\ge0$. Then
$$
 \lambda_{j+1}+v+E_{j+1}-E_j<a,\qquad
 f_j\le(j+2)r.
$$
Every suffix of length $k$ in the prefix has size at most $kr+v$, with a possible additional $U$ if it crosses the increase at $p$.

* If $j<J$ or $p\le j<p+J$, then $j+2+\lfloor g/4\rfloor\le g$. The last two layers total at most $4r$. By (4) $\Delta_j\le K$, already paid for by $E_{j+1}-E_j$.
* Otherwise the suffixes through length $H+3$ have no extra term. If $j+2+t\le g$, the eligibility test applies, impossible.
* In the remaining case $j+1+H\le g$. Use $u=H-1$ and $b=C$. The last three layers total at most $4r$. By (4) at $j,j-1$ we have $v<\Delta_j\le C$ and $\lambda_j\ge r-C$. Also $\lambda_j\le r+v$. Thus (6) gives $\Delta_j\le10m$, again paid for by $E_{j+1}-E_j$.

This proves (11). With $U=0$ the same floor without the increase holds at every $i$ with $i+H\le g$. See [EndCost](../formal/CH/EndCost.lean) and [Trial](../formal/CH/Trial.lean).

## 5. A maximum loss exists

Assume first that no eligible index has a positive loss. Thus (11) holds with $a=r$. Call a vertex **marked** if it is a low row of a set $S$ with
$$
 r-2B\le |S|\le 2r,\quad d^+_S(y)\ge1\quad(y\in S),
 \qquad N^+(S)\subseteq S\cup Y,\quad |Y|\le r
$$
for some $Y$. Write $\mathcal Y$ for the marked set. Let $F_i(x)$ be the positive ball from $x$ in $G$ and $f_i(x)$ its size. For $i\le\lfloor g/2\rfloor$ we claim
$$
           f_i(x)+\frac{K}{g}|F_J(x)\cap\mathcal Y|\ge ir. \tag{12}
$$
Use the floor of the displayed allowance with $J$ temporarily replaced by $\min((i-1)_+,J)$. Suppose there is a first failure at $j+1$. The first step holds. With $v$ the excess over this trial bound at $j$, we have $0\le v<\Delta_j$, $f_j\le(j+1)r$ and all suffixes have size at most $kr+v$ for their respective lengths $k$. For $j>J$ this gives eligibility, a contradiction. For $j\le J$ apply (4) with $u=\lfloor g/4\rfloor$ at $j$ and, when $j>1$, at $j-1$. Then $v<\Delta_j\le K$ and $r-K\le\lambda_j\le r+v$. By (6), $|S_j|\ge r-2K$. Every member sends at least one arc inside, and all exits are in $T_{j+1}$ of size below $r$. By (9) with $d=1$ at least $g$ marked vertices belong to $T_j$. The allowance therefore increases by at least $K$ at step $j+1$, excluding failure. This proves (12).

For each marked $x$ and $i\in\{\lfloor(g-1)/2\rfloor,\lfloor g/2\rfloor\}$,
$$
                           f_i(x)\ge ir+\lfloor g/3\rfloor. \tag{13}
$$
Indeed take its witness $S,Y$, and restart at $S,Z=N^+(x)\setminus S$. With $d_x=d^+_S(x)\le2m^{19}$ we have $r-d_x\le|Z|\le r$. Since $Z\subseteq Y$, the rows of $S$ lose at most $d_x\le w$ arcs. Apply (11) with $p=2$ and $U=(|S|+|Z|-2r)_+$. The three starting conditions follow from $2B+d_x\le t$. Every point outside $S$ at level $i+1$ is in $F_i(x)$, giving at least $ir-d_x-20m^{30}$ points there. Inside $S$, starting with $d_x$ points, one gains at least one point per step while the reached set has size less than $g$, since it then has a sink. Thus at least $d_x+i-1$ more points are reached, as $d_x+i-1\le g$. This proves (13).

At every vertex the incoming positive $J$-ball has size at most $tr+gB$. Indeed
$$
                       f_{g-t}(x)\ge(g-t)(r-B).
$$
At a first failure of this linear bound the excess $v$ is less than $r$, the last two layers total at most $3r$, and (4) with $u=t$ gives $\Delta_j\le B$, a contradiction. Disjointness of the two balls and the order assumption give the incoming bound. By (2),
$$
                 K(tr+gB)\le 40000m^{63}+2\cdot10^8m^{37}
                 \le\lfloor g/3\rfloor g .
$$
We can add $\lfloor g/3\rfloor\mathbf1_{\mathcal Y}(x)$ to the right of (12) at both central radii by (13). On summing over $x$, each marked point costs at most its gain, by counting the incoming $J$-ball. Thus the average $f_i$ is at least $ir$ for both radii. Their sum is strictly less than $N$ by [exchanging endpoints](distance-layers.md), a contradiction.

We may now fix the largest loss $d$ at an eligible step of any list, and set $a=r-d$. By (6)–(8),
$$
                    1\le d\le10m,\qquad a=r-d. \tag{14}
$$
At every eligible index the next layer has size at least $a$, and (11) holds with this $a$. We say that an eligible position **attains** the maximum if $\lambda_{j+1}=a$. The files [Reward](../formal/CH/Reward.lean), [Charges](../formal/CH/Charges.lean) and [Maximum](../formal/CH/Maximum.lean) prove this selection.

## 6. Counting ancestors with a short delay

Use a segment satisfying (7). Assume additionally
$$
       l\ge50m+4,\quad b\ge10m,\quad e+(l+2)b\le E,\quad 100E\le g.
$$
Write $P_s=S_{j-s}$ for $1\le s\le l$. Choose a target set $A$ and $2g/3\le z\le r$ such that each point of $P_1\setminus A$ has at least $z$ neighbours in $P_1$. We allow distance zero to $A$. Put
$$
 R_{s,k}=\{x\in P_s:\operatorname{dist}(x,A)\le s-1+k\},\qquad
 z_{s,k}=|R_{s,k}|,\qquad R_{s,-1}=\varnothing .
$$
We need the following bounds.
$$
\begin{aligned}
 z_{s,0}&\ge z-6E\ge g/2, \tag{15}\\
 R_{s,k}&=P_s\qquad(k\ge1,\ s-1+k\ge40m). \tag{16}
\end{aligned}
$$

If the set at $(1,k)$ is not all of $P_1$, some point of its complement has at most $10m$ neighbours in the complement. It avoids $R_{1,k-1}$ and sends at least $z$ inside $P_1$. Consequently $z_{1,k}\ge z_{1,k-1}+z-10m$. For $s<l$, when $R_{s+1,k}\ne P_{s+1}$ the same argument gives
$$
 z_{s+1,k}\ge z_{s+1,k-1}+z_{s,k}+r-\lambda_{j-s}-10m . \tag{17}
$$
Indeed the chosen row avoids both prior sets in this formula, and sends only to its own panel $P_{s+1}$ and $T_{j-s}$.

Let $D_s=f_{j-1}-f_{j-s}$, so $|D_s-(s-1)r|\le E$ by (7) and (8). At $k=0$, induction using $D_{s+1}-D_s=\lambda_{j-s}$ gives
$$
 z+(s-1)r\le z_{s,0}+4E+(s-1)b+D_s.
$$
When a set is full use $|P_s|\ge r-2b$ directly, and otherwise use (17). This proves (15). Now for $k\ge1$ and $R_{s,k}\ne P_s$ we have
$$
                         4z_{s,k}\ge(s-1+k)g .
$$
For $s=1$ use the first-layer calculation successively in $k$. In the induction on $s$, a nonfull set gains at least $g/4$ over $z_{s-1,k}$ by (15), (17) and $\lambda_{j-s+1}\le r+E$. Its predecessor set could not have been full, since $r-2b+g/4>r+E$. This proves the assertion, hence (16), using $|P_s|\le2r\le8gm$.

For $40m\le n\le l$ at least $nr-2E$ vertices of $F_{j-1}\setminus F_{j-1-n}$ reach $A$ in $n$ steps or fewer. Take all $P_s$ with $s\le n$ by (16). With $n=l-1$ add $R_{l,0}$ as well. Thus
$$
       |\{x\in F_{j-1}:\operatorname{dist}(x,A)\le l-1\}|
         \ge(l-1)r+z-8E. \tag{18}
$$
See [Bands](../formal/CH/Bands.lean), [Direct](../formal/CH/Direct.lean), [Delay](../formal/CH/Delay.lean) and [Pack](../formal/CH/Pack.lean).

## 7. First use of the reverse count

Take **any** attaining $j$. Let $S=S_j,\ Y=T_{j+1},\ L=\{x\in S:d_S^+(x)\le2m^{19}\}$. We have $|Y|=a$, $|S|\ge r-2B$, and $S$ has minimum internal degree at least $d$. Hence $|L|\ge(g-1)d+1\ge g$.

Retain in $Z\subseteq Y$ just those vertices missed by fewer than $t$ points of $L$. Every point of $L$ misses at most $2m^{19}$ exits since its whole row has size at least $r$. Thus
$$
 t|Y\setminus Z|\le2m^{19}|L|\le16m^{52},\qquad |Y\setminus Z|\le w.
$$
Use (18) with $l=H$, $u=t$, $e=b=B$, $E=10^5m^{28}$, and
$$
 A=\{x:|N^+(x)\cap L|\ge t\},\qquad z=|L|-4t.
$$
Here $2g/3\le z\le r$ since $|L|\le\lambda_j\le r+B$. Each point of $P_1\setminus A$ sends at least $r-\lambda_j+|L|-t\ge z$ inside $P_1$. Every point of $A$ reaches **each** point of $Z$ in two steps, possibly through different intermediates.

Restart at $S,Z$ and call the new list $G_i$. It is permitted since all omitted arcs from $S$ end in $Y\setminus Z$. Put $p=g-H$. The vertices counted in (18) lie in $F_{j-1}$ and reach each point of $Z$ within $H+1$ steps. They are disjoint from $G_p$. Indeed $S$ itself is disjoint from $F_{j-1}$ and an overlap outside $S$ would yield a positive closed walk of length at most $H+1+p-2=g-1$. Thus
$$
                  |G_p|+|L|\le pr+5t, \tag{19}
$$
using $8E\le t$ and $N\le(g-1)r$. Also $|G_1|+t\ge a$, $|G_2|+t\ge2a$ by the bounds on $|S|$ and $|Z|$.

Use (11) with zero increase to obtain $|G_p|\ge pa-20m^{30}$. We deduce
$$
                         |L|\le gd+\epsilon . \tag{20}
$$
As $j$ was arbitrary, (10) applies at **every** attaining index, including those in new lists. In particular, there are at least $g-2\epsilon$ points of $S_j$ sending to all of $T_{j+1}$. Indeed a row of internal degree $d$ must use every one of the $r-d$ exits.

Conversely (9) and (19) give $|G_p|\le pa+5t$. Write $F$ for this new list and return to the notation $f_i,T_i,\lambda_i$. For $2\le i\le\lfloor g/2\rfloor+1$,
$$
                     ia-20m^{30}\le f_i\le ia+40m^{30}. \tag{21}
$$
The lower bound holds also for $i=0,1$. If the upper bound failed, use (11) with an increase $U=40m^{30}$ at that $i$. It would imply $f_p\ge pa+20m^{30}>pa+5t$. This single increase suffices to control all early prefixes. See [ExitSet](../formal/CH/ExitSet.lean), [FirstBand](../formal/CH/FirstBand.lean) and [Almost](../formal/CH/Almost.lean).

## 8. Two record minima

We choose two positions $i<j$, each satisfying the following conditions when denoted by $v$.
$$
\begin{gathered}
 s_0\le v+2\le L_0,\qquad
 v-1,\ v,\ v+1\ \text{all attain the maximum loss},\\
 f_v-f_{v-k}\le kr\quad(0\le k\le v).
 \tag{22}
\end{gathered}
$$
We also require $h=j-i\ge s_0$. In particular
$\lambda_v=\lambda_{v+1}=\lambda_{v+2}=a$.

For $n=2s_0$ and $5s_0$, minimize $10 f_w-(10a+1)w$ over $0\le w\le n$. Comparing to $n$ using (21) gives $n-w\le600m^{30}$. For every $0\le k\le w$ we have
$$
             10(f_w-f_{w-k})\le10ka+k. \tag{23}
$$
Hence all suffixes here are bounded by $kr$. Since $w\le L_0$, (21) gives $f_w\le (L_0+1)r$. Apply (7) with $j=w,\ l=H+6,\ u=\lfloor g/4\rfloor,\ b=K,\ e=0$. By (8), each of $w-1,w-2,w-3$ satisfies the suffix test with excess at most $3K\le B$ through length $H+3$. They are all eligible. Thus the last three layers through $w$ have sizes at least $a$. Formula (23) at $k=3$ and integrality force equality in each. Taking $v=w-2$ gives the desired attaining indices. For $k\ge1$ subtract $2a$ from the bound at $k+2$ in (23), using $(k+2)/10\le k$ and $a+1\le r$ to get the suffix condition at $v$. The two choices are far enough apart. See [Records](../formal/CH/Records.lean).

**Exact forward bound from either position.** For $v$ satisfying (22), we have
$$
                    f_{v+n}-f_v\ge na \tag{24}
$$
as long as $f_v+na+tr\le gr$. Indeed at a first failure at $v+n=k+1$, put $e'=f_k-f_v-(k-v)a\ge0$. Then $\lambda_{k+1}+e'<a$ and $f_k+tr\le gr$. Any suffix ending at $k$ has size at most its length times $r$ plus $e'$ by the trial bound before failure and the suffix condition at $v$. This makes $k$ eligible, a contradiction. The same proof works for an ordinary list from $v=0$ if the desired bound holds through level $H+6$, since any failure then occurs with $k\ge H+6$.

Consequently
$$
 |F_{j-1}\setminus F_i|\ge(h-1)a,\qquad
 |W_{g-h}|\ge(g-h)a, \tag{25}
$$
where $W_1=T_j,\ W_{k+1}=W_k\cup N^+(W_k)$ is the final ordinary list. For the first assertion $f_i+(h-1)a+tr\le gr$ follows from $j\le L_0$ and (21). For the second, $W_k$ contains $T_j,\ldots,T_{j+k-1}$ by the immediate-predecessor property. Hence $|W_k|\ge ka$ through $k=H+6$ by (24) at $j$ and $|T_j|=a$. The continuation is allowed since $h\ge t$. See [ExactTail](../formal/CH/ExactTail.lean).

## 9. Excluding backward arcs

Let $u\le L_0$ be any attaining index of this list. Write $A_u=\{x\in S_u:d^+_{S_u}(x)=d\}$, $P=F_{u-1}$. Every point of $F_u$ reaches $A_u$ within $g-M$ steps. For $S_u$ this follows from (10) and (20). For $P$, observe that $100|P|\le g^2$ by (21), $r\le4gm$ and $L_0=60000m^{30}$. A point of $P$ with no arc to $A_u$ has at least
$$
                  r-w-\lambda_u+|A_u|\ge3g/4
$$
out-neighbours in $P$, because the retained arcs stay inside $F_u$. Start at any point in $P$. While no reached point sends to $A_u$, some reached point has at most $|P|/(g-25)<g/4$ neighbours among the reached points of $P$. Thus at least $g/2$ new points of $P$ can be reached at each step. This gives a path to $A_u$ within $\lfloor g/4\rfloor+1$ steps. For $T_u\setminus S_u$ the return estimate gives a path into $P$ of length at most $2B$. The total time is at most $g-M$ in all cases.

Since every point of $A_u$ sends to the whole next layer, and each subsequent vertex has an immediate predecessor, we deduce
$$
                     N^+(T_k)\cap F_u=\varnothing
                   \qquad(u<k\le L_0). \tag{26}
$$
Otherwise the return edge closes a positive walk of length at most $(g-M)+1+(k-u-1)+1<g$. In particular $S_v=T_v$ for $v=i,i+1,i+2,j$, and none of $T_{i+2},\ldots,T_{j-1}$ sends to $F_{i+1}$. See [FastPrefix](../formal/CH/FastPrefix.lean) and [NoBack](../formal/CH/NoBack.lean).

## 10. Second use of the reverse count

Now apply Section 6 at the later selected index $j$ with
$$
 l=h=j-i,\quad u=\lfloor g/4\rfloor,\quad b=K,\quad
 e=0,\quad E=10^9m^{31}.
$$
The assumptions follow from (22), $i\ge10$, $h+2\le L_0$ and $(h+2)K\le E$. Take $A$ to be the set of vertices sending an arc to $A_j$, and $z=g-2\epsilon$. Each member of $P_1\setminus A$ sends at least $r-\lambda_j+|A_j|\ge z$ arcs inside $P_1$.

The outermost set $P_h=T_i$ has at least $(g-1)d+1$ low rows by (9). Each of these must hit $R_{h-1,0}$ in $T_{i+1}$, as $|R_{h-1,0}|\ge g/2$ by (15), $|T_{i+1}|=a$ and a low row has at most $2m^{19}$ neighbours in $T_i$. By (26) it has no earlier neighbours. Thus
$$
                    |R_{h,0}|\ge(g-1)d+1. \tag{27}
$$
Every member of $R_{h,0}$ reaches $A_j$ within $h$ steps. The same is true of $T_{i+1}=P_{h-1}$ by (16) with $k=1$.

In $Y=F_{j-1}\setminus F_{i+1}$ at least $(h-2)r-2E$ vertices reach $A$ in at most $h-2$ steps by the count after (17). We have $|Y|\le(h-2)r+E$ by the bound for $D_{h-1}$. Hence at most $3E$ exceptions remain. A vertex of $Y$ sends only to $Y\cup T_j$ by (26) and the list property. The exceptions together with $T_j\setminus A_j$ total at most
$$
                     3E+r-g+2\epsilon<r .
$$
So every vertex of $Y$ reaches $A_j$ within $h$ steps as well.

Therefore all vertices of the disjoint union $U=R_{h,0}\cup(F_{j-1}\setminus F_i)$ reach every point of $T_{j+1}$ within $h+1$ steps. None belongs to $W_{g-h}$ from (25). Indeed a path from $T_j$ into $U$ must first leave $T_j$ through $T_{j+1}$ by (26). At most $g-h-2$ steps remain, which would close a walk of length at most $g-1$. Finally (25) and (27) give
$$
 \begin{aligned}
 N&\ge |W_{g-h}|+|U|\\
  &\ge(g-h)a+(h-1)a+(g-1)d+1\\
  &=(g-1)r+1 .
 \end{aligned}
$$
This is the required contradiction. See [SecondBand](../formal/CH/SecondBand.lean), [AllAncestors](../formal/CH/AllAncestors.lean), [WideExact](../formal/CH/WideExact.lean) and the [cycle statements](../formal/CH/Polynomial.lean).

The proof requires the scale inequalities in (2). In particular it leaves the general case of directed girth four unresolved.
