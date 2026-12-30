# Counting ancestors before a small exit

[Research map](../main.md) · [Compression](growth.md) · [The boundary case](sparse.md)

**[Lean theorem](../formal/CH/Reverse.lean).** Suppose a finite nonempty digraph has girth at least $g$ and minimum outdegree at least $r$. We prove the following extension of the [integer-layer argument](sparse.md).

$$
g\ge 10^7,\qquad 1\le r\le \frac65g
\quad\Longrightarrow\quad N>(g-1)r.
$$

With $q=\lceil N/r\rceil$, take $g=q+1$. If $q\ge9\,999\,999$ and $5r\le6(q+1)$ there is a simple directed cycle of length at most $q$. A sufficient pair of conditions is $N>9\,999\,998r$ and $6N>(5r-7)r$, since $6N\le 6qr$ then forces $5r\le6q+6$.

The part $r\le g$ has a [separate Lean proof](../formal/CH/Sparse.lean). Here $r=g+k$, $1\le k\le g/5$. The idea is to find a layer reached from many vertices of the preceding layer and to count ancestors of those vertices inside the earlier levels. The first count allows an error of order $k$. It forces a second list to have two consecutive layers of minimum size. Repeating the count gives a bounded error, then four consecutive minimum layers, and finally no error.

All sizes in this note are **numbers of vertices**. Set

$$
h=\lfloor 0.215g\rfloor,\quad L=g-1-h,\quad J=\lfloor 0.22g\rfloor,
\quad n=\lfloor g/2\rfloor,\quad m=g-1-n,\quad E=k+10000.
$$

Thus $E\le0.201g$. Write $N(X)$ for the union of the open out-neighbourhoods of vertices of $X$. A list starts at any nonempty $F_1$, with $F_0=\varnothing$ and $F_{i+1}=F_i\cup N(F_i)$ for $i\ge1$. Write $T_i=F_i\setminus F_{i-1}$, $b_i=|F_i|$. Every arc advances at most one level. Taking $F_1=N(\{x\})$ gives the positive balls through radius $g-1$.

## 1. A cut with two exceptional sets

Put $K=g-25$, $H=\lceil g/2\rceil-25$, $c=1/2+1/g$. By the [layer inequality](growth.md#2-a-layer-inequality), for nested sets $X\subseteq M\subseteq Q\subseteq D$ with $D$ nonempty, if inside $D$ only $M$ can send to $X$ and only $Q$ can send to $M$, and the rows on $D\setminus M,M\setminus X,X$ send at least $r,t,p$ into $D$, respectively, then for $0<t,p\le r$,

$$
H\le c|D|/r+|Q|/r+|M|/t+|X|/p . \tag{1}
$$

Give each vertex mass $1/r$ and mark the last two levels. We can enlarge the cardinalities used on the right.

**Cut lemma.** Keep the same incidence hypotheses. Assume $|M|\le8r$, $|Q|\le15r$. Take nonnegative parameters $u,e,v$, with $v$ an integer, and suppose

$$
\begin{gathered}
v\le r,\quad e\le0.7g,\qquad |X|\le r+v+e,\qquad
|D|/r+e+u\le0.99g. \tag{2}
\end{gathered}
$$

It is impossible to have the three row bounds $r,r-u,v+2$, respectively. When $v\ge10$ we may replace the last condition in (2) by $|D|/r\le0.65g,\ e+u\le1.2g,\ u\le0.5g$.

We give the details because the factor $1/2$ on $e+u$ below matters. Every nonempty subset of $X$ has a vertex sending at most $d$ into it, where $d=1$ for $v\le3$ and $d=3$ otherwise. Indeed $|X|<2K$ in the first case and $|X|<4K$ in the second. Thus $D=X$ is already impossible. Repeatedly remove such a vertex, and retain in $X$ just the initial segment of size

$$
a=\max(0,\lceil |X|-r+u+4000\rceil)
$$

in this order. The retained top rows lose at most $d$ neighbours, and the middle rows retain at least 4000 neighbours. For $v\ge1$ use (1) with $t=4000$ and $p=v+2-d\ge2$ (if $X$ was empty one may take $p=1$). The last term is at most
$(v+e+u+4001)/(v+2-d)\le(e+u)/2+2003$.

For $v=0$ every retained vertex has an arc into $D\setminus X$ or to a previously retained vertex. Choose one such parent for each retained vertex. Define depth starting with depth zero on $D\setminus X$ and increasing by one from parent to child. Mark for extra weight the retained vertices of odd depth having at least one child. There are at most $a/2$ of them, since we can pair each with a distinct child of even depth.

Use the same auxiliary graph as in the proof of (1), with potential 2 on the retained top, 1 on $M\setminus X$ and 0 elsewhere. Use the masses counted by the first three terms of (1), with $t=4000$, and add one unit at each vertex of extra weight. All row checks away from the top are unchanged. A vertex at depth one inherits an auxiliary row at lower potential. Every vertex of depth at least two has an extra-weight parent or grandparent on the top, hence has an auxiliary arc to a vertex of mass at least one. Thus the last term in (1) can be replaced by $a/2$ in this case. In particular nothing is required of a deleted vertex.

In both cases we obtain

$$
H\le 0.495g+1+15+8r/4000+2003 < g/2-25,
$$

a contradiction. For the alternative hypotheses with $v\ge10$ we have $p\ge9$ in the nonempty top case and the last term is at most $(e+u)/9+2003$. Here $H\le0.325g+1+15+8r/4000+1.2g/9+2003$ is again impossible. This proves the lemma. We may also use it with some middle rows having fewer than $r-u$ neighbours if these rows still have at least 4000 neighbours **after** the trimming, since this is all the proof uses.

## 2. Forward growth and a rigid interval

For any list starting with $|F_1|\ge r-1$,

$$
b_i\ge i(r-1)\qquad (1\le i\le L). \tag{3}
$$

At a first failure at $j+1$ put $v=b_j-j(r-1)$. Then $0\le v<r$, the last layer $X=T_j$ has size at most $r+v$, and it sends at least $v+2$ per row into $D=F_j$. Use the last two and three layers for $M,Q$ respectively, taking the whole prefix when needed. Their sizes are at most $2r+v,3r+v$ by subtraction. The cut lemma with $e=u=0$ gives a contradiction.

For $0\le E_0\le E$, if $b_L\le L(r-1)+E_0$ and $E_0$ is an integer, then

$$
|T_i|\ge r-1\quad(1\le i\le L),\qquad
\sum_{i=1}^L (|T_i|-r+1)\le E_0. \tag{4}
$$

First $b_p\le p(r-1)+E_0$ for every $p\le L$. Otherwise raise the trial bound from $i(r-1)$ to $i(r-1)+E_0+1$ at every $i\ge p$. At a first subsequent failure repeat the preceding argument with $e=E_0+1$. The size bounds on the last two and three layers increase by at most $E_0+1$. Also $b_j/r\le0.785g+1$ since $j\le L-1$ and $v<r$. Thus (2) still holds. This contradicts the hypothesis at $L$. Now if $|T_{j+1}|\le r-2$, apply the cut lemma to $F_j$ with $v=u=0,e=E_0$ using (3) and the upper bounds just proved. This proves (4).

## 3. Vertices sending to an entire next layer

We will use the following local facts at indices $1\le j\le0.64g$ with $b_j\le jr+E+1$, $|T_j|\le r+100$ and the last at most three layers together of size at most $5r$. Put $T=T_j$, $Z=T_{j+1}$, $P=F_{j-1}$. Define $S\subseteq T$ to be the vertices that cannot reach $P$ inside $F_j$.

**Few returns.** We have $|T\setminus S|\le200$. Indeed at $j=1$ there are no returns. Otherwise, if enough vertices return, retain 200 in increasing order of distance to $P$ inside $F_j$, deleting the rest of $T$. Each retained vertex sends at least one into the restricted set and the preceding layer retains at least 100 neighbours. Use (1) with $t=100,p=1$ and the last two and three layers. It would give $H\le0.32g+2+15+8r/100+200$, impossible. The same argument, retaining all of $T$ when it has fewer than 200 vertices, excludes $S=\varnothing$ for $j\ge2$. At $j=1$ the starting set is nonempty.

Now suppose $|Z|=r-1$. Each vertex of $S$ has at least one out-neighbour in $S$ and sends only into $S\cup Z$. In particular $|S|\ge g$. Write $A$ for the vertices of $S$ with exactly one out-neighbour in $S$. They send to **every** member of $Z$. We have

$$
|A|\ge 2K-|S|,\qquad d:=|T\setminus A|\le 2k+250. \tag{5}
$$

To prove this, give every vertex of $S$ weight one and add one at each distinct internal successor of a vertex of $A$. This costs at most $|A|$ extra units. All internal outgoing weights are at least two. Apply validity of $K$ to this weighting.

Every vertex of $S$ reaches $A$ inside $S$ in at most $h$ steps. Otherwise start there and count the closed set reached within $i$ steps. For $i<h$, all reached vertices have at least two internal out-neighbours. If the set has fewer than $g$ vertices it is acyclic, so one of them has no out-neighbour in the set. The set then grows by at least two. At time $h$ this gives at least $\min(g,1+2h)>2k+250$ vertices of $S\setminus A$, impossible.

## 4. A late occurrence is necessary

From now on assume $N\le(g-1)r$. We claim there is a list with an index $J\le j\le n$ satisfying

$$
b_j-b_{j-i}\le ir\quad(1\le i\le j),\qquad |T_{j+1}|=r-1 . \tag{6}
$$

Suppose otherwise. We use (6) also at earlier indices. For any list and any integer $1\le b_*\le\min(r,b_1)$ we have, for $1\le t\le n+1$,

$$
b_t\ge b_*+(t-1)r-
\#\{1\le i<t:(6)\text{ holds at }i\}. \tag{7}
$$

Indeed, at a first failure at $j+1$ let $a$ be the trial bound on the right at $j$, and $v=b_j-a$. The last $i$ layers have size at most $ir+v$ by the upper bound $r$ on each trial increment, including the initial one. Also $0\le v<r$ and every top vertex sends at least $v+1$ into $F_j$. If $v>0$ use the cut lemma with parameters $v-1,e=1,u=0$. If $v=0$ and the top sends at least two per row, use it with $v=e=u=0$. Thus $v=0$ and the next layer has size exactly $r-1$, giving (6) and forcing the subtraction of one in (7). This contradicts failure.

For each instance of (6) through $n$ choose a shortest cycle in its $S$ from Section 3. Such a cycle exists by the internal outdegree bound. Let $Y$ be the union of their vertices over all lists. By assumption all subtractions in (7) occur before $J$. For ordinary positive balls around $x$ and $t=m,n$, disjointness of the layers gives

$$
b_t^+(x)\ge tr-\frac{|B_J^+(x)\cap Y|}{g}. \tag{8}
$$

For $x\in Y$ use a witnessing cycle $C\subseteq S$. Write $a_x$ for the number of neighbours of $x$ inside $S$. At most one lies on $C$, by minimality of that cycle, so $a_x\le1+|S|-g\le1+k$. Start another list at $N(\{x\})\setminus S\subseteq Z$ with base $r-a_x$. Its first $t$ levels are disjoint from $S$, since any vertex in $S$ reaches $A$ within $h$ steps and $t+h<g$. From $x$ we can reach those levels, $t$ distinct vertices along the cycle, and $a_x-1$ further neighbours inside $S$. By (7) this gives $b_t^+(x)\ge tr+t-J$. Thus we may add $(t-J)\mathbf 1_Y(x)$ to the right side of (8).

For every $y$, by (3) and disjointness of opposite balls,

$$
b_J^-(y)\le(g-1)r-1-(g-1-J)(r-1)<g(m-J).
$$

Here $g-1-J\le L$. Sum (8) with the additional term and exchange the endpoints of the paths counted in the fraction. This gives $\sum_x b_t^+(x)\ge Ntr$ for both $t=m,n$. Adding contradicts the [complementary-ball bound](distance-layers.md), proving the claim.

At a late occurrence, $r-1\le |T_j|\le r$. For the lower bound, if $|T_j|=r-v-2$ with $v\ge0$, the preceding layer has size at most $2r-|T_j|=r+v+2$ by (6). The cut lemma on $F_{j-1}$ with $e=2,u=0$ is a contradiction.

## 5. The reverse count

We give one argument to be used three times. Suppose $J\le j\le0.64g$ and

$$
\begin{gathered}
b_j\le jr+E,\qquad b_j-b_{j-q}\le qr+E\quad(1\le q\le j),\\
r-1\le |T_j|\le r,\qquad |T_{j+1}|=r-1,\qquad |T_{j-1}|\le r+100.
\end{gathered} \tag{9}
$$

Use $P,T,Z,S,A,d$ from Section 3 and put $B=T_{j-1}$. Let $U_i$ be the vertices of $P$ that can reach $A$ within $i$ steps, staying in $P$ until the last step. Thus $U_0=\varnothing$. Write $D_i=U_i\setminus U_{i-1}$ and $u_i=|U_i|$.

### The first two steps

We have $D_1\subseteq B$ and

$$
|D_1|\ge r-d-20,\qquad |B\setminus U_2|\le200 . \tag{10}
$$

If the first bound fails, in $P\setminus D_1$ the surviving vertices on $B$ send at least $r-d-|D_1|>20$ inside, because they cannot send to $A$. The preceding layer sends at least $r-|D_1|>20$. Use the [one-mark bound](growth.md#2-a-layer-inequality) on the last two levels together, which have size at most $3r$ by (9) and $|T|\ge r-1$. Since the retained rows have at least 21 neighbours this gives $H\le0.32g+2+5+3r/21<H$. The set in use contains $F_{j-2}\ne\varnothing$.

Thus $|B\setminus D_1|\le d+120$. A vertex of $B\setminus U_2$ cannot hit $A$ or $D_1$ and therefore sends to $F_{j-2}$, since $2d+120<r$. Apply the few-returns bound of Section 3 to $B$ for the second inequality.

### Later steps

Suppose $0\le\mu\le 2k+300$ and $|D_1|\ge r-\mu$. For $2\le i\le h$ suppose there are $0\le\epsilon_i\le E$ with

$$
b_j-b_{j-i-2}\le (i+2)r+\epsilon_i,\qquad
j+\mu+\epsilon_i\le0.98g,\qquad \mu+\epsilon_i\le0.45g. \tag{11}
$$

Write $c_i=|B\cap D_{i+1}|$ and $\alpha_i=10\mathbf 1_{\{c_{i+1}>0\}}$. Then

$$
|D_i|\ge r-1-c_i-\alpha_i\quad(2\le i\le h),\qquad
u_h\ge |D_1|+(h-1)(r-1)-11|B\setminus U_2|. \tag{12}
$$

Suppose $i$ is the first failure, with $|D_i|=r-2-c_i-v$, $v\ge\alpha_i$. The $c_i$ count disjoint subsets of $B\setminus U_2$, so $\sum_{i=2}^h(c_i+\alpha_i)\le11|B\setminus U_2|\le2200$. Hence $u_i\ge i(r-1)-\mu-2201-v$. Every vertex of $U_{i+q}$ lies in the last $i+q$ layers of $P$, by the forward advance condition. Subtracting $|T|$ and $u_i$ from the appropriate tail bounds in (9) and (11) gives

$$
\begin{aligned}
|D_{i+1}|&\le r+v+e,\qquad e=i+\mu+\epsilon_i+2202,\\
\sum_{s=1}^q |D_{i+s}|&\le qr+v+i+\mu+E+2202\qquad(q=2,3).
\end{aligned} \tag{13}
$$

Use the following sets in the cut lemma:

$$
\begin{aligned}
D&=P\setminus (U_i\cup(B\cap D_{i+1})),\qquad X=D_{i+1}\setminus B,\\
M&=D\cap(X\cup D_{i+2}\cup B),\\
Q&=D\cap(M\cup D_{i+3}\cup T_{j-2}).
\end{aligned}
$$

A vertex sending to $D_s$ inside $P$ belongs to $U_{s+1}$. A vertex sending to $B$ in $P$ belongs to $B\cup T_{j-2}$. These give the required incidence conditions. For a row on $X$ the only possible losses are $D_i$ and $B\cap D_{i+1}$, leaving at least $v+2$. Rows on $M\setminus (X\cup B)$ cannot send to $U_i$ and lose at most $c_i$. Rows outside $M$ keep $r$.

For the remaining middle rows, on $B\cap D$, there is a possible loss of $d$ more neighbours in $T$, since these rows cannot send to $A$. A backward arc into $X$ could cause further losses when trimming. This is precisely why the $\alpha_i$ are included. If $c_{i+1}=0$, none of $B\cap D$ can send to $X$, since such a sender would have distance $i+2$. So these rows retain at least $r-d-c_i>4000$ even on deleting the whole top. We may use the cut lemma with $u=c_i$ by the last observation in Section 1. If $c_{i+1}>0$, use $u=d+c_i$ and the version for $v\ge10$.

Here are the size checks. By (9) and (13), $|M|\le8r$ and $|Q|\le15r$, and $D\setminus X$ contains $F_{j-i-2}\ne\varnothing$. Also $|D|/r\le j-i+2$ by subtracting the lower bound on $u_i$ from $b_j-|T|$. In both cases $e\le0.7g$ by (11). In the first case $|D|/r+e+c_i\le j+\mu+\epsilon_i+2404\le0.99g$. In the second, $|D|/r\le0.65g$, $u\le0.5g$ and $e+u\le1.2g$. Either way we reach a contradiction. This proves (12).

### Restarting from the exit

Start a new list at $Z$, with sets $G_1=Z$, $G_{s+1}=G_s\cup N(G_s)$. Its $L$-th set misses $S\cup U_h$. Indeed each vertex there reaches $A$ within $h$ steps, followed by one arc to any vertex of $Z$. An intersection with $G_L$ would give a positive closed walk of length at most $(L-1)+h+1=g-1$. Since $P$ and $T$ are disjoint, (12) gives

$$
|G_L|\le (g-1)r-|S|-|D_1|-(h-1)(r-1)+11|B\setminus U_2| . \tag{14}
$$

## 6. The first two restarts

**First restart.** Take the late occurrence in Section 4. Condition (9) follows from (6), $|T|\ge r-1$ and $|B|\le 2r-|T|\le r+1$. For (11) take $\mu=d+20$, $\epsilon_i=0$ throughout. Since $d=|T|-|A|$, the first inequality in (10) and (5) give

$$
|S|+|D_1|\ge |S|+|A|+r-|T|-20\ge 2g-70.
$$

Using $|B\setminus U_2|\le200$ in (14) we get $|G_L|\le L(r-1)+E$.

**Finding two consecutive minimum layers.** Use this new list, now calling its levels $T_i$ again. Put $e_i=|T_i|-(r-1)$ and $P_s=\sum_{i=1}^s e_i$. By (4), all $e_i\ge0$ and $P_L\le E$. Choose the first $j\ge J$ with

$$
e_j=e_{j+1}=0,\qquad e_{j-1}\le100 .
$$

Such an index exists and $j\le J+2E+2<0.64g$. Indeed, for any interval $[J,s]$ before the chosen pair, the disjoint consecutive pairs starting at $J,J+2,\ldots$ each cost at least one unit of $P_s$. A pair with positive excess pays one unit there. If both terms are zero, the preceding term is greater than 100 and can pay one additional unit. The latter indices are distinct, so there is no overcount. Thus

$$
P_s\ge\lfloor(s-J+1)/2\rfloor\quad(J\le s<j),
$$

and if no pair had appeared by the claimed bound the same count would exceed $E$.

**A better first reverse layer.** Now $|T|=|Z|=r-1$ and $|B|\le r+100$, so Section 3 applies at $j-1$ as well as $j$. In $B$ we have a nonempty subset sending only to itself and $T$, with an internal out-neighbour at every vertex. On a shortest cycle in this subset each vertex sends at most $1+|B|-g\le k+101$ into $B$. Thus each must hit $A$, since $d+k+101<r$. It follows that

$$
|D_1|\ge g . \tag{15}
$$

For the reverse count (9) follows from (4). In (11) use $\mu=k$ and $\epsilon_i=E-P_{j-i-2}$. Indeed the total excess on the last $i+2$ layers is at most $\epsilon_i$. If $j-i-2\ge J$, the lower bound on $P_s$ gives

$$
j+k+\epsilon_i\le (j+i+J+3)/2+k+E<0.98g.
$$

Here $j\le0.64g$, $i\le0.215g$, $J\le0.22g$. If $j-i-2<J$ the same estimate follows from $j<i+J+2$. Also $k+\epsilon_i\le0.45g$.

**Second restart.** Since $|S|\ge r-1-200$, equations (14) and (15) for the next new list imply $|G_L|\le L(r-1)+10000$.

## 7. Four consecutive minimum layers

Use the new list from the second restart. By (4) at most 10000 layers have size different from $r-1$. We can find four consecutive layers

$$
T_{j-2},\ T_{j-1},\ T_j,\ T_{j+1}
\quad\text{of size }r-1
$$

inside $[J,\lfloor0.24g\rfloor]$, since that interval contains more than 10000 disjoint blocks of four.

There are no arcs from $T_{j-1}$ to $F_{j-2}$ and none from $T_j$ to $F_{j-1}$. To see this, consider either of these layers $T_s$. In $T_{s-1}$ choose the set $A_0$ from (5) sending to all of $T_s$. Every vertex of $F_{s-1}$ can reach $A_0$ sufficiently quickly, as follows. Put $P_0=F_{s-2}$. Starting from any vertex of $P_0$, let $R_a$ be its closed ball of radius $a$ inside $P_0$. If $R_a$ sends no arc to $A_0$, its vertices all send at least $r-2k-250$ into $P_0$. Some vertex of $R_a$ sends at most $|R_a|/K$ into $R_a$. Consequently

$$
|R_{a+1}\setminus R_a|\ge r-2k-250-|P_0|/K>g/2,
$$

using $|P_0|\le0.24gr+10000$. In particular there is a path to $A_0$ in at most $\lceil0.58g\rceil$ steps, since otherwise the reached set would exceed $|P_0|$. Every vertex of $T_{s-1}\setminus A_0$ can first reach $P_0\cup A_0$ in at most $2k+250$ steps. Indeed every vertex of $T_{s-1}$ sends at least one into $F_{s-1}$, and the exceptional set has fewer than $g$ vertices. Now use the arc from $A_0$ to any given vertex of $T_s$. An arc back to $F_{s-1}$ would close a walk of length at most $\lceil0.58g\rceil+2k+252<g$, as claimed.

Hence in Section 5 we now have $S=T$ and $B\setminus U_2=\varnothing$, the latter by the direct-return observation in (10). Equation (15) holds again. Conditions (9) and (11) hold with $\mu=k$ and $\epsilon_i=10000$. By (12) we obtain $u_h\ge g+(h-1)(r-1)$.

Finally start one last list at $Z$. Its $L$-th set has size at least $L(r-1)$ by (3), and is disjoint from $T\cup U_h$ by the argument for (14). Therefore

$$
N\ge g+(h-1)(r-1)+(r-1)+L(r-1)=(g-1)r+1,
$$

the required contradiction.

## 8. Verification

In [Core.lean](../formal/CH/Core.lean) we avoid choosing shortest cycles. In a set $S$ with no sink, repeatedly delete a vertex with no incoming edge from the remaining set. Deletion preserves the outgoing condition, and a last vertex cannot be deleted. The remaining set $C$ has size at least $g$. Each $x\in C$ has at least $g-1$ vertices of $C$ reaching it in zero through $g-2$ steps, by growing the closed backward ball one vertex at a time in an acyclic set. None of these vertices receives an arc from $x$. Thus $a_x+g\le |S|+1$ for all $x\in C$. Positive balls in $S$ start at $a_x$ vertices and grow by at least one until reaching size $g$. These two facts give the counts needed in Sections 4 and 6.

| Argument | Lean entry points |
| --- | --- |
| Sections 1 and 2 | [Pairing](../formal/CH/PairTrim.lean), [cut](../formal/CH/ReverseCut.lean), [growth](../formal/CH/ForwardStep.lean), [tight lists](../formal/CH/TightList.lean) |
| Sections 3 and 4 | [Returns](../formal/CH/Returns.lean), [common exits](../formal/CH/Trap.lean), [charges](../formal/CH/Event.lean), [average](../formal/CH/Late.lean) |
| Section 5 | [Reverse distances](../formal/CH/Ancestors.lean), [first two steps](../formal/CH/FirstTwo.lean), [cut verification](../formal/CH/Barrier.lean), [induction](../formal/CH/ReverseStep.lean) |
| Sections 6 and 7 | [First restart](../formal/CH/Restart.lean), [second restart](../formal/CH/SecondStart.lean), [no returns](../formal/CH/FastHit.lean), [last count](../formal/CH/Last.lean) |

See the [build and audit instructions](../formal/README.md) for a check of the final cycle statements.

The numerical constants are chosen for slack. The argument still needs many vertices with an entire common set of exits, and enough space between the radii used for the two counts. It does not address arbitrary $r/g$ or small girths.
