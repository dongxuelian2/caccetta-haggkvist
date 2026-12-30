# A proposed sharp asymptotic bound for the additive error

[Research map](../main.md) · [Growth estimates](growth.md) · [End growth](end-growth.md) · [Incoming balls](incoming.md)

**Claim.** For all sufficiently large integers $g$, uniformly in the integer $r\ge1$, every finite digraph of girth at least $g$ and minimum outdegree at least $r$ satisfies

$$
\frac Nr>g-1-g^{-1/34}. \tag{1}
$$

Here $N$ is the number of vertices. The corresponding infimum of $N/r$ is at most $g-1$ by the circular examples $N=(g-1)r+1$ and $r\to\infty$. Thus the constant term is sharp in the limit. We make no claim that the exponent is optimal. This still leaves a gap to the strict inequality $N/r>g-1$.

This is a research draft. The argument uses only the three linked notes, with no numerical rank computations. The cut and growth estimates draw on the preprints credited in [Growth estimates](growth.md). We give the selection and iteration arguments in detail to make them checkable.

## 1. Suppose the assertion fails

Consider a graph violating (1) at a sufficiently large $g$, and put $\gamma=g^{-1/34}$. Keep exactly $r$ outgoing arcs at each vertex and assign each vertex mass $1/r$. We have

$$
W=N/r\le g-1-\gamma,\qquad |N(v)|=1
$$

for every $v$, where $N(v)$ denotes the open out-neighbourhood and $|X|$ denotes mass. All estimates below hold uniformly for such graphs. Put

$$
\delta=\gamma/16,\qquad \eta=\gamma/32,\qquad
\zeta=\gamma/32,\qquad \theta=\eta/8,\qquad
c_*=\theta\zeta/4.
$$

Use the parameters of the [selection lemma](incoming.md), in particular

$$
\tau=2^{-24}\gamma^3<\min(\delta/20,\delta c_*/10,\gamma/100),\qquad
R=\lceil\gamma^{-5}\log g\rceil,\quad Q=\lceil\gamma^{-15}\rceil.
$$

Say $a\in[0,1]$ is **attained** in this graph if we can choose a root $x$ and an integer radius $s\in[R,Q]$ with

$$
b_s^-(x)\ge s-\delta,
\qquad L=g-1-s,
$$

and one of the following.

1. For some $1\le k\le g/4$, $b_k(x)\ge k+a$.
2. There is a set $S$ as in the outside list of [End growth](end-growth.md), with $|S|\le2$ and $c\ge1/2$. With $\alpha=|N(x)\cap S|$ we have $I_L(x,S)-\alpha\ge a$, where $I_L(x,S)$ is the positive mass reached in at most $L$ steps inside $S$, excluding $x$.

Initially $a=0$ is attained. Indeed take $s=R$. The preliminary estimate $b_s(v)\ge s(1-24/g)=s-o(\gamma)$ holds for every $v$, so the equality of the incoming and outgoing means supplies $x$. Use $k=1$.

## 2. Finding a layer at a larger value

Suppose $a$ is attained. Disjointness of the positive out-ball through $L$ and the incoming ball through $s$ gives

$$
b_L(x)\le W-b_s^-(x)\le L-\gamma+\delta.
$$

Use the list in [End growth](end-growth.md) corresponding to the attainment. In case 2, $b_L(x)\ge z_L+I_L(x,S)$, since the two endpoint sets are disjoint. In both cases (A) gives

$$
\frac1g\sum_{i=1}^{L-1}d_i\ge a+\gamma-\delta-O(1/R),
\qquad d_i=\min\{1,g(1-|Z_{i+1}|)_+\}. \tag{2}
$$

The upper bound on $b_L$ ensures (B). Put $d_0=a+\gamma/2$. If $d_0>1$, (2) is already impossible. Otherwise at least $\gamma g/4$ indices in $[\eta g,(1-\eta)g]$ have $d_i\ge d_0$ for large $g$. Indeed the two omitted ends cost at most $2\eta+O(1/g)$ in (2) and each qualifying term contributes at most one beyond $d_0$.

Apply the [selection lemma](incoming.md) to these indices. Denote the selected index by $i$ and its **new** radius by $s'$ to distinguish it from the old $s$. Set

$$
T=Z_i,\quad P=F_{i-1},\quad F=P\cup T,\quad
\beta_y=|N(y)\cap F|,\quad f(y)=1-\beta_y \quad(y\in T).
$$

Then $|T|=1+o(\gamma^4)$, $|Z_{i+1}|\le1-d_0/g$ and every vertex of $T$ sends at least $d_0/g$ into $F$. Use $H_i$ of the lemma, with $A_i=|H_i|\ge\tau-o(\gamma^4)$. Call $y\in H_i$ suitable for the incoming bound if $b^-_{s'}(y)\ge s'-\delta$. By (D), the mass in $H_i$ failing this test is at most

$$
(\tau/\delta)A_i+o(\gamma^3). \tag{3}
$$

This is less than $A_i/10$ and less than $c_*/2$ for large $g$. By (E) and Markov's inequality, all but mass $o(\gamma^3)$ in $H_i$ satisfy, at the possibly different radius $q\in[R,Q]$,

$$
|B^+_q(y)\setminus F|\ge q-\tau-\delta. \tag{4}
$$

We will pass from $a$ to $a'=a+\gamma/4$. Note that $a'\le1-\gamma/4$ since $d_0\le1$.

## 3. When a return to the preceding levels is available

For $y\in T$ let $p(y)$ be the length of a shortest walk inside $F$ to $P$, with value $\infty$ if none exists. Only arcs with tail in $T$ are needed before the first hit. Write

$$
D_j=\{y\in T:p(y)=j\},\qquad
U=\{y\in T:\beta_y\le\tau/2\},\qquad
h=\lfloor\theta g\rfloor.
$$

By the selection lemma $U\subset H_i$.

First suppose that either all of $U$ has $p(y)\le h$, or the mass of $\{y\in U:p(y)\le h\}$ is at least $c_*$. In the second alternative choose a member of this latter set satisfying the incoming bound and (4), using (3). It has $f(y)\ge1-\tau/2$.

In the first alternative all of $T$ reaches $P$ within $h+O(1/\tau)$ steps. Indeed, until a vertex of $U\cup P$ is reached, all vertices reached inside $F$ send more than $\tau/2$ into $F$. The closed reached set has mass at most $|T|$ and some vertex sends at most $|T|/(g-25)$ into it. It grows by at least $\tau/4$ per step while confined to $T\setminus U$. Since $1/\tau=o(h)$, the assertion follows with time to spare. Choose any $y\in H_i$ satisfying the incoming bound, (4), and $f(y)\ge\tau/4$. This is possible by (3) and the bound on the mass with $f<\tau/4$ in the selection lemma.

In either case put $k'=\lfloor 2\theta g\rfloor$. The mass reached inside $F$ by $y$ through $k'$ is at least one. A first hit on an ordinary preceding level gives the whole outgoing unit in $F$ at the next step. If the hit is on $S$, within bounded time it can reach $Z_1$ inside $S\cup Z_1$. Indeed, while inside $S$ the closed reached set has a vertex sending at most $|S|/(g-25)$ into it and at least $c$ into $S\cup Z_1$. This leaves time for one more step. None of these walks can return to $y$ since their lengths are less than $g$.

To count the exterior through $k'$, append to $F$ the outside vertices in their ordinary distance layers from $y$. Keep the arcs on $S$ into $S\cup Z_1$ and on $T$ into $F\cup N(y)$. These levels have the required row bounds for (C2) of [End growth](end-growth.md), since on $T$ the retained mass is at least $1-|Z_{i+1}|+f(y)\ge\tau/4$. Every appended row before the last sends one into the list through the next level. The new first layer has mass $f(y)$, and $|F|+k'\le(1-\eta/2)g$ for large $g$. Here $q\le Q< k'\le\gamma g/128$ for large $g$. By (4) apply (C2) with $p=q$ and $\omega=\tau+\delta$. The exterior through $k'$ has mass at least

$$
k'-\tau-\delta-k'/g-O(1/(\gamma g)).
$$

Adding the interior gives $b_{k'}(y)\ge k'+1-\tau-\delta-2\theta-o(\gamma)\ge k'+a'$. This proves attainment of $a'$ in case 1, with root $y$ and radius $s'$.

## 4. A lemma about a graph of bounded mass

We give a short reduction used in the other case. Suppose a nonempty graph of bounded mass and girth at least $g$ has all outgoing masses at least $b/g$, for $\gamma/4\le b\le1$. Let $V_0$ be a set of vertices such that all vertices outside it send at least $\epsilon=\tau/4$ in the graph. Then

$$
|V_0|\ge b-o(\gamma). \tag{5}
$$

Here $V_0$ must be nonempty for large $g$ by the order bound $g-25$.

Sample $O(\epsilon^{-1}\log g)$ vertices independently proportional to mass, and let $Z$ denote the set of sampled vertices. We can ensure both of the following. The mass outside $V_0$ with no neighbour in $Z$ is at most $g^{-3}$, and every member of $Z\setminus V_0$ has a neighbour in $Z$. Indeed if total mass is at most $B$, the chance of missing any fixed eligible neighbourhood in $M$ draws is at most $(1-\epsilon/B)^M$. Use Markov on missed mass and a union bound over the samples, conditioning on each sample and using the other $M-1$ draws for its own neighbourhood. Take $M$ a large enough constant times $B\epsilon^{-1}\log g$. For this sampling argument we take $B\ge1$. If there are no eligible rows take $Z$ empty.

Write $\# Z$ for the number of distinct sampled vertices. On $V_0\cup Z$ give vertices of $V_0$ their old mass and each member of $Z$ an extra $b/g$, using just $b/g$ for members outside $V_0$. Keep arcs within $V_0$. For each vertex of $V_0$ having a neighbour outside $V_0$ with an arc to $Z$, include one arc to such an endpoint of a two-step walk. For each vertex in $Z\setminus V_0$ retain an arc to $Z$. All outgoing masses are at least $b/g-g^{-3}$. A cycle expands into a closed walk at most $\# Z$ steps longer since each two-step replacement ends at a distinct member of $Z$ on that cycle. Thus the new girth is at least $g-\# Z$. The order bound gives

$$
|V_0|+\# Zb/g\ge (g-\# Z-25)(b/g-g^{-3}),
$$

proving (5) since $\# Z/g=O(\gamma^{31}\log g)=o(\gamma)$.

## 5. When few vertices return early

It remains to consider the case in which some vertex of $U$ has $p(y)>h$ and the mass of $U$ with $p(y)\le h$ is less than $c_*$. Choose an index $2\le t<h$ for which

$$
|U\cap D_t|\le\zeta/g,\qquad |D_{t-1}|\le g^{-1/3}.
$$

The first requirement excludes at most $c_*g/\zeta=\theta g/4$ indices, and the second excludes $O(g^{1/3})=o(h)$. Let

$$
S'=\{v\in T:p(v)>t\}\ \cup\ (D_t\setminus U).
$$

For a vertex of return time greater than $t$, all its neighbours in $F$ belong to $T$ and have time at least $t$. It loses at most $\zeta/g$ of that mass on restriction to $S'$. A retained vertex of time $t$ loses at most $g^{-1/3}+\zeta/g$ and originally sent more than $\tau/2$ into $F$, with $g^{-1/3}+\zeta/g=o(\tau)$. Consequently all vertices of $S'$ send at least $(d_0-\zeta)/g$ inside $S'$, and those outside $U$ send at least $\tau/4$ there for large $g$.

Apply (5) to the induced graph on $S'$ with $V_0=U\cap S'$. It gives $|U\cap S'|\ge d_0-\zeta-o(\gamma)$. Thus (3) allows a choice of $y\in U\cap S'$ satisfying the incoming bound. Write $\alpha'=|N(y)\cap S'|\le\tau/2$. Every vertex of $S'$ sends at least $1-\tau/2-o(1)$ into $S'\cup N(y)$. Indeed the lost mass within $F$ is $o(1)$, and all exits from $F$ lie in $Z_{i+1}$ of mass at most one, of which $N(y)$ covers $1-\beta_y$.

Finally scale masses in $S'$ by $g/(d_0-\zeta)$. The internal minimum outgoing mass is at least one. For $L'=g-1-s'$ use (A) of the end-growth note with no optional raise, taking the initial lower bound one. The lower bound on the scaled ball is $L'-1-O(1/s')$. Scaling back yields

$$
I_{L'}(y,S')-\alpha'
\ge (d_0-\zeta)(1-O(Q/g))-\tau/2-o(\gamma)
\ge a'.
$$

Here $Q/g=o(\gamma)$. The set $S'$ has mass at most two and its row bound can be taken to be $1/2$. This is attainment in case 2.

## 6. Conclusion

At a fixed sufficiently large $g$ the set of attained numbers is nonempty. It is bounded above by $1-\gamma/2$ by (2). Yet the argument just given increases any attained number by exactly $\gamma/4$. All size bounds and errors are uniform in the old and new choices, including the bound two on $|S|$, the lower row bound $1/2$, and both radius bounds. No error is accumulated from one application to the next. This contradicts the supremum property and proves (1).

**Remaining issue.** If the conjecture fails for $g\to\infty$, (1) forces $0\le g-1-N/r<g^{-1/34}$. In particular, apart from the integer case, the fractional part of $N/r$ would have to tend to one. The proof does not exclude either possibility and gives no conclusion for all small girths.
