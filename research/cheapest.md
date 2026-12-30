# The sum of the smallest outdegrees at large directed girth

[Research map](../main.md) · [Application to the order bound](three-halves.md) · [Weighted estimates](growth.md)

**Lemma.** Let $G$ be a nonempty digraph of order $n$, girth at least $g$ and minimum outdegree at least $D\ge1$. For sufficiently large $g$, the sum of its $(g-1)D$ smallest outdegrees is $O(n^2/g)$, with an absolute constant. If $(g-1)D>n$, pad the list of degrees with copies of $n$. This padding convention makes the lemma independent of the exact Caccetta–Häggkvist conjecture.

This is a proof draft. We count distinct neighbours and allow no repeated vertices on a simple path. The hypothesis on girth rules out all positive closed walks shorter than $g$. The proof uses the [weighted order estimate](growth.md) and its [two-mark refinement](../formal/CH/TwoMarks.lean). In particular $(g-25)D\le n$.

Write $L_x=\{v:d^+(v)\le x\}$, $l_x=|L_x|$, $M=(g-1)D$, and $a_+=\max(a,0)$. With integer $0\le x<n$ the required sum is
$$
                \sum_{x=0}^{n-1}(M-l_x)_+. \tag{1}
$$
We will control this sum without a logarithmic loss from treating the thresholds separately.

## 1. Sampling and shortening walks

If a family of at most $n$ rows each has more than $x>0$ targets in a set of size at most $n$, one can select at most $b$ targets leaving at most $n^2/(b x)$ rows unhit. For example, while more than this number are unhit, a target meets more than $n/b$ of them by counting incidences. One cannot make $b$ such selections without reaching the bound.

In a graph of girth at least $g$ suppose every vertex being discarded sends an arc to a retained point of $Z$. On the retained points keep the original arcs and add $v\to z$ for each two-step walk through a discarded point with $z\in Z$. A simple cycle in the new graph expands to a positive closed walk in the old one costing at most $|Z|$ extra steps, since shortcut targets on a simple cycle are distinct. Its girth is at least $g-|Z|$. The same extra cost applies to a shortest path. Give unit mass to each retained point and add $D$ units at each point of $Z$. Every row losing an arc receives a target of mass at least $D$.

Use
$$
         b=\lfloor g/10^4\rfloor,\qquad x_*=\frac{10^9 n^2}{g^2D}.
$$
For $x\ge x_*$ the sampling leaves at most $gD/10^4$ rows unhit for large $g$. Apply it to all high rows (vertices outside $L_x$), and discard the high vertices hit except for the sampled set $Z$ itself. The retained mass is at most $l_x+gD/10^4+(D+1)b$, and the minimum outgoing mass is at least $D$. Thus
$$
              l_x\ge (g-b-25)D-gD/10^4-(D+1)b\ge gD/2. \tag{2}
$$
If there are no high rows one can take $Z=\varnothing$.

## 2. A local inequality for the low part of a layer

Use the positive balls $F_i$ of any one root, the points reached by walks of lengths 1 through $i$. Write $T_i=F_i\setminus F_{i-1}$, $\lambda_i=|T_i|$, $\ell_i=|T_i\cap L_x|$ and set all levels of nonpositive index empty. Every arc from $F_i$ ends in $F_{i+1}$.

Suppose $x\ge x_*$, $1\le j\le\lfloor g/2\rfloor$ and
$$
                        |F_{j-1}\cap L_x|\le 3gD/5 .
$$
There is an absolute constant $C$ such that
$$
  D-\ell_j\le \frac{C}{g}(\lambda_{j-2}+\lambda_{j-1}+\lambda_j)
                + D\mathbf1_{\{2(\lambda_j+\lambda_{j+1})\ge x\}} . \tag{3}
$$
The last term will be charged to the **actual sizes** of just two consecutive layers.

It suffices to consider $\ell_j<D$, $2(\lambda_j+\lambda_{j+1})<x$ and $\lambda_{j-2}+\lambda_{j-1}+\lambda_j\le gD/10^3$. At $j=1$ any high point of $T_1$ would have all its neighbours in $T_1\cup T_2$ with fewer than $x$ targets. Hence $T_1$ is all low and has size at least $D$. Take $j\ge2$ and form the nonempty prefix portion
$$
       P= F_{j-1}\cup X,\qquad X=T_j\setminus L_x .
$$
Every point of $X$ has a neighbour in $F_{j-1}$ since it has more than $x$ neighbours and at most $\lambda_j+\lambda_{j+1}$ are in the last two available layers. Points of $T_{j-1}$ send at least $p=D-\ell_j>0$ arcs into $P$. All earlier rows send at least $D$.

Sample now only for high vertices of $F_{j-3}$, using targets in $F_{j-2}$, since every such row lies entirely within $F_{j-2}$ in the sense of its outgoing arcs. Keep all of the last three layers of $P$. Among the high vertices of $F_{j-3}$ discard the ones hit except those in $Z$. Add shortcuts and masses as above. The new girth bound is $g'=g-|Z|$ and the total mass is at most
$$
            3gD/5+gD/10^3+gD/10^4+(D+1)b < 0.61gD.
$$
All earlier rows still send at least $D$, and the penultimate rows send at least $p$. Each top vertex still has a neighbour on an earlier level. The shortcut targets are all in $F_{j-2}$. Thus only $A=T_{j-1}\cup X$ can send to $X$, and only $Q=T_{j-2}\cup A$ can send to $A$, even with the shortcuts.

Apply the [two-mark estimate](../formal/CH/TwoMarks.lean) with ordinary row bound $D$, penultimate bound $p$ and top $X$. In the version `two_marks_reach` the extra charge for the top is zero when every top vertex can step down. Indeed in the potential proof each such row inherits the row of a lower potential. Equivalently take the extra target set empty, since the condition on top rows without a downward arc is vacuous. We obtain
$$
 \frac{g'}2-25\le
    \left(\frac12+\frac1{g'}\right)0.61g
       +\frac{\lambda_{j-2}+\lambda_{j-1}+\lambda_j+Db}{D}
       +\frac{\lambda_{j-1}+\lambda_j}{p}.
$$
Here no extra weight is on $A$, as $Z\subseteq F_{j-2}$. The first two terms total less than $0.32g$ for large $g$, whereas the left side exceeds $0.48g$. This implies (3), for instance with $C=10^4$. In the omitted case of a larger three-layer sum the same constant works directly.

## 3. Sum all thresholds

Let $m=\lfloor(g-1)/2\rfloor$, $h=\lfloor g/2\rfloor$. Set
$$
        K_x(v)=\sum_{j=1}^{h}
                \mathbf1_{\{2(\lambda_j(v)+\lambda_{j+1}(v))\ge x\}} .
$$
For each $i=m,h$, summing (3) over the levels of a root $v$ gives
$$
          |F_i(v)\cap L_x|\ge iD-3Cn/g-D K_x(v).
$$
If the hypothesis on the low count stops holding, the count already exceeds $iD$. No layer size is charged more than three times in the first error.

Average the two inequalities over $v\in L_x$. The two average sizes sum to at most $l_x-1$. Indeed exchange the endpoints in the second count, and use disjointness of the positive forward and backward balls of the complementary radii, both restricted to $L_x$ and both missing the root. Hence by (2)
$$
       (M-l_x)_+\le 6Cn/g +\frac{2D}{l_x}\sum_{v\in L_x} K_x(v)
                   \le 6Cn/g+\frac4g\sum_{v\in V}K_x(v). \tag{4}
$$
For a fixed vertex, summing $K_x(v)$ over **positive** thresholds up to $n-1$ costs at most
$$
             \sum_{j=1}^h 2(\lambda_j(v)+\lambda_{j+1}(v))\le4n.
$$
This bounds the contribution of $x\ge x_*$ in (1) by $(6C+16)n^2/g$. The remaining thresholds contribute at most $(x_*+1)gD=O(n^2/g)$, using $n\ge(g-25)D$ and $D\ge1$. This proves the lemma.

## 4. Two useful variants

* At any threshold $x>0$, summing the cheapest degrees bounds the number of these rows costing more than $x$ by $O(n^2/(gx))$. In particular when $M\le n$, at least $M-O(n^2/(gx))$ rows have degree at most $x$. For $x<n$ this lower bound is valid also with padding.
* If $e$ vertices of a graph of order $n$ are only guaranteed one successor instead of $D$, put $D$ extra independent copies at a chosen successor of each exception. Identical copies project walks to walks and do not decrease girth. The new graph has minimum outdegree $D$ or greater and order at most $n+eD$. After using the lemma, discarding the extra copies and the original exceptions loses at most $e(D+1)$ selected vertices. Original degrees are bounded by the corresponding clone degrees.
