# A necessary matrix identity for any counterexample

[Research map](../main.md) · [Lean reduction](../formal/CH/TraceReduction.lean) · [Stationary averages](stationary.md)

Fix $k\ge 2$. The problem is to show $N>kr$ for every digraph with minimum outdegree at least $r\ge1$ and no positive closed walk of length at most $k$.

## 1. Eliminating the boundary by substitution

A counterexample with $N=kr$ yields one with $N<kr$, with new values of the two parameters. Replace each vertex by a directed $(k+1)$-cycle and each arc by all arcs in the same direction between the corresponding copies. The new parameters are
$$
 N'=(k+1)N,\qquad r'=(k+1)r+1,\qquad N'=kr'-k.
$$
A closed walk using at least one external arc projects to a positive closed walk whose length is the number of external arcs. A walk staying inside a single copy cannot close in one through $k$ steps. Thus it suffices to exclude *strict* counterexamples. Replacing each vertex by an independent set of equal size then makes $r$ arbitrarily large with $N/r$ fixed.

## 2. Interpolating on the outgoing rows

Write $M_d$ for real $d$ by $d$ matrices. Under the graph assumptions there is a linear map $F:M_r\longrightarrow M_{N-r}$ satisfying
$$
  \operatorname{tr}(F(X_1)\cdots F(X_t))=-\operatorname{tr}(X_1\cdots X_t)
          \qquad(1\le t\le k). \tag{1}
$$
This identity applies to arbitrary ordered products, with no commutativity assumption.

Choose exactly $r$ outgoing neighbours $O_i$ at every vertex $i$. Let $V$ be an $N$ by $r$ matrix all of whose $r$-row submatrices are invertible. For instance use rows $v_i=(1,t_i,\ldots,t_i^{r-1})$ with distinct real $t_i$. Let $P_i$ select the rows indexed by $O_i$ in any order and put $U_i=(P_i V)^{-1}P_i$. Then $U_i V=I_r$.

Define $L(X)$ by taking row $i$ equal to $v_i X U_i$. This is linear in $X$, is supported on the arcs of the graph, and satisfies
$$
 L(X)V=VX .
$$
Choose a basis starting with the columns of $V$. In this basis every $L(X)$ has block form
$$
 \begin{pmatrix}X&*\\0&F(X)\end{pmatrix}.
$$
The same basis works for every factor. In the original vertex basis each diagonal entry of a product of $t$ lifted matrices vanishes for $1\le t\le k$, since a nonzero summand would specify a forbidden walk. Adding the traces of the diagonal blocks proves (1).

In particular the following **open linear algebra question** would be sufficient. Must every map satisfying (1) have output size $m\ge(k-1)r$? Even a lower bound $m\ge (k-1-o(1))r$ as $r\to\infty$ at fixed $k$ would suffice by Section 1. The reduction is one-way. A matrix map is not by itself a digraph.

For $k=2$, (1) makes $F$ injective because the trace pairing on $M_r$ is nondegenerate. Hence $m\ge r$. Equality would imply surjectivity and then $F(I_r)=I_m$, since $\operatorname{tr}((F(I_r)-I_m)F(X))=0$ for all $X$. This contradicts $\operatorname{tr}F(I_r)=-r$.

The [trace computation](../formal/CH/Products.lean), [interpolation](../formal/CH/Interpolate.lean) and [substitution step](../formal/CH/TraceReduction.lean) in Sections 1–2 have Lean proofs. The statement `CH.Trace.order_of_dimension` has an explicit `DimensionBound g` hypothesis. Here $g=k+1$. We prove this hypothesis only for $g=3$.

## 3. Extra structure inherited from a graph

Take matrices $E,Q$ for inclusion and projection of the chosen complementary space, so $QE=I_{N-r}$ and $QV=0$. Then $F(X)=Q L(X)E$. The block matrix
$$
                   \mathcal C=[F(E_{ab})]_{a,b=1}^r
$$
has rank at most $N-1$, with $E_{ab}$ a matrix unit. Indeed it is a sum over vertices $i$ of outer products with column $(v_{ia}Q e_i)_{a=1}^r$ and row $(e_b^\mathsf{T} U_i E)_{b=1}^r$. The $N$ columns in these outer products add to zero by $QV=0$.

There is also a diagonal extension. For $z\in\mathbb R^N$ replace $L(X)$ by
$$
               L(X,z)=L(X)+\operatorname{diag}(z)(I_N-L(I_r)).
$$
It still takes $V$ to $VX$. Its diagonal is $z$, and an off-diagonal step must be an arc. For any product of length at most $k$, the only contributions to its trace use diagonal steps alone. The corresponding quotient matrices $F(X,z)=Q L(X,z) E$ satisfy
$$
 \operatorname{tr}\left(\prod_{\ell=1}^t F(X_\ell,z_\ell)\right)
 =\sum_i\prod_{\ell=1}^t (z_\ell)_i-\operatorname{tr}\left(\prod_{\ell=1}^t X_\ell\right).
$$
In particular $F(0,e_i)$ is a rank-one idempotent. It is an outer product and its trace is one.

## 4. The strict version of the matrix bound fails

For $k=3$ and $r=2$, (1) alone permits $m=4$. Here is a rational example.
$$
 F\begin{pmatrix}x&z\\w&y\end{pmatrix} =
 \begin{pmatrix}
 x&z&x&0\\
 -w&y&0&y\\
 -2x-4y/3&0&-x-y&x\\
 0&-4x/3-2y&2y/3&-x-y
 \end{pmatrix}.
$$
For a direct check put $A=F(E_{11}), B=F(E_{22}), C=F(E_{12}), D=F(E_{21})$. The only words in these letters of lengths one to three with nonzero trace, up to cyclic rotation, are
$$
 A,\ B,\ A^2,\ B^2,\ CD,\ A^3,\ B^3,\ ACD,\ BDC .
$$
Each has trace $-1$. The corresponding matrix units give trace $+1$ on these same words and zero otherwise. Multilinearity gives (1). The [Lean example](../formal/CH/TraceExample.lean) verifies the identities directly for arbitrary inputs.

The example has $\operatorname{rank}\mathcal C=6$, exceeding the bound $N-1=5$ for a putative six-vertex graph with $r=2$. The example also lies at equality in the proposed non-strict bound. Neither it nor the reduction settles the linear algebra question for $k\ge3$.
