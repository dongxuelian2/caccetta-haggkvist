# Checking the directed-girth bounds

[Research map](../main.md) · [Order estimates](../research/finite.md) · [The exact sparse bound](../research/sparse.md) · [Counting ancestors](../research/reverse.md) · [Subquadratic condition](../research/bounded.md)

This is a standalone Lean 4 project. It fixes the Lean version in [lean-toolchain](lean-toolchain) and the Mathlib revision in [lakefile.toml](lakefile.toml). The manifest pins the transitive dependencies.

## Build

With Elan installed, run the following from this directory. The cache step avoids compiling Mathlib locally.

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The last command prints the axioms of the main results and shows the statements of the final theorems. In the checked build every reported dependency belongs to `propext`, `Classical.choice` and `Quot.sound`. No external graph theorem or numerical certificate is required. To see every declaration imported by the audit, start at [CH.lean](CH.lean).

## Statements

The vertex type is finite and nonempty. The graph is an arbitrary relation `D : V → V → Prop`, so outgoing neighbours are distinct. Opposite arcs are allowed. `CH.GirthAtLeast D g` rules out every positive closed walk of length below `g`. [Cycles.lean](CH/Cycles.lean) converts failure of this condition to a cycle with all vertices distinct before the final return. If loops are present, a loop is a cycle of length one. The statements therefore cover loopless digraphs directly.

Write $N$ for the number of vertices, $r>0$ for the lower bound on outdegree, and $q=\lceil N/r\rceil$. In Lean $q$ is `(Fintype.card V+r-1)/r` using division in the natural numbers.

| Theorem in `CH` | Hypotheses in addition to the graph and degree assumptions | Conclusion |
| --- | --- | --- |
| [`exact_ball_count`](CH/DiscreteGrowth.lean) | Girth at least $g\ge480$, $r<g$, $i\le\lfloor g/2\rfloor$ | At least $ir$ vertices reached in one through $i$ steps, at every root |
| [`boundary_order`](CH/BoundaryMean.lean) | Girth at least $g\ge480$, $r=g$ | $N>(g-1)r$ |
| [`exact_order`](CH/Sparse.lean) | Girth at least $g\ge480$, $r\le g$ | $N>(g-1)r$ |
| [`sparse_ceiling`](CH/Sparse.lean) | $N>478r$, $N>(r-2)r$ | A cycle of length at most $q$ |
| [`reverse_order`](CH/Reverse.lean) | Girth at least $g\ge10^7$, $5r\le6g$ | $N>(g-1)r$ |
| [`reverse_ceiling`](CH/Reverse.lean) | $N>9\,999\,998r$, $5r\le 6(q+1)$ | A cycle of length at most $q$ |
| [`quadratic_ceiling`](CH/Reverse.lean) | $N>9\,999\,998r$, $6N>(5r-7)r$ | A cycle of length at most $q$ |
| [`polynomial_order`](CH/Polynomial.lean) | Girth at least $g\ge10^{384}$, $r^{32}\le3^{32}g^{33}$ | $N>(g-1)r$ |
| [`polynomial_cycle`](CH/Polynomial.lean) | For an integer $k$ with $N\le kr$, $k+1\ge10^{384}$ and $r^{32}\le3^{32}(k+1)^{33}$ | A cycle of length at most $k$ |
| [`polynomial_ceiling`](CH/Polynomial.lean) | $q+1\ge10^{384}$, $r^{32}\le3^{32}(q+1)^{33}$ | A cycle of length at most $q$ |
| [`subquadratic_ceiling`](CH/Polynomial.lean) | $q+1\ge10^{384}$, $r^{65}\le3^{32}N^{33}$ | A cycle of length at most $q$ |
| [`finite_order`](CH/SharpOrder.lean) | Girth at least $g\ge480$ | $N/r>g-2-400/g$ |
| [`additive_one_margin`](CH/AdditiveOne.lean) | Girth at least $g\ge10^7$ | $32000N>(32000(g-2)+1)r$ |
| [`cycle_within_one`](CH/Cycles.lean) | $q\ge9\,999\,998$ | A cycle of length at most $q+1$ |
| [`cycle_at_ceiling`](CH/Cycles.lean) | $\lfloor N/r\rfloor\ge9\,999\,998$, $0<N\bmod r\le r/32000$ | A cycle of length at most $q$ |

## Reading the proofs

* [Balls](CH/Balls.lean) exchanges endpoints at complementary radii. [Preliminary](CH/Preliminary.lean), [Layers](CH/Layers.lean) and [Order](CH/Order.lean) establish uniform estimates on induced weighted graphs.
* [Trim](CH/Trim.lean) and [TrimmedCut](CH/TrimmedCut.lean) reduce the cost of the final layer. [SharpGrowth](CH/SharpGrowth.lean) gives the explicit bound through half the girth.
* [Slow](CH/Slow.lean), [Count](CH/Count.lean) and [Adaptive](CH/Adaptive.lean) turn small layers into extra growth from other vertices. [AdditiveOne](CH/AdditiveOne.lean) performs the final average.
* [IntegerTrim](CH/IntegerTrim.lean) and [Front](CH/Front.lean) retain a small integral set. [ForcedLoss](CH/ForcedLoss.lean) shows that any failure of a full step requires common exits. [Account](CH/Account.lean) counts each loss once, [BoundaryGrowth](CH/BoundaryGrowth.lean) adds a disjoint internal ball, and [BoundaryMean](CH/BoundaryMean.lean) exchanges endpoints to pay for all losses.
* [ReverseCut](CH/ReverseCut.lean) permits losses in a middle layer. [Trap](CH/Trap.lean) supplies common exits for part of the last layer and [Late](CH/Late.lean) locates an event far enough from the start.
* [Barrier](CH/Barrier.lean) handles arcs back into a trimmed set. [ReverseStep](CH/ReverseStep.lean) counts ancestors, [Restart](CH/Restart.lean) and [SecondStart](CH/SecondStart.lean) restrict the next list, and [Last](CH/Last.lean) gives the strict inequality. The cycle formulation is in [Reverse](CH/Reverse.lean).
* [WideCut](CH/WideCut.lean) and [History](CH/History.lean) control several consecutive layers. [Sampler](CH/Sampler.lean) and [Little](CH/Little.lean) construct a graph with shortcuts. [LowCount](CH/LowCount.lean) counts the low rows without rounding loss.
* [Trial](CH/Trial.lean) and [Maximum](CH/Maximum.lean) select a positive maximum loss. [Direct](CH/Direct.lean), [Delay](CH/Delay.lean) and [Pack](CH/Pack.lean) give the shared reverse estimates. The first application in [FirstBand](CH/FirstBand.lean) and [Almost](CH/Almost.lean) forces near equality.
* [Records](CH/Records.lean) locates two runs of equalities. [ExactTail](CH/ExactTail.lean) and [NoBack](CH/NoBack.lean) control growth and returns. [SecondBand](CH/SecondBand.lean), [AllAncestors](CH/AllAncestors.lean) and [WideExact](CH/WideExact.lean) count two disjoint sets. [PowerScale](CH/PowerScale.lean) and [Polynomial](CH/Polynomial.lean) eliminate the auxiliary parameter.
* [Products](CH/Products.lean) and [Interpolate](CH/Interpolate.lean) derive the matrix identity in [the trace note](../research/trace.md). [TraceReduction](CH/TraceReduction.lean) proves that the explicit hypothesis `CH.Trace.DimensionBound g` implies the desired order bound, and proves the hypothesis at $g=3$. [TraceExample](CH/TraceExample.lean) disproves a stronger, strict version of the matrix inequality at $g=4$. The general dimension inequality remains a separate question.
* [Grid](CH/Grid.lean), [Selection](CH/Selection.lean) and [Iteration](CH/Iteration.lean) check specific lemmas for the [asymptotic draft](../research/asymptotic.md). The draft's full asymptotic assertion and the unrestricted conjecture remain outside the formal results.

[Copies](CH/Copies.lean) and [Discount](CH/Discount.lean) check the integer-weight cut and the initial sampling estimate in the [small-outdegree draft](../research/cheapest.md). The sum of the smallest degrees and the resulting [stronger bounds](../research/three-halves.md) are still research proposals.

These files were developed with Codex. The exact hypotheses in the theorem statements determine the scope of the checked results.
