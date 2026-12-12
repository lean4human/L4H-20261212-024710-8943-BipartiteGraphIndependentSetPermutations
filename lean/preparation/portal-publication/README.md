# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Classifying independent set permutations of bipartite graphs

## Original statement

    For a finite simple graph $G$, let $i_k(G)$ be the number of its independent sets of size $k$, and let $\alpha(G)$ be the maximum size of an independent set. For each $m\ge 1$, characterize the permutations $\pi$ of $[m]=\{1,\ldots,m\}$ for which there is a finite simple bipartite graph $G$ with $\alpha(G)=m$ and
    $$
    i_{\pi(1)}(G)\le i_{\pi(2)}(G)\le\cdots\le i_{\pi(m)}(G).
    $$
    Give an explicit criterion in terms of the permutation and prove its necessity and sufficiency. The Lean target expresses the criterion as a single computable Boolean function of the one-line notation of the permutation, valid for all lengths.

## Source or original work

    Taylor Ball, David Galvin, Catherine Hyry, and Kyle Weingartner. Independent set and matching permutations. Section Four, Problem Four dot Five, on page sixteen of the second author manuscript version. The journal article appeared in the Journal of Graph Theory in 2022.

## Definitions and assumptions

    The graph may have any finite number of vertices, may be disconnected, and may have isolated vertices. The weak inequalities allow ties. The sequence counts sizes from $1$ to $m$.
