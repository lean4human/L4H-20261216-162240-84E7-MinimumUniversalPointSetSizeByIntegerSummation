# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The smallest universal point set from an integer sum

## Original statement

    Prove that for every $n$ the minimum size of a universal point set is $L-\lfloor\log_B Z\rfloor$. Prove both attainment and the lower bound for every universal set.

## Source or original work

    TOPP attributes the question to Bojan Mohar through János Pach. The integer formula is proposed here. It uses perturbation as in Scheucher, Schrezenmaier and Steiner and a radius estimate of Basu and Roy.

## Definitions and assumptions

    A universal set for order $n$ is a finite set in the real plane on which every simple planar graph on $n$ vertices admits an injective straight-line drawing. Edges meet only at common endpoints. No other vertex lies on an edge. The subset and labeling may depend on the graph. Set $L=n2^{n^2}$, $R=2^{2^{(L+10)^8}}$ and $b=1024(R+1)^2$, using $b=1$ instead when $n\le1$. Let $B=(b^2)^L+1$. Use every Boolean $n\times n$ matrix $a$, reading only entries strictly above the diagonal as edges. A map $p$ assigns the labels to cells of $\{0,\ldots,b-1\}^2$. Write $D(i,j,k)=\det(p_j-p_i,p_k-p_i)$. Give $s(a,p)$ value one if the cells are distinct, all distinct triples have nonzero determinant, and each two edges $ij,kl$ with four different ends satisfy $D(i,j,k)D(i,j,l)>0$ or $D(k,l,i)D(k,l,j)>0$. Otherwise give it value zero. Put $w(a,p)=s(a,p)+\prod_q(1-s(a,q))$, using all maps $q$. A batch $x$ selects one map $x_a$ per matrix. Let $u(x)$ be the number of distinct cells in all its maps together. Sum over every batch to obtain $$Z=\sum_x B^{L-u(x)}\prod_a w(a,x_a).$$
