# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pendant paths give twin-free separation in both directions

## Original statement

    For a graph $G$ with adjacency matrix $A$ and diagonal degree matrix $D$, write $L=D-A$ for its Laplacian and $Q=D+A$ for its signless Laplacian. Multiplicity means algebraic multiplicity, the order of a real root of $\det(zI-X)$ for the matrix $X$, extended by zero at real numbers outside the spectrum. Write $\operatorname{mm}_X(G)$ for the largest algebraic eigenvalue multiplicity of the matrix $X$ on $G$. The metric dimension $\dim G$ is the minimum size of a set of vertices whose shortest-path distances distinguish every pair of vertices. A graph is twin-free if, for each pair of distinct vertices, some third vertex is adjacent to exactly one of the pair.
    
    The base graph $H$ is either the complete tripartite graph $K_{1,3,3}$ with part sizes $1,3,3$, or $K_2\vee(2K_2)$, the graph obtained by joining both ends of a single edge to all four vertices of two disjoint edges. For every integer $t\ge1$, form $H_t$ by attaching a separate path of $t$ edges at each vertex of $H$, identifying only its depth-zero endpoint with that vertex.
    
    In both cases $H_t$ is connected and twin-free. For $H=K_{1,3,3}$, $(\dim H_t,\operatorname{mm}_L(H_t),\operatorname{mm}_Q(H_t))=(4,4,5)$. For $H=K_2\vee(2K_2)$, the same triple is $(3,2,3)$. The first family satisfies only the Laplacian equality and the second only the signless Laplacian equality. For each fixed base, distinct positive integers $t$ give nonisomorphic graphs.
    
    For either base and either choice $X=L,Q$, let $P_{t+1}$ be the path with vertices at depths $0,1,\ldots,t$, and let $E_{00}$ have a one at entry $(0,0)$ and zeros elsewhere. For each eigenvalue $\mu$ of $X(H)$, the block $X(P_{t+1})+\mu E_{00}$ has simple spectrum. Blocks for distinct $\mu$ have disjoint spectra. Each eigenvalue of the block for $\mu$ occurs in $X(H_t)$ with the multiplicity of $\mu$ in $X(H)$, and every eigenvalue of $X(H_t)$ occurs in one of these blocks.

## Source or original work

    The cited manuscript, version 3.

## Definitions and assumptions

    $t\ge1$ and the base graph is one of the two fixed graphs in the source, with one attached path per base vertex.
