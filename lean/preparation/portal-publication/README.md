# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dorogovtsev–Krapivsky conjecture on codimension-two upper-degree multiplicities

## Original statement

    Prove that for every integer $n\ge 3$, the upper-degree multiplicities of the faces of dimension $n-2$ in $C_n$ are given by
    
    $$
    \begin{aligned}
    D^{(n-2)}(0,n)&=\frac{(n-2)(n-1)n(3n+11)}{24},\\
    D^{(n-2)}(1,n)&=\frac{n(n^2+n-4)}{2},\\
    D^{(n-2)}(2,n)&=\frac{(n-1)n}{2},\\
    D^{(n-2)}(3,n)&=n.
    \end{aligned}
    $$
    
    For every integer $k>3$, we have $D^{(n-2)}(k,n)=0$.
    
    The denominator $24$ in the zero-degree term is the one in the main-text equation. The appendix prints $2$ in that term. The authors' third-generation example gives $D^{(1)}(0,3)=5$.

## Source or original work

    S. N. Dorogovtsev and P. L. Krapivsky, Deterministic simplicial complexes, July 2025 preprint. Section Two, subsection C, Equation Fifty-Six and the conjecture paragraph below it, page six. The complete array is also stated in Appendix A on page sixteen.

## Definitions and assumptions

    Let $C_0=\{\{v_0\}\}$ be the complex consisting of a single vertex. At step $s+1$, give every nonempty face $\sigma\in C_s$ its own fresh vertex $v_{s+1,\sigma}$. These vertices are distinct across all step and parent-face pairs and are different from $v_0$. Retain all faces of $C_s$, and for every subset $\beta\subseteq\sigma$, including the empty subset, add the face $\beta\cup\{v_{s+1,\sigma}\}$. This defines the unconstrained deterministic simplicial complex $C_{s+1}$.
    
    A face with $d+1$ vertices has dimension $d$. Its upper degree in $C_n$ is the number of faces of $C_n$ containing it and having exactly one more vertex. For every nonnegative integer $k$, denote by $D^{(d)}(k,n)$ the number of $d$-dimensional faces of $C_n$ whose upper degree is $k$.
