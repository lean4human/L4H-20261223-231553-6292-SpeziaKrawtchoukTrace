# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The trace of a Krawtchouk matrix in even and odd dimensions

## Original statement

    For a nonnegative integer $n$, let $K_n$ be the integer matrix with rows and columns numbered from $0$ to $n-1$. Its entry in row $i$ and column $j$ is the coefficient of $x^i$ in
    $$(1+x)^{n-1-j}(1-x)^j.$$
    Use the empty matrix when $n=0$.
    
    For every integer $n\ge1$, the sum of its diagonal entries satisfies
    $$\operatorname{tr} K_n=\begin{cases}0& n\text{ even},\\ 2^{(n-1)/2}& n\text{ odd}.\end{cases}$$

## Source or original work

    Stefano Spezia records the trace as a shifted term of N. J. A. Sloane's A077957. Feinsilver and Kocik describe the symmetric representation of the Hadamard matrix and a general trace formula.

## Definitions and assumptions

    The source uses term $n-1$ of a sequence indexed from zero. This identity starts at size one.
