# The trace of a Krawtchouk matrix in even and odd dimensions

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Which Krawtchouk matrices have zero permanent?

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A397/A397445.seq

Paper 6b2bb0095291bc5a93a940a7 / 3 / root

SHA-256: 536e3a7192869b59b2fc9fb7b60ffe603c756de07ce0c2e29e33a7ae6d83d152

Stefano Spezia, OEIS A397445, revision fifteen, lines five and six and the second formula on line ten, trace.

%N A397445 a(n) is the permanent of the n X n Krawtchouk matrix.
%C A397445 The n X n Krawtchouk matrix M(n) is defined by M(i,j,n) = C(n-1,i-1)*hypergeom([1-i, 1-j], [1-n], 2), with 1 <= i,j <= n.
%H A397445 Wikipedia, <a href="https://en.wikipedia.org/wiki/Krawtchouk_matrices">Krawtchouk matrices</a>
%H A397445 Wolfram Function Repository, <a href="https://resources.wolframcloud.com/FunctionRepository/resources/KrawtchoukMatrix/">KrawtchoukMatrix</a>, 2023.
%F A397445 det(M(n)) = A057077(n)*A006125(n).
%F A397445 Tr(M(n)) = A077957(n-1), where Tr denotes the trace.
