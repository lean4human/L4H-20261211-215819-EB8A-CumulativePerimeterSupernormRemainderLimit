# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The limiting remainder in cumulative perimeter supernorm sums

## Original statement

    For each natural number $n\ge 2$, let
    $$
    R(n)=\widehat C_{\mathrm{per}}(n)-e^\gamma(\log n+\log\log n),
    \qquad
    \widehat C_{\mathrm{per}}(n)=\sum_{\lambda:\,\operatorname{per}(\lambda)\le n}\frac{1}{\widehat N(\lambda)}.
    $$
    Lagarias and Sun asked about an explicit limiting constant and expected it to be negative. Determine the limit of $R(n)$ as $n$ tends to infinity. The exact value to establish is zero. That is, show that for every real $\varepsilon>0$ there is a natural number $N\ge 2$ such that $|R(n)|<\varepsilon$ for every natural number $n\ge N$.

## Source or original work

    Jeffrey C. Lagarias and Chenyang Sun, Asymptotics of Reciprocal Supernorm Partition Statistics, arXiv preprint, first version, August 2023. Section Three, subsection Two dot Three, printed page Eight, paragraph immediately following Theorem Three dot Three.

## Definitions and assumptions

    An integer partition is a finite multiset of positive integers, written for a nonempty partition as $\lambda=(\lambda_1,\ldots,\lambda_r)$ with $\lambda_1\ge\cdots\ge\lambda_r\ge 1$. Its perimeter and supernorm are
    $$
    \operatorname{per}(\lambda)=\lambda_1+r-1,\qquad
    \widehat N(\lambda)=\prod_{i=1}^r p_{\lambda_i},
    $$
    where $p_k$ is the $k$th prime in increasing order, starting with $p_1=2$. The empty partition has perimeter one and supernorm one. Repeated parts contribute with their full multiplicities. The sum ranges over all partitions of perimeter at most $n$, including the empty partition. Here $\gamma$ is the Euler–Mascheroni constant, and $\log$ denotes the natural logarithm.
