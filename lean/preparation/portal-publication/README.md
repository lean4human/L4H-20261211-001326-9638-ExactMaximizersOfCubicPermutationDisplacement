# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact maximizers and maximum of signed cubic permutation displacement

## Original statement

    For each integer $n\ge 1$, let $S_n$ be the set of permutations of $\{1,\ldots,n\}$ and define
    $$F_{3,n}(\sigma)=\sum_{k=1}^{n}(k-\sigma(k))^3.$$
    For an integer $s$ with $1\le s\le\lfloor n/2\rfloor$, let $\sigma_{n,s}$ be the permutation with one-line notation $(s+1,s+2,\ldots,n,s,s-1,\ldots,1)$.
    
    Determine every maximizing permutation and give a closed formula for the maximum. The Lean target states the following exact answer. Put $t_n=\lfloor(n+2)/4\rfloor$ and $m_n=n-t_n$. Then
    $$\max_{\sigma\in S_n}F_{3,n}(\sigma)=t_n m_n(m_n^2-1).$$
    For every admissible $s$, the permutation $\sigma_{n,s}$ attains this maximum if and only if $n\le 4s+2$ and $4s\le n+2$. For $n\ge 3$, the permutations indexed by these parameters are all the maximizers. For $n=1$ or $n=2$, every permutation is a maximizer and the maximum is zero.

## Source or original work

    Jean-Christophe Pain, Maxima of Partial Sums over the Symmetric Group, Integers 26 (2026), A125. Section 3.1, page 6, poses the exact finite cubic problem. Equations (3) and (4) on page 6 and Table 1 on page 7 give the candidate family, its score and small examples. DOI 10.5281/zenodo.24472869.

## Definitions and assumptions

    The size is a positive integer. The score uses signed integer differences and ranges over every permutation of the indicated set.
