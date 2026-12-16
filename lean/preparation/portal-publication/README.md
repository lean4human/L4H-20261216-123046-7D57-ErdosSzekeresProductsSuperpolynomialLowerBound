# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős–Szekeres products and a superpolynomial lower bound

## Original statement

    For the allowed exponent tuples, define the unit-circle maximum modulus and its uniform lower threshold by
    
    $$
    M(a_1,\ldots,a_n)=\max_{|z|=1}\left|\prod_{i=1}^{n}(1-z^{a_i})\right|,
    \qquad
    f(n)=\inf_{1\le a_1\le\cdots\le a_n} M(a_1,\ldots,a_n).
    $$
    Thus $f(n)$ is the greatest lower bound that holds for the maximum modulus of every allowed tuple.
    
    For every positive integer $k$, does there exist an integer $N_k\ge 0$ such that for every integer $n>N_k$ we have $f(n)>n^k$?

## Source or original work

    Paul Erdős, Some unsolved problems, Magyar Tud. Akad. Mat. Kutató Int. Közl. 6 (1961), 221–254. Part I, Problem 22, printed page 234, in the paragraph after equation I.22.2.

## Definitions and assumptions

    Let $n\ge 1$ be an integer. The exponents are positive integers with $1\le a_1\le\cdots\le a_n$, so repetitions are allowed. The variable $z$ is complex.
