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

## Source attribution

Authors: Paul Erdős

Location: Part I, Problem 22, printed page 234, second clause of the sentence beginning “It is quite possible”, after equation I.22.2.

Erdős restated this conjecture in 1964. Tang improved the known general lower bound in 2026 to twice the square root of the number of factors.

Previous manuscript commit: `a2f9d8e8d5af5232bdad752eeb2a667813d0dd9f`

## 中文题名

埃尔德什–塞凯赖什乘积的超多项式下界

## 中文题面

对允许的指数序列，定义单位圆上的最大模及其统一下界

$$
M(a_1,\ldots,a_n)=\max_{|z|=1}\left|\prod_{i=1}^{n}(1-z^{a_i})\right|,
\qquad
f(n)=\inf_{1\le a_1\le\cdots\le a_n} M(a_1,\ldots,a_n).
$$
因此 $f(n)$ 是所有允许序列的最大模的下确界。

对每个正整数 $k$，是否都存在整数 $N_k\ge 0$，使得对每个整数 $n>N_k$ 均有 $f(n)>n^k$？

## 中文假设

设 $n\ge 1$ 为整数。指数为满足 $1\le a_1\le\cdots\le a_n$ 的正整数，允许重复。变量 $z$ 取复数。
