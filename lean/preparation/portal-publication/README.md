# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A power saving along infinitely many cutoffs for Property P sequences (Erdős Problem 12)

## Original statement

    For each positive integer $N$, put $A(N)=|A\cap\{1,\ldots,N\}|$. Is there a real constant $\delta>0$, independent of $A$, such that for every $A$ satisfying the assumptions, $A(N)<N^{1-\delta}$ for infinitely many $N$?

## Source or original work

    Paul Erdős and András Sárközy, On the Divisibility Properties of Sequences of Integers, Proceedings of the London Mathematical Society, third series, 21 (1970), 97–101. Printed pp. 97–98. Property P is defined on p. 97. The conjecture is the sentence beginning “Also, probably” on p. 98, with absolute constants specified in the footnote on p. 97.

## Definitions and assumptions

    Let $A$ be an infinite set of positive integers. Assume that for any $a,b,c\in A$ with $a<b<c$, the integer $a$ does not divide $b+c$.

## Source attribution

Authors: Paul Erdős, András Sárközy

Location: Printed pp. 97–98. Property P is defined on p. 97. The conjecture is the sentence beginning “Also, probably” on p. 98, with absolute constants specified in the footnote on p. 97.

Erdős and Sárközy proposed the bound in 1970. The Google DeepMind prover agent produced a Lean disproof in 2026. Moritz Firsching authored the cited commit.

Previous manuscript commit: `2a70ef9def414651b1cfa2bb573ed19c7e0cb7a7`

## 中文题名

性质 P 序列在无穷多个截断点上的幂次节省（埃尔德什第 12 题）

## 中文题面

对每个正整数 $N$，记 $A(N)=|A\cap\{1,\ldots,N\}|$。是否存在一个与 $A$ 无关的实常数 $\delta>0$，使得对每个满足假设的 $A$，都有无穷多个 $N$ 满足 $A(N)<N^{1-\delta}$？

## 中文假设

设 $A$ 是一个无限正整数集合。假设对任意 $a,b,c\in A$，只要 $a<b<c$，就有 $a\nmid b+c$。

## 中文来源说明

Paul Erdős 与 András Sárközy，《On the Divisibility Properties of Sequences of Integers》，Proceedings of the London Mathematical Society 第三辑第 21 卷（1970），第 97–101 页。印刷第 97–98 页。第 97 页定义性质 P，脚注约定常数为正的绝对常数。第 98 页以“Also, probably”开头的句子提出幂次节省猜想。

## Mathematical value

This records the original uniform exponent claim and lets a proof or a counterexample address the same quantifier order and infinitely many cutoffs.

## 中文价值说明

该命题固定原猜想中对所有序列统一选取指数的量词顺序，并要求存在无穷多个截断点。形式化可验证这个命题的证明或否证。
