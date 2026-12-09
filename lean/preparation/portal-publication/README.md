# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Grünwald–Páles Conjecture 1 on comparing Gini means on bounded positive intervals

## Original statement

    Let $n\ge 3$ be an integer and let $I=(a,b)$ with $0<a<b<\infty$. Put $u=(a,\ldots,a,b)$ and $v=(a,b,\ldots,b)$, each with $n$ entries. Does the following equivalence hold for every $r,s,p,q\in\mathbb{R}$ and every such $n$ and $I$?
    
    $$
    \Bigl[\forall x\in I^n,\ G_{r,s}^{[n]}(x)\le G_{p,q}^{[n]}(x)\Bigr]
    \quad\Longleftrightarrow\quad
    \begin{cases}
    r+s\le p+q,\\
    G_{r,s}^{[n]}(u)\le G_{p,q}^{[n]}(u),\\
    G_{r,s}^{[n]}(v)\le G_{p,q}^{[n]}(v).
    \end{cases}
    $$

## Source or original work

    Richárd Grünwald and Zsolt Páles posed Conjecture 1 in Comparison of Gini means with fixed number of variables, arXiv:2408.07658v1 (2024).

## Definitions and assumptions

    For positive coordinates $x=(x_1,\ldots,x_n)$ and real parameters $r,s$, the Gini mean used on both sides is given by
    
    $$
    G_{r,s}^{[n]}(x)=
    \begin{cases}
    \left(\dfrac{\sum_{i=1}^n x_i^r}{\sum_{i=1}^n x_i^s}\right)^{1/(r-s)} & r\ne s,\\[6pt]
    \exp\!\left(\dfrac{\sum_{i=1}^n x_i^r\log x_i}{\sum_{i=1}^n x_i^r}\right) & r=s.
    \end{cases}
    $$
    
    The bounds are $a=\inf I$ and $b=\sup I$. Both endpoint tuples have positive coordinates, so the Gini means in the two tests are defined.
