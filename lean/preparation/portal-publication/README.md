# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s power-of-two divisibility conjecture for OEIS A232696

## Original statement

    Let $A(x)\in\mathbb Q[[x]]$ be the unique normalized formal power series satisfying
    
    $$A(0)=1,\qquad A'(x)=A\!\left(\frac{x}{A'(x)}\right).$$
    
    The signed integer terms of OEIS A232696 are the exponential coefficients
    
    $$a(n)=n!\,[x^n]A(x).$$
    
    Does the following congruence hold throughout the indicated range?
    
    $$2^k\mid a(n)\qquad(k>1,\ n\ge 8k-6).$$
    
    The EXAMPLE on sums of residues uses this congruence with $k$ as the index and $n$ as the exponent. The last line under CONJECTURES in COMMENTS prints $n\ge 8n-6$. With the sequence offset $0$, that printed inequality holds only at $n=0$, where $a(0)=1$. The OEIS history retains both formulations through revision #11.

## Source or original work

    Paul D. Hanna, OEIS A232696 (2013). EXAMPLE, “SUMS OF TERM RESIDUES MODULO 2^n,” first sentence, “Given a(k) == 0 (mod 2^n) for k>=(8*n-6) for n>1”. NAME defines A. COMMENTS under CONJECTURES has the differing threshold.

## Definitions and assumptions

    The index $n$ and the exponent $k$ are nonnegative integers. The derivative is formal and $[x^n]$ extracts an ordinary coefficient. The equation gives $A'(0)=1$, so $x/A'(x)$ has zero constant term and is defined by formal inversion. Divisibility is in $\mathbb Z$.
