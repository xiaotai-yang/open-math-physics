# How the two upper-bound targets for uniform signed exchange are related

**Unreviewed explanatory note** · [Mixing-time table](../README.md) · [Questions 4–6, page 12](../proofs/Statements/Six-mixing-questions.pdf#page=12)

This note concerns the 2D Heisenberg rows for dense continuous exchange and fully occupied axial exchange uniform on $[-1,1]$. It was prepared with Codex while organizing the table.

## Claim

At full occupation on the axial graph, the proposed sharp upper bound for the continuous law would imply the polynomial upper bound sought for the same law. Both targets are open in this collection.

## Calculation

Fix the temperature, disorder law and probability exponent $A>0$. Suppose that, for each sufficiently large $N$, an event of probability at least $1-N^{-A}$ satisfies

$$
T\le \exp(C_A\sqrt{\log N}).
$$

For any fixed $r>0$, once $\log N\ge (C_A/r)^2$, the exponent satisfies $C_A\sqrt{\log N}\le r\log N$. Thus $T\le N^r$ on the very same event. There is no union bound over sizes. The threshold may depend on $A$ and $r$.

## Checks and limitations

The reverse implication fails for abstract growth rates. For instance, $T=N$ is polynomial, yet $\log T/\sqrt{\log N}=\sqrt{\log N}$ diverges. This example makes no claim about a physical sampler. The argument also gives no transfer to fair unit signs, whose distribution is discrete. The missing step is still to prove an upper bound for the actual dynamics under the chosen law.
