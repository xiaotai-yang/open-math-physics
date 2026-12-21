# Distillable entanglement across a thermal cut

Read [Distillable.lean](JointAreaLaws/Distillable.lean) for the exact statements. The main theorem is `JointAreaLaws.distillable_entanglement`. The proof uses the winding spin chain from the mutual information construction and a new local decoding argument. The denominator improves from $\log^4(2+b)$ in the earlier shuttle draft to $\log^{3/2}(2+b)$ here, where $b=\beta J$.

## Result

Take $\beta,J\gt 0$. For every sufficiently large real $b$, every positive spatial dimension, and any prescribed positive integer transverse side lengths, there is a finite rectangular qubit box and a local Hamiltonian of range at most 20 and per-site strength at most $J$. The cut $A:A^c$ bisects the first axis. Its boundary is the product of the transverse side lengths, equal to one in dimension one.

For this Hamiltonian, write $\sigma_\beta=e^{-\beta H}/\operatorname{Tr}(e^{-\beta H})$. **Every** state $\omega$ satisfying $\tfrac12\lVert \omega-\sigma_\beta\rVert_1\le 1/5$ has

$$
E_D(\omega;A:A^c)\ \ge
c |\partial A|
\frac{\sqrt b}{\log^{3/2}(2+b)} .
$$

The same lower bound holds for $E_N=\log\lVert \omega^{T_A}\rVert_1$. Taking $\omega=\sigma_\beta$ gives the equilibrium example. The earlier $\log^4(2+b)$ denominator is a separate conclusion in the same Lean statement. The Hamiltonian can depend on $b$ and the shape. The logarithms are natural.

| What to inspect | Lean name in `JointAreaLaws` |
|---|---|
| Robust example in every dimension | `distillable_entanglement` |
| One cut edge on a chain | `distillable_chain` |
| Any prescribed positive boundary length in two dimensions | `distillable_rectangle` |
| Upper bounds on arbitrary cuts | `entanglement_area_law` |
| Conversion from $H$ to the normalized exponential | `Box.Local.gibbs_matrix` in [Beta.lean](JointAreaLaws/Beta.lean) |

The constants are conservative. [Chain.lean](JointAreaLaws/Distill/Chain.lean) uses $c=10^{-20}$ and $b_0=132\cdot10^{22}\cdot2^{80}\cdot80^3$, about $8.17\cdot10^{53}$. The theorem concerns asymptotic scaling. It gives no claim of a practical temperature threshold.

## What counts as distillation

[Local.lean](JointAreaLaws/Distill/Local.lean) describes each local quantum instrument by a finite family of complex-linear Kraus maps. The sum of squared output norms equals the squared input norm for every vector. [Protocol.lean](JointAreaLaws/Distill/Protocol.lean) allows each party to broadcast the outcome and choose the next local operation using both messages. All branches contribute with their Born weights.

[Rate.lean](JointAreaLaws/Distill/Rate.lean) defines `Distill.Achieves`. For each positive tolerance and every sufficiently large number $n$ of input copies, one finite protocol must output a fixed number $k$ of Bell pairs with $k\log 2\ge nr$. The error is one minus the overlap of the output with the ideal pure state. [Kets.lean](JointAreaLaws/Distill/Kets.lean) proves the projection formula. [Mixture.lean](JointAreaLaws/Distill/Mixture.lean) proves that the error depends only on the density matrix. The hidden pure-state label is never given to the protocol.

`Distill.ED` is the supremum of these rates in nats per input copy. Its type is the extended nonnegative reals. [Capacity.lean](JointAreaLaws/Distill/Capacity.lean) proves that it is finite, is bounded by the log of the first party's dimension, and vanishes on finite convex mixtures of product vectors. [BellUnit.lean](JointAreaLaws/Distill/BellUnit.lean) checks that a Bell pair has rate exactly $\log 2$. The lower bound uses two-way classical communication. It proves existence of finite protocols and makes no claim about their computational cost.

## Why the chain yields Bell pairs

1. **Thermal control.** Write $N=2^m=2K$. The physical construction has $N$ registers with $N$ possible labels. In decoded coordinates, winding around a tape implements a signed swap. The [register energy comparison](JointAreaLaws/Lower/DataEstimate.lean), [partition function comparison](JointAreaLaws/Lower/Pressure.lean) and [alternating zero-energy vector](JointAreaLaws/Lower/Alternating.lean) give an extensive energy bound at scale $N^2(2m)^3$. [Cold.lean](JointAreaLaws/Distill/Cold.lean) increases the constant at that scale. The weight outside the legal span, the expected missing-label count divided by $K$, and the left-to-right exchange energy divided by $K^2$ are each at most $10^{-10}$.
2. **Local decoding.** Each side omits its register touching the central tape. Divide the labels into two rows of $K$ and shift one row cyclically. Within each occupied column, choose one register using only the column indices. Keep the bit that selects the row coherent. The classical record identifies the remaining data and the occupied columns. [Side.lean](JointAreaLaws/Distill/Side.lean) proves the embedding is reversible on its image. [Coherent.lean](JointAreaLaws/Distill/Coherent.lean) proves each side can implement it from its own physical spins.
3. **Exchange becomes singlet fidelity.** In a shared column, exchanging the selected labels swaps the two retained qubits while leaving the classical record unchanged. For an unnormalized branch vector $v$, the squared weight outside the singlet at that position is $\lVert v+\mathrm{SWAP} v\rVert^2/4$. See [Layout.lean](JointAreaLaws/Distill/Layout.lean) and [Singlet.lean](JointAreaLaws/Distill/Singlet.lean). This off-diagonal estimate supplies the quantum information that a classical label count alone cannot give.
4. **Choose one shift.** If $s$ is the number of shared columns and $e$ the number of nonsinglet positions in a Bell-basis expansion, the proof bounds the expectation of $s-2^{21}e$. Each ordered pair of distinct register labels of opposite colors is charged at most once over all shifts. Duplicates are controlled by missing labels. [Charge.lean](JointAreaLaws/Distill/Charge.lean) and [Certificate.lean](JointAreaLaws/Distill/Certificate.lean) give a fixed shift with mean greater than $6K/25$. The Bell expansion is an analysis of squared amplitudes. Implementing it as a measurement across the cut would require a nonlocal operation.
5. **Correct the errors.** Two families of binary parity checks isolate the allowed bit and phase errors. Bilateral Hadamards exchange the two roles. [Hash.lean](JointAreaLaws/Distill/Hash.lean) proves that $96t$ retained pairs give $32t$ ideal Bell pairs if each error type occurs at most $t$ times. [Bell.lean](JointAreaLaws/Distill/Bell.lean) bounds the error on arbitrary coherent inputs. The argument proves the required coding statement directly. [Typical.lean](JointAreaLaws/Distill/Typical.lean) only assumes independence across input copies.
6. **Encode and stack.** [Qubits.lean](JointAreaLaws/Distill/Qubits.lean) replaces each cell by one to seven consecutive physical qubits with no unused levels. Three adjacent cells span at most 21 sites. [Midpoint.lean](JointAreaLaws/Distill/Midpoint.lean) proves equality of the two half lengths. [Array.lean](JointAreaLaws/Distill/Array.lean) stacks independent rows, [Boundary.lean](JointAreaLaws/Distill/Boundary.lean) counts their cut edges, and [Supply.lean](JointAreaLaws/Distill/Supply.lean) adds their scores. This argument does not assume additivity of distillable entanglement.

## The trace-distance neighborhood

Let $K$ now denote the total number of possible pairs across all rows. To control highly corrupted inputs, try each of two local measurement bases with probability $q=10^6/K$ per position, leaving the position unmeasured with probability $1-2q$. If any shared test fails, that copy contributes no pairs. Every measured position is excluded. [Learn.lean](JointAreaLaws/Distill/Learn.lean) and [Survive.lean](JointAreaLaws/Distill/Survive.lean) verify the protocol, including the changes to the state caused by the measurements.

* With $e$ errors, the probability of passing is at most $(1-q)^e$. The expected score after testing uses penalty 8192 per remaining error. Averaging over patterns bounds this score between $-K/100$ and $K$ on every normalized input. On the ideal state, the mean is greater than $6K/25-2\cdot10^6$. See [SamplingBounds.lean](JointAreaLaws/Distill/SamplingBounds.lean) and [SampleRate.lean](JointAreaLaws/Distill/SampleRate.lean).
* Centering at $K/2$ gives a change at most $0.51K\lVert \omega-\sigma_\beta\rVert_1$. Even at trace distance $1/5$ and $K\ge10^{11}$ the mean stays above $K/64$. [Perturbation.lean](JointAreaLaws/Distill/Perturbation.lean) and [Robust.lean](JointAreaLaws/Distill/Robust.lean) select a deterministic test pattern for each input state. The perturbation may correlate all rows.
* [Screened.lean](JointAreaLaws/Distill/Screened.lean) uses $t=\lfloor nK/8192\rfloor$ and guarantees rate at least $K\log 2/512$. The construction works for all sufficiently large real $b$ by choosing the largest admissible dyadic register count. The cost $b\asymp N^2\log^3 N$ explains the power $3/2$ in the denominator.

## Upper bounds

[TraceWitness.lean](JointAreaLaws/Distill/TraceWitness.lean) and [Powers.lean](JointAreaLaws/Distill/Powers.lean) prove that any protocol producing $k$ Bell pairs from $n$ copies with error at most $\varepsilon$ satisfies $2^k(1-\varepsilon)\le\lVert \rho^{T_A}\rVert_1^n$. [Negativity.lean](JointAreaLaws/Distill/Negativity.lean) proves $E_D\le E_N\le S_R^{(1/2)}$ using this inequality and a Schmidt decomposition of $\sqrt\rho$. The [thermal upper bound](JointAreaLaws/Thermal.lean) then gives $O(|\partial A|\min\lbrace b,\sqrt b\rbrace)$ for both measures on the exact Gibbs state. The trace-distance neighborhood applies to the lower bound only.

## Verification

Use Elan, Python 3, and the pinned Lean and Mathlib 4.29.1. From the full Lean project, run `python3 package.py --distillation` and extract `dist/joint-area-laws-distillation.zip`. In the extracted `ThermalDistillation` directory, run

```sh
shasum -a 256 -c SHA256SUMS
python3 verify.py --fetch
```

With cached dependencies, `python3 verify.py` suffices. [Audit.lean](Audit.lean) rejects additional axioms, including proof placeholders. [Replay.lean](Replay.lean) checks local declarations in dependency order using the Lean kernel, starting with external imports only. The archive includes the local Gibbs modules it imports. No other checkout is needed.

To inspect the theorem and axioms in Lean, create a file containing

```lean
import JointAreaLaws
#check JointAreaLaws.distillable_entanglement
#check JointAreaLaws.entanglement_area_law
#print JointAreaLaws.Distill.Achieves
#print JointAreaLaws.Distill.ED
#print axioms JointAreaLaws.distillable_entanglement
#print axioms JointAreaLaws.entanglement_area_law
```
