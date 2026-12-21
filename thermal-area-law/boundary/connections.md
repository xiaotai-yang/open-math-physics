# Which arguments were borrowed and what changed

The [short proof](output/pdf/volume.pdf) adapts three constructions from earlier research notes. The page links below refer to the copies in this research directory.

## Earlier uses

| Source | Original purpose | Use here |
| --- | --- | --- |
| [Local recovery and preparation bounds in two-dimensional Gibbs states, §73, pp. 267–270](../../2d-gibbs/noncommuting.pdf#page=267) · [TeX](../../2d-gibbs/noncommuting/modularcross.tex) | Theorem 120 crosses two Kraus arrays to construct a signed comparison. Lemma 121 normalizes its Choi matrix. [§74.1, Eq. (476)](../../2d-gibbs/noncommuting.pdf#page=270) bounds a conditional trace defect after a measurement. | [§6, pp. 12–13](output/pdf/volume.pdf#page=12) uses the Gibbs state as the stationary input and makes the comparison for the restriction channel. Two resets at the reference end and one at the physical output suffice. |
| [A puncture argument for polylogarithmic gate diameter in two-dimensional Gibbs states, Appendix D, Lemma 11, pp. 41–44](../../2d-gibbs/thermal-sre/punctures/gibbs-polylog-width.pdf#page=41) · [TeX](../../2d-gibbs/thermal-sre/punctures/width-proof/appendix-rotation.tex) | The rotated contour compares opposite emission orders with a partially transposed pairing. Appendix F uses it after a measurement history. | [§6, Eqs. (26)–(27)](output/pdf/volume.pdf#page=12) averages the principal value before taking the norm. Translating the averaging density avoids a derivative proportional to the logarithm of a memory dimension. |
| [The puncture proof, Appendix E, Lemma 12, pp. 44–46](../../2d-gibbs/thermal-sre/punctures/gibbs-polylog-width.pdf#page=44) · [TeX](../../2d-gibbs/thermal-sre/punctures/width-proof/appendix-receivers.tex) | [Appendix F](../../2d-gibbs/thermal-sre/punctures/gibbs-polylog-width.pdf#page=46) selects a receiver using earlier outcomes, supporting the arc measurement in Lemma 5. | [§1, Eqs. (3)–(4)](output/pdf/volume.pdf#page=2) groups all reference systems together. Keeping the receiver index selects the matching reference. Conditioning a product input on previous successes costs at most the negative log probability of those successes. |

The receiver construction ultimately uses the transpose-producing channel and doubling argument of [Granha Jeronimo, Wu and Xu, §6](https://arxiv.org/abs/2612.22902). The supplied [December 18 separation manuscript, pp. 7–8](../thermal-separation/output/pdf/thermal-separation.pdf#page=7) gives the needed version in Lemmas 8 and 9.

## Other inputs

* **Real-time propagation.** [The separation manuscript, Eq. (14)](../thermal-separation/output/pdf/thermal-separation.pdf#page=4) and [Appendix A, Eq. (30)](../thermal-separation/output/pdf/thermal-separation.pdf#page=16) give Eq. (10). The late-time ordered norm can be bounded by expanding in matrix units on the smaller end. The short proof does not invoke the earlier separability bound of Theorem 1.
* **Real powers.** The supplied *Thermal area laws with excess free energy* uses a real-power bound to control information at a single cut. In [§4](output/pdf/volume.pdf#page=6) powers are distributed over separated cuts, with an auxiliary row register. This gives an estimate in terms of the intervening levels. It is compatible with the area-law examples where those levels can grow beyond the original boundary. See the [thermal area law directory](../../thermal-area-law/README.md).
* **Trace inequality.** [Berta and Tomamichel, Proposition 6 and Theorem 9](https://doi.org/10.1007/s00220-023-04920-5) use multivariate trace inequalities in entanglement monogamy. The argument for Eq. (5) uses the [Sutter–Berta–Tomamichel inequality](https://doi.org/10.1007/s00220-016-2778-5) with the auxiliary density and test on opposite ends. The resulting local maps can be iterated on the same memories. The pinching penalty is logarithmic in the number of copies at fixed system size.
* **High temperature.** [The separation manuscript, Appendix B](../thermal-separation/output/pdf/thermal-separation.pdf#page=17) uses a product representation with Haar projectors. [Page 14](output/pdf/volume.pdf#page=14) counts ordered words by spanning trees on interaction positions, giving an explicit sufficient cutoff from the incident strength. For the independent high-temperature setting, see [Kim, Yang and Lee, Corollary 6](https://arxiv.org/abs/2611.26626).

## Changes from the archived long proof

The 83-page source and PDF remain in local commit **af60dd5**. Section numbers in the first column below refer only to that version.

| Earlier route | Current route |
| --- | --- |
| §§1–4 subtract a Cauchy transform of the jump between two analytic pieces. | [§3, p. 6](output/pdf/volume.pdf#page=6) integrates both pieces against a scalar that suppresses the horizontal sides. The commutator is $O(\lvert t\rvert)$ at zero. |
| §§23–25 and 37–43 average many operations and sum their energy contributions. | [§5, pp. 9–10](output/pdf/volume.pdf#page=9) compares two cuts. The outer one tests a single high-frequency tail at the inner one. The comparison of both vertical edges uses two isometries. |
| §§55 and 77–79 use several logarithmic moment bounds for recovery at time zero. | [§2, Eq. (9)](output/pdf/volume.pdf#page=4) gives a single information inequality by applying the left-edge comparison to the end with less mutual information. |
| §§60 and 74–75 pass through regularized relative entropy and an earlier fourth-root estimate. | [§1, pp. 2–3](output/pdf/volume.pdf#page=2) iterates one noisy test and yields the cube root directly. This avoids the regularized product-of-marginals comparison from [Mazzola, Renner and Sutter](https://arxiv.org/abs/2612.25104). |
| §§65–70 emit both doubled ends for the signed comparison. | [§6](output/pdf/volume.pdf#page=11) requires only the physical register on the output side of the restriction, saving one reset. |
