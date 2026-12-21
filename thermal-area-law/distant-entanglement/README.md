# Entanglement across a thermal buffer

Research drafts for independent review. The [reading copy](output/pdf/thermal-entanglement.pdf) has a five-page guide, a linked contents page and individual chapter bookmarks. The [manuscripts](tex/) and [checks](checks/) accompany the volume. The additional [formation estimate](output/pdf/formation-local.pdf) ([source](tex/formation-local.tex)) gives a finite-dimensional criterion. Its thermal application at a connected interface remains open.

### Parallel thermal bridges

The [supplement](output/pdf/formation-bridges.pdf) ([source](tex/formation-bridges.tex)) treats two full slabs joined by separate nearest-neighbor chains in the intervening layers. The proposed formation bound allows arbitrarily many chains under the stated distance and coupling assumptions. The unrestricted connected-interface problem remains open.

From this directory, run pdfLaTeX three times on `tex/formation-bridges.tex` and run `python3 -B checks/formation_bridges.py` with NumPy and SciPy. The [finite checks](checks/formation_bridges.txt) test the change of variables, port contractions and coupled inputs. This supplement and the local replacement note are separate from the combined volume.

## Scope of the results

Let $a=\min(|\partial A|,|\partial C|)$, $b=\beta J\ge1$, $r=\operatorname{dist}(A,C)$, with fixed site dimension, range, spatial dimension and incident strength bound $J$. Logs and rates are in nats.

* For general short-range spin Hamiltonians on chains and strips with bounded transverse size, the proposed proofs give $E_F,E_N\le Ka\sqrt b\,e^{-cr/b}$ for any number of intervals. There are higher-dimensional versions for separated components. Part S gives the exact negativity target on arbitrary shapes whenever $r\ge K_0 a\sqrt b$. Part V gives the sum $K_L\sqrt b\sum_i a_i\exp(-c_L l_i/b)$ for arbitrarily many separated regions with individual clearances $l_i$ and $a_i\sqrt b\le L l_i$, independently of total area. An unrestricted exact upper bound at a large connected interface in dimension two or higher remains open here.
* In any geometry Part I gives the target on a trace-one Hermitian approximation with trace error $K a e^{-c_0 r}$. The approximation need not be positive. Part I also proves the unshifted upper bound for PPT distillation. The direct inequality $E_{D,\mathrm{PPT}}\le E_{\rm sq}$ is in [Lami](https://arxiv.org/abs/2610.12454).
* For every prescribed large $b$ and distance $r$, Part C gives examples with $\min(E_F,E_N,E_{D,\mathrm{PPT}})\ge c a\sqrt b\,e^{-Cr/b}/\log^p(2+b)$. The unbounded-distance examples have a growing interface. Ordinary distillation allows LOCC and can behave differently.
* Part D gives an ordinary LOCC lower bound $E_D\ge c a\sqrt b/\log^p(2+b)$ on the simultaneous range $1\le r\le c_0 b\log\log\log b$. This includes a sequence with $r/b\to\infty$. Parts A, D and Q together give the same prefactor times $\exp[-K\min\{\exp(Kr/b),r\log(2+r/b)\}]$ for every prescribed distance. The single-exponential target for ordinary LOCC at every prescribed distance remains open in general.
* Parts Q and R establish matching worst-case **exact cutoffs** of exponential order $\exp(\Theta(bw))$ for strips of width $w$, including chains. The upper argument treats arbitrarily many observations. With sufficient strip width, Q gives $E_D\ge c a\exp[-K r\log(2+r/b)]$ in a plane even with one receiving spin, at any distance and fixed sufficiently large $b$. The lower proof allows a size-dependent weak coupling. The exact crossover concerns positivity, independent of the magnitude of the yield.
* Part W gives a sharp tail independent of the planar preparation hypotheses. With $n=\min(|A|,|C|)$, $m=\max(|A|,|C|)$, $r\ge K_0 b^2 n$ and $L=r\log(2+r/(b^2 n))$, all three measures are at most $K\exp(-cL)$ and vanish for $bm\le c_0 L$. With one spin and $r\ge K b^3$, Q and the counter in W match the distance and volume scales in a plane.
* Part X gives a converse for a single product operation on one or more copies outputting a Bell pair with fixed excess fidelity. It also bounds the yield for a given number of public transcripts. The double-exponential and far-distance success scales have matching examples in the indicated ranges. It does not give the same converse for unrestricted LOCC.
* Part Z controls the asymptotic LOCC rate for arbitrary regions as a function of the public transcript entropy. A sublinear transcript entropy gives zero asymptotic rate at distances beyond the interaction range. The exponential order in distilled entanglement per communicated bit has matching examples in a specified range.
* Parts A and B give a sharper answer for the link-spin class with a quadratic Majorana representation in each cycle sector. The upper bounds apply to arbitrary interfaces. Above the thermal length, $E_F$ and $E_N$ have a single-exponential upper scale $a e^{-c r/b}$, with matching examples. Ordinary $E_D$ has a double-exponential upper scale $a\exp[-\exp(cr/b)]$, with examples through $r\le c b\log(2+b)$ and an exact zero beyond $K b\log(2+b)$. At short distances the optimal extra factor in this class is $1+\log_+(b/r)$. The full spin marginal of the far examples in C has $E_D=0$ above the cutoff. This uses an explicit family of certificates under the [Faisal criterion](https://arxiv.org/abs/2611.34921) and the [relative-entropy argument of Blakaj et al.](https://arxiv.org/abs/2611.37775).

* Parts O and P analyze two full end columns in a planar array. For $s_0\le s=r/b\le\log b$ and sufficiently many rows, $E_D=0$, $E_{D,\mathrm{PPT}}\asymp E_{\rm sq}\asymp a e^{-2\pi s}/s$ while the regularized Rains bound and logarithmic negativity both have order $a e^{-2\pi s}$. Ordinary formation is within a factor of order $s$ of that last scale. The Gaussian-restricted result in P is distinguished from the ordinary convex roof.

## Manuscripts

| Part | PDF | Source | Mathematical role |
| --- | --- | --- | --- |
| A | [Three decay laws](output/pdf/gaussian.pdf) | [TeX](tex/gaussian.tex) | Model class, both static measures, faster LOCC decay and lower examples |
| B | [Undistillable thermal entanglement](output/pdf/bound.pdf) | [TeX](tex/bound.tex) | Explicit certificate, local dilation, normalized covariance bound and full spin reduction |
| C | [Endpoint tests](output/pdf/arrays.pdf) | [TeX](tex/arrays.tex) | Static and PPT lower bounds at all distances |
| D | [Local distillation](output/pdf/packets.pdf) | [TeX](tex/packets.tex) | Weakly coupled occupation modes, Bell selection and growing range |
| E | [Quantum registers](output/pdf/registers.pdf) | [TeX](tex/registers.tex) | Spatial amplification, free energy comparison and local extraction |
| F | [Formation by local measurements](output/pdf/collars.pdf) | [TeX](tex/collars.tex) | Disjoint collars with no global area power |
| G | [Negativity on intervals](output/pdf/intervals.pdf) | [TeX](tex/intervals.tex) | Rotation with independent times, analytic and derivative estimates |
| H | [Negativity on sparse sets](output/pdf/islands.pdf) | [TeX](tex/islands.tex) | Many higher-dimensional pieces under size and spacing assumptions |
| I | [Trace approximation](output/pdf/onecut.pdf) | [TeX](tex/onecut.tex) | Hermitian approximation at exponentially small error, local decodings, PPT rate |
| J | [Stabilizer obstruction](output/pdf/stabilizers.pdf) | [TeX](tex/stabilizers.tex) | Sharp bias threshold for stabilizer operations only |
| K | [Weak layer bound](output/pdf/branches.pdf) | [TeX](tex/branches.tex) | Conditional result for two-dimensional circuit estimates |
| L | [Matrix transfer inequality](output/pdf/transfer.pdf) | [TeX](tex/transfer.tex) | Ordered factorization, nested powers and an obstruction |
| M | [Formation from two copies](output/pdf/localization.pdf) | [TeX](tex/localization.tex) | General one-site reduction. Extends the conditional application of K to every rectangle |
| N | [Classical agreement](output/pdf/registration.pdf) | [TeX](tex/registration.tex) | Relative skew information and coherence of local decoded registers |
| O | [PPT rate](output/pdf/ppt-rate.pdf) | [TeX](tex/ppt-rate.tex) | Strong converse, analytic polynomial test and a squashing extension |
| P | [Formation profile](output/pdf/profile.pdf) | [TeX](tex/profile.tex) | Gaussian ensembles, with a sufficient conjecture to close the ordinary gap |
| Q | [One receiving spin](output/pdf/rare.pdf) | [TeX](tex/rare.tex) | Ordinary distillation at every distance, a short strip and an all-distance lower envelope |
| R | [Exact entanglement length](output/pdf/length.pdf) | [TeX](tex/length.tex) | Exact separation on chains, arbitrarily many runs and a matching width dependence |
| S | [A commutator at one boundary](output/pdf/commutator.pdf) | [TeX](tex/commutator.tex) | Improved exact negativity bound for arbitrary region shapes |
| T | [Independent positions](output/pdf/contours.pdf) | [TeX](tex/contours.tex) | Local output dimension bounds for many pieces with separate clearances |
| U | [Rotating interactions](output/pdf/orbits.pdf) | [TeX](tex/orbits.tex) | A boundary rotation for arbitrarily large components |
| V | [A simultaneous area estimate](output/pdf/manycuts.pdf) | [TeX](tex/manycuts.tex) | Matrix spectral factors and a joint estimate for thermal insertions at many times |
| W | [Distant filters](output/pdf/filters.pdf) | [TeX](tex/filters.tex) | Sharp tail for one receiving spin and matching minimum volume on the other side |
| X | [A Bell pair from two filters](output/pdf/branches-rate.pdf) | [TeX](tex/branches-rate.tex) | Success probability and transcript cost, with two temperature regimes |
| Y | [Many small regions](output/pdf/several-small.pdf) | [TeX](tex/several-small.tex) | Superexponential decay for dispersed targets against an arbitrary exterior |
| Z | [Communication and distillation](output/pdf/communication.pdf) | [TeX](tex/communication.tex) | Rate as a function of public transcript entropy for arbitrary regions |

## Inputs and unresolved dependencies

The general thermal estimates refer to the supplied *Optimal Scaling of Thermal Area Laws and Global Markov Property for Quantum Gibbs States* and *Thermal separability with a boundary prefactor*. The [integrated source](../joint/join-area-laws-revised-lean.tex) is the local copy of the first input. The small-interface result used to sharpen (7) to (1) in Part I is in [the earlier upper proof](../thermal-distillation/upper.tex). The thermal applications in K and M depend on the additional exact circuit representations specified there, including [the scale iteration](../../2d-gibbs/thermal-sre/temperature/tex/scale-iteration.tex) and [the thermal comparison](../../2d-gibbs/thermal-sre/temperature/tex/thermal-comparison.tex). Those conditional inputs are separate projects. No results in A or B require the circuit representations or quantum register amplification. C uses E only for the planar amplification. D uses E only for its planar statements. The seven-page operator argument in L does not by itself solve the large-interface problem.

Part Q adapts the tree and polynomial filter in the [earlier Gibbs-depth example](../../2d-gibbs/thermal-sre/logarithmic-depth/tex/lower.tex). Part R uses ideas from [finite region separation](../../2d-gibbs/thermal-sre/temperature/tex/exact-separation.tex). Both derivations are included directly for the exact cutoff. The final combined rate in Q additionally uses the indicated results in A, D and E. Part Y includes the local channel calculation adapted from [the many-region comparison](../../2d-gibbs/thermal-sre/temperature/tex/many-regions.tex).

## Reproduction

Run from this directory with Python 3.10 or later, pdfLaTeX and the indicated Python dependencies. The build uses a temporary directory for LaTeX intermediate files.

~~~sh
python -m pip install pypdf numpy python-flint mpmath
python assemble.py
python -B checks/certificate.py
python -B checks/spin_reduction.py
python -B checks/gaussian_tests.py
python -B checks/array_tests.py
python -B checks/stabilizer_tests.py
python -B checks/register_checks.py
python -B checks/free_modes.py
python -B checks/independent_times.py
python -B checks/transfer_tests.py
python -B checks/localization_tests.py
python -B checks/registration_tests.py
python -B checks/ppt_rate.py
python -B checks/squash.py
python -B checks/rare_tests.py
python -B checks/length_tests.py
python -B checks/commutator_tests.py
python -B checks/manycuts_tests.py
python -B checks/filter_tests.py
python -B checks/two_filters.py
python -B checks/small_pieces_tests.py
python -B checks/communication_tests.py
~~~

The finite checks cover specific matrix formulas and sample parameters. Outputs are in the corresponding text files under [checks](checks). Except for the designated ball-arithmetic calculations in the packet, PPT and single-spin filter scripts, the checks use floating point. They provide no formal verification of the limiting or uniform estimates.
