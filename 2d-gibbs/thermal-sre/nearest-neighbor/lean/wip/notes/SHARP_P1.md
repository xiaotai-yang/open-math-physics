# (P1) Exact word expansion of the last-stage tile product — design, 23 Dec 01:15

Status: design on paper only; no Lean project files were created.

Scope: the tile product g_T of all thermal corrections with lengths r ∈ [N^γ, C N] on a tile of side N ~ E/log E,
as an exact sum of words of simple local letters, up to e^(-aE) from truncating the degree. The T1 version (power
slack N^κ) is complete. The T2/T3 version (polylog slack) differs only in the parameters, see §9.

## 0. Decisions in short

1. FRAME = 4th-order Suzuki formula (triple jump of a palindromic Strang step over Λ fixed colour layers), with
   dyadic step a = 2^-⌈κ' log₂ N⌉. Order 4 is the smallest that works in 2D. The per-event cost is
   T³ Δ^(p+1) a^(p-2) (rate Δ(CΔa)^p per term, frame cone area (T/a)², time T), so p > 2 is needed. Symmetric
   formulas have even order, so p = 4.
   The order conditions are proved with JETS (power series mod s⁵ over a noncommutative ring). BCH is not needed.
2. RESIDUAL: R = Σ_Y R_Y. Each R_Y is local but only O(s), and the cancellation to O(s⁴) is global. So each R_Y is
   Taylor expanded at s = 0, and the coefficients of order ≤ 3 are deleted globally (their sum is zero). Every
   Taylor coefficient is an explicit polynomial in the local terms near Y. So the letters are only local terms
   and frame gates.
3. TIME INTEGRALS are exact and need NO digits and no quadrature:
   - Times inside a frame interval: a polynomial generator, and the simplex integral of monomials is the
     rational κ(m) = Π_j 1/(j + m_1 + … + m_j).
   - Kernel time t: split into intervals [ka, (k+1)a). The innermost partial interval is "bare", i.e. a plain
     Taylor series of ad_K. The t-integral then becomes the real kernel moments M^±_{k,n}, a two-index table
     that does not depend on the Hamiltonian.
   - u: removed by Fubini (kernel g(t) = ∫_{u>t} ν_F).
   - Restoration parameter w: dyadic bins of width σ. Inside a bin the integrand is polynomial in w' = w − w̄,
     so the w-simplex gives the same κ.
   exists_flow_rule, Quadrature, clock registers and BlockRegisters are NOT used in P1.
4. THE DIFFERENCE NEEDS NO COMMUTATOR CHAIN. Neither (96) nor Words.diff nor LiebRobinsonWords is used. Frame
   words are local: a word whose reach stays in the region where the old and the new Hamiltonian agree is literally
   the same word for both, with the same multiplier. So V_new − V_old is a sum over words with one marked atom
   that reaches distance d ~ r/(200(r₀+1)) r₀. The deterministic frame cone has radius C N^κ' log E ≪ N^γ, so
   such an atom contains ≥ r/C residual or bare events, each of cost ≤ N^-κ'. This gives e^(-c r log N) ≤
   e^(-c r log r). The Lieb–Robinson decay is a by-product of counting events.
5. Letters (bounded support ≤ (2r₀+1)² sites):
   - frame gates e^(±i c_f a h_Y);
   - slope gates e^(±i c_f a 2^-j h_Z), for the dyadic bin centres;
   - normalised terms h_Y/Δ.
   Everything else is a scalar:
   - deterministic: rationals κ, 1/n!, powers of a and σ, Suzuki constants;
   - real but universal: the kernel moments M^±_{k,n};
   - Hamiltonian data: only inside the fixed library of local matrices (one-index, per position).

## 1. Setting

Region Ω (tile, or a ball of radius ≤ C N). Candidate supports 𝒳 = {Y ⊆ Ω : Y ≠ ∅, DiamLE Y r₀}. Hamiltonian K = Σ_{Y∈𝒳} h_Y
(h_Y = 0 allowed), ‖h_Y‖ ≤ b, Δ := 1 + b. A FIXED colouring χ : 𝒳 → Fin Λ, Λ = Λ(r₀), such that two candidate
supports of one colour are disjoint. It does not depend on the Hamiltonian, for example the anchor modulo 2r₀+1
together with the shape. K_γ := Σ_{χ Y = γ} h_Y; terms of one colour commute.
Steps as in Restoration: P = H.term Z. The old and the new Hamiltonians are K^old = Σ_{Y ∈ stepTerms(j+1) Z, Y ⊆
region j Z} h_Y and K^new = Σ_{Y ∈ stepTerms(j+1) Z} h_Y (gen_eq_common, gen_eq in ThermalBlocks.lean). They
agree on all Y ⊆ thicken Z d with d := ⌊r/(200(r₀+1))⌋ r₀ (lt_dist_of_notMem).

## 2. The frame and the residual

Stages: the Strang step is the palindrome (γ, c) = (1,½),…,(Λ−1,½),(Λ,1),(Λ−1,½),…,(1,½). The Suzuki step
S₄(s) = S₂(c s) S₂(d s) S₂(c s), with c = 1/(2 − 2^(1/3)) and d = 1 − 2c (so 2c³ + d³ = 0). In total F = 3(2Λ−1)
stages (γ_f, c_f), and Σ_{f: γ_f = γ} c_f = 1 for every γ.

  S(s) := Π_{f=1}^F Π_{χ Y = γ_f} exp(i s c_f h_Y),   Q_f(s) := Π_{g ≥ f} exp(i s c_g K_{γ_g}).
  R_Y(s) := S(s)ᴴ h_Y S(s) − Σ_{f: γ_f = χ Y} c_f Q_f(s)ᴴ h_Y Q_f(s),   R := Σ_Y R_Y.

Lemma F1 (variation of constants). exp(i s K) = S(s) W(s), W(0) = 1, W' = i R W, R Hermitian, W unitary.
  [R = Sᴴ K S + i Sᴴ S′; S′ = Σ_f (prefix)(i c_f K_{γ_f})(Q_f).]
Lemma F2 (locality). R_Y(s) is supported on cone(Y) := thicken Y (F r₀), and it depends only on the h_{Y'} with
  Y' ⊆ cone(Y). Same for every Taylor coefficient.
Lemma F3 (Taylor coefficients). R_Y(s) = Σ_{m≥0} s^m R_Y^[m] (entire). R_Y^[m] is an explicit sum of nested
  commutators of m+1 terms in cone(Y), with coefficients that are polynomials in c, d over ℚ. Bound:
  ‖R_Y^[m]‖ ≤ 6Δ (C_F Δ)^m / m!, where C_F := 2 (Σ_f |c_f|) n_cone(r₀,Λ) (the factor 6 ≥ 1 + 2|c| + |d|).
  [Gate cancellation: R_Y(s) equals the same expression with every layer restricted to its terms inside cone(Y);
  then the multinomial expansion of Π exp(i s c_f ad_{K_f}) gives the coefficients and the bound.]
Lemma F4 (order 4, global). Σ_Y R_Y^[m] = 0 for m = 0, 1, 2, 3.
  Proof via jets (truncated power series mod s⁵ over Op V q):
  - O1: for a product of exponentials, jet coefficients 0, 1, 2 are 1, ΣA_f, Σ_{f<g} A_f A_g + ½ ΣA_f².
  - O2: palindrome ⇒ the second coefficient is ½(ΣA)², and P(s) P(−s) = 1.
  - O3: if P(s)P(−s) = 1 and P(s) = e^{sQ}(1 + s³E₃ + s⁴E₄ + O(s⁵)), then E₄ = −½[Q, E₃].
  - O4: triple jump: P(cs)P(ds)P(cs) = e^{sQ}(1 + O(s⁵)), using 2c³ + d³ = 0 and O3.
    The direct computation is checked: the coefficient of s⁴ is −[Q,E₃](2c⁴ + c³d + cd³ + d⁴/2) = 0.
  - O5: W = S⁻¹e^{isK} ≡ 1 mod s⁵ ⇒ R = −i W′W⁻¹ ≡ 0 mod s⁴.
  Link to functions: every function here is a finite product of exponentials with absolutely summable power
  series, and the product of two such series is the Cauchy product
  (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm).
Corollary F5. R(s) = Σ_Y R̃_Y(s) with R̃_Y(s) := Σ_{m≥4} s^m R_Y^[m]. This is exact.

## 3. One frame interval, exactly

Lemma I1 (Dyson with polynomial generator). Let G(s) = Σ_{m≥m₀} s^m G_m with Σ_m a^m ‖G_m‖ < ∞, and let
X′ = i[G, X], X(0) = O. Then
  X(a) = Σ_n Σ_{m_1..m_n} i^n a^{n+|m|} κ(m) [G_{m_n}, [ … [G_{m_1}, O] … ]],   κ(m) := Π_{j=1}^n (j + m_1+…+m_j)⁻¹.
  [Induction on the Dyson recursion of Propagator.dyson: ∫₀^t s^{n−1+|m|}·s^{m_n} ds; |κ(m)| ≤ 1/n!.]
Lemma I2. Ad(e^{iaK}) O = Ad(S(a)) (Ad(W(a)) O). Expanding G_m = Σ_Y R_Y^[m] gives commutators that vanish unless
  cone(Y) meets the current support (SupportedOn.commute).
Lemma I3 (cone cancellation). Ad(S(a)) X = Ad(S_cone(X)) X, where S_cone keeps, stage by stage from the innermost,
  only the gates that meet the current support. The support grows by ≤ r₀ per stage, so by ≤ F r₀ per interval.
  Exact (Gate.conj / cone machinery of GateBlocks).

## 4. Atoms (the generators of the restoration steps)

Kernel. flowGen ν_F K P = −i ∫_ℝ g(t) evo K t P dt, with g(t) = ∫_t^∞ ν_F for t > 0 and g(t) = −∫_{−∞}^t ν_F for
t < 0 (Fubini). |g(t)| ≤ C e^{−e^{|t|}/5}.
Moments. M^±_{k,n} := ∫₀^a g(±(ka + v)) (±i v)^n / n! dv, with |M^±_{k,n}| ≤ C a^{n+1} e^{−e^{ka}/5}/(n+1)!.
w-bins. σ := 2^−s_w, s_w := ⌈log₂(8 Δ T_max)⌉; bins β = 0..2^s_w − 1, w̄_β = βσ, w = w̄_β + w′, w′ ∈ [0, σ).
  Frame Hamiltonian K_β := K + w̄_β P. Its gates for the slope are products of the library gates
  e^{i c_f a 2^−j h_Z} over the bits of β, so ≤ s_w letters each. The perturbation w′P is the "slope insertion".
Atom data ω (Hamiltonian-independent, discrete):
- a sign ±;
- an interval count k;
- a bare list ((Y_1, side_1), …, (Y_{n_b}, side_{n_b})), where Y = Z is allowed as a w′-term;
- for each nonempty interval i ≤ k, an ordered event list of (Y, m ≥ 4, side) for the residual and (slope, m ≥ 0,
  side) for the insertion, stored sparsely as nonzero intervals with a count and addresses;
- the w′-power m_w := (number of slope insertions) + (w′-terms in the bare list).

Evaluation:
  E_K(ω) := Ad(S_cone)^{(k)} ∘ [events of interval k] ∘ … ∘ Ad(S_cone)^{(1)} ∘ [events of interval 1] ∘ [bare]
  applied to P. Each commutator is expanded into its two sides. The Taylor coefficients R_Y^[m] and P^[m]
  (Taylor coefficients of S(s)ᴴ P S(s)) are expanded into words of normalised terms.
Multiplier:
  z(ω) := −i M^±_{k,n_b} · Π_intervals i^{n_i} a^{n_i + |m^(i)|} κ(m^(i)) · (rational Suzuki/Taylor coefficients)
          · Δ^{#term letters} · (±1 from the sides).
Degree. δ_N := ⌈(κ′/4) ln N⌉ (so e^{δ_N} ≤ e N^{κ′/4}) and
  d(ω) := 1 + m_w + δ_N (n_b + n_ev + exc) + ⌈e^{ka/2}⌉ − 1,   exc := Σ(m_j − 4) + Σ m_slope.

Lemma A1 (exact atom expansion). For w in bin β: flowGen ν_F (K + wP) P = Σ_ω (w − w̄_β)^{m_w(ω)} z_β(ω) E_{K,β}(ω),
  absolutely summable.
Lemma A2 (weighted scale). Σ_ω σ^{m_w} |z(ω)| e^{d(ω)} ‖letters‖ ≤ C(r₀) Δ.
  - Times T = ka ≤ T_max: crude counting.
    - Distributing n events over k intervals: Σ_{n_1+…+n_k=n} Π a^{n_i}/n_i! = T^n/n! (from κ ≤ 1/n_i!).
    - Taylor order m ≥ 4: a^m (C_FΔ)^m/m! ≤ (C_FΔa)^4 (C_FΔa)^{m−4}.
    - Location: a predecessor (P or an earlier event) and a point of its ball of radius F r₀(k+2), at most
      (1+n) C(r₀)(k+2)² choices; (1+n)^n/n! ≤ e^{n+1}.
    - Two sides per commutator.
    So the base per event is β_ev e^{δ_N} with β_ev = e² C T (k+2)² Δ (C_FΔa)^4 ≈ C T³Δ⁵a² ≤ N^{−3κ′/2} (P1, P2).
    Bare list: connected sequences, ≤ C^n (n+|Z|)!/|Z|! choices against v^n/n!, base C Δ a e^{δ_N} (P3).
  - Times ka > T_max: the global bound e^{C N² Δ t} against e^{−e^t/5}; these atoms have degree > C_a E.
Lemma A3 (reach). supp E_K(ω) ⊆ thicken Z ρ(ω), with ρ(ω) := ρ_det(k) + F r₀ (n_b + n_ev) and
  ρ_det(k) := r₀ + F r₀ (k + 2) (it does not depend on the bin). Slope insertions stay within F r₀ of Z.
Lemma A4 (locality, the key lemma). E_K(ω) depends only on {h_Y : Y ⊆ thicken Z (ρ(ω) + 2F r₀)}, and z(ω)
  does not depend on K. Hence, if K and K′ agree there, E_K(ω) = E_K′(ω).
Lemma A5 (letters). #letters(ω) ≤ C(r₀) (k+1)³ (1 + n_b + n_ev + exc + m_w) + s_w F (k+1) ≤ C (T_max/a)³ d(ω).

## 5. Restoration steps, the difference, a correction

Lemma V1 (step with bins). prop(A)(1) is the sum over n, over non-decreasing bin sequences β_1 ≤ … ≤ β_n, and over
  atoms ω_1..ω_n of
    Π_bins σ^{n_β + Σ m_w} κ(m_w of the atoms in the bin) · Π z(ω_i) · E(ω_1)⋯E(ω_n).
  The same holds for propInv (reversed order, sign (−1)^n). The weighted scale is ≤ e^{C(r₀)Δ}.
  [Split the simplex 0 < w_1 < … < w_n < 1 by bins; inside a bin apply I1-type monomial integrals.]
Lemma D1 (telescoped difference). prop(A)(1) − prop(B)(1) = Σ_n Σ_i ∫ B(w_1)⋯B(w_{i−1}) (A − B)(w_i) A(w_{i+1})⋯A(w_n).
Lemma D2 (reaching words). By A4, (A − B)(w) = Σ_{ω : ρ(ω) + 2F r₀ ≥ d} (w − w̄)^{m_w} z(ω) (E_new(ω) − E_old(ω)).
  If ka ≤ T_max, then n_b + n_ev ≥ n₀ := ⌈(d − ρ_det(K_max) − 2F r₀)/(F r₀)⌉ ≥ d/(2F r₀) ≥ r/C(r₀) (P6). So
  the weighted scale of the marked atom is ≤ C Δ N^{−κ′ n₀}, and its degree is ≥ δ_N n₀ ≥ c₁ r log r.
Lemma C1 (one correction).
    (corr j Z).op − 1 = ginv(Ncone) · propInv(B)(1) · (prop(A)(1) − prop(B)(1)) · gprod(Ncone).
  The old steps in the cone are coneCount r₀ M r = O(r) (GateBlocks.length_late_le). Every word has degree
  ≥ c₁ r log r, and the weighted scale is ≤ e^{C(r₀,M) Δ r} · C Δ N^{−κ′ n₀} ≤ e^{−c₂ r log r} (P10). The same
  holds for inv − 1.

## 6. Tile product and truncation

Lemma T1. Let g_T be the ordered product of the grouped corrections 1 + B_i in the tile (corrLayers / block
  grouping). Then g_T = Σ_{ordered subsets} Π B_i: draw the nonzero positions with a unary count and ordered
  addresses. The weighted scale of the nonempty words is ≤ N⁻¹ (P12).
Lemma T2. Truncation at total degree C_a E costs ≤ e^{−aE} (P13). Every retained word has ≤ C (log E)³ N^{3κ′}
  (d+1) letters, so a word of degree ≤ C_a E has ≤ E·N^{4κ′} = E·N^γ letters.
Leftover gates of length X₂ (g_T ĝ_T⁻¹ from the earlier stage) are outside this design.

## 7. Parameters (T1) and checked inequalities

E is the budget. N ∈ [c E/log E, C E/log E]. The lengths are r ∈ [N^γ, C N], γ ∈ (0, 1/8]. κ′ := γ/4,
a := 2^−⌈κ′ log₂ N⌉, p = 4, F = 3(2Λ−1), T_max := 3 log(E+2), K_max := ⌈T_max/a⌉, s_w, σ as in §4,
δ_N := ⌈(κ′/4) ln N⌉, degree weight λ = 1. Threshold used: log s ≥ C₀(1+b) with N ≥ s, so Δ ≤ log N / C₀.

| # | quantity | bound | why |
|---|----------|-------|-----|
| P1 | β_ev := e C_R(r₀) Δ⁵ T_max³ a² | ≤ N^{−3κ′/2} | Δ⁵ T_max³ = N^{o(1)} |
| P2 | e^{δ_N} β_ev | ≤ N^{−κ′} | e^{δ_N} ≤ e N^{κ′/4} |
| P3 | bare event: e C_B Δ a e^{δ_N} | ≤ N^{−κ′/2} | a = N^{−κ′} |
| P4 | Taylor excess: C_F Δ a e^{δ_N} | ≤ N^{−κ′/2} | same |
| P5 | slope insertion: σ Δ T_max e | ≤ e/8 | choice of s_w |
| P6 | ρ_det(K_max) + F r₀ ≤ C(r₀) N^{κ′} log E | ≤ d/2 = N^γ/(400(r₀+1)) | κ′ = γ/4, N ≥ N₀(r₀) |
| P7 | n₀ ≥ d/(2F r₀) | ≥ r/C(r₀) | P6 |
| P8 | degree of a reaching word ≥ δ_N n₀ | ≥ c₁ r log r | r ≤ C N, so ln N ≥ ln r − C |
| P9 | one step: e^{C(r₀)Δ}; cone: e^{C(r₀,M)Δ r} | | V1, coneCount |
| P10 | e^{C(r₀,M)Δ r} N^{−κ′ n₀} | ≤ e^{−c₂ r log r} | c₁ log r ≥ 2C(r₀,M)Δ since log r ≥ γ C₀(1+b), C₀ large |
| P11 | letters per word | ≤ C (log E)³ N^{3κ′}(d+1) | A5 |
| P12 | Σ over the tile (≤ C N² corrections per level, O(log N) levels) | ≤ C N² log N e^{−c₂ N^γ} ≤ N⁻¹ | P10 |
| P13 | tail above degree C_a E | ≤ e^{−C_a E}·e^{1/N} ≤ e^{−aE} | C_a ≥ a + 1 |

In P10, the w-bins are what give the step scale e^{CΔ}. Without bins (option W0: frame for K, the whole wP as
insertions, A(w) exactly polynomial in w, no bins) the atom scale is e^{C b log(2+b)}. Then the condition
becomes γ log N ≥ C e^{C b log(2+b)}. That holds only if the threshold is log s ≥ C(1+b) log(2+b), or if b is
bounded. W0 is simpler (one κ formula on [0,1], no bin sequences). Choose W0 if you prefer to strengthen the
threshold.

## 8. Order of proof and Lean files (estimates)

1. JetCalculus.lean (~900): jets mod s^k over a ring, exp jets, products, palindrome lemma O1–O2, O3, triple jump
   O4; link to summable power series of finite exponential products.
2. ProductFormula.lean (~1400): colouring, stages, S, R_Y, F1 (variation of constants: hasDerivAt of products of
   exponentials), F2, F3 (multinomial bound), F4 (via jets), F5.
3. IntervalDyson.lean (~800): I1 (on Propagator.dyson; κ by induction; swapping tsum and integral), I2, I3 (cone
   cancellation with SupportedOn).
4. FrameWords.lean (~2200): atom data type, evaluation, multiplier, degree, reach. A1 is the composition of
   intervals, the bare Taylor series of ad_K, and the slope insertions. A2 is the counting with predecessor
   balls; large times are handled separately. A3, A4 (locality and cancellation), A5.
5. KernelMoments.lean (~500): Fubini for flowGen, g and its tail, moments, and the assembly of A1.
6. CorrectionWords.lean (~1300): V1 (bins), D1, D2, C1, matching with stepGate, gen_eq, gen_eq_common, Gate.conj.
7. TileWords.lean (~600): sparse products, truncation, letter count, final statement.

In total about 7700 lines (range 6000–10000). Nothing from Quadrature, EvolutionWords, LiebRobinsonWords or
BlockRegisters is needed. The abstract word-sum layer (sums, products, sparse products, truncation) is also
needed by P2 and P3; it should be written once, in FrameWords or in a separate WordSums.lean (~500).

## 9. T2/T3 (polylog slack)

Same construction with a := c_a 2^−⌈5 log₂ log E⌉ (c_a a small dyadic constant) and δ := ⌈ln ln E⌉ per event.
Then:
- per-event base ≤ c_a²(log E)^{−2};
- cone ρ_det ~ (log E)^6 ≪ N^γ;
- letters per atom ≤ (log E)^{18+o(1)}, so per word ≤ polylog·(d+1), as required.
The crude count gives difference words of weight ≤ e^{−c r log log E} (not r log r). With w-bins this suffices
in T2: e^{CΔr − c r log log E} needs log log E ≫ Δ, and log log E ≥ a₀ log m ≥ a₀ log s ≥ a₀ C₀ Δ.
Refinement if r log r is needed: count the chain of events that carries the reach. Its locations are bounded by
the time gaps, and ∫ Π (g_i/a)² over the gap simplex ~ a^{−2n}T^{3n}/(3n)! gives the factorial back. This is
risky to formalise.

T3 (added 23 Dec, after the interface questions of the T3 designer). Here Δ ≤ log E/C only, and E can be as
small as m.
- Each correction carries e^{C(r₀,M)Δr} from the O(r) old steps in its cone. The crude decay e^{−c r ln ln E}
  then does NOT beat it, because Δ can be ≫ ln ln E. Two fixes:
  - Fix 1: the refined chain count above. It gives e^{−c r log r}, which wins because log r ≥ log s ≥ C₀Δ. It
    keeps letters ≤ C(log E)^{18}(d+1).
  - Fix 2: the step a := c_a(log E)^{−5}·2^{−⌈C′Δ⌉}. The crude count then suffices, but letters per atom and the
    cone radius grow by 2^{3C′Δ} ≤ E^{ε} and 2^{C′Δ} respectively.
- Cone condition: only corrections with r ≥ x ≥ C(r₀)(log E)^6 are covered; Fix 2 needs x ≥ C(log E)^6 2^{C′Δ}.
  The deterministic cone at time T_max must stay below d/2.
- Torus: all statements use Site.dist; regions may be the whole torus, and the words stay local. If the old
  ball already covers the torus, the correction is exactly 1.
  Colouring valid for any side D ≥ 2r₀+2: blocks of side in [2r₀+1, 4r₀+2], a product of proper cycle colourings
  (≤ 9 block colours), and the index of the support inside its block. Alternatively use block layers: Strang/Suzuki
  over ≤ 9 block colours, with letters = block evolutions on ≤ (6r₀+3)² sites, which gives fewer stages.
- Serial interface (SerialWordProgram): every word is one ordered product of letters, with each commutator expanded
  into its two sides.
  - Letters: unitary gates, and h_Y/Δ with the dilation [[A, √(1−A²)], [√(1−A²), −A]].
  - Sampling: prob is a product of independent choices, with Poisson counts and i.i.d. addresses for the sparse
    products. Non-canonical encodings (unsorted, repeated, or not the first eligible predecessor) get weight 0.
    Then prob(S) = e^{−P}Π q_i and sc = e^{P}.
  - Key length O(E log E).
  - Scalars are products of normalised factors ≤ 1. Two-index table: the kernel moments only.

## 10. Risky steps

R1 (highest). Order conditions via jets, and the link between jets and Taylor coefficients of entire matrix
   functions in a noncommutative normed algebra. Mathlib has little here. Fallback: prove everything for explicit
   power series (finite products of exp series) with Cauchy products.
R2. The counting bound A2: sums over event histories with predecessor balls, sides, Taylor excess and large times.
   Power slack keeps all bounds crude, but the bookkeeping is long.
R3. A data type for words, and an evaluation that is literally independent of terms outside the reach. Evaluate
   inside restrict/embed of thicken Z (ρ + F r₀).
R4. The w-bin decomposition of the Dyson simplex (non-decreasing bin sequences, ties inside a bin). This is
   avoided with option W0.
R5. Integration with corr, Gate.conj, grouping and tile products, and the leftover gates of length X₂.
R6. P10 needs the threshold log s ≥ C₀(1+b) with C₀ larger than C(r₀,M)/c₁. Check that this is compatible with
   the constants already fixed in MeshScales.

## 11. Answers to the questions

- Frame: a product formula of order 4 with dyadic step N^−κ′ (T1) or (log E)^−5 (T2/T3). A block decomposition
  into constant-size blocks does not work: its boundary residual is of order b, not small, and the residual events
  then grow like a lattice animal (n! choices).
- Difference: no commutator chain. Locality of frame words gives the cancellation, see §5 D2.
- Restoration parameter w: dyadic bins and a polynomial in w′, with the exact simplex weights κ (or W0). The O(r)
  old steps give e^{CΔr}, which is absorbed by P10.
- Dyadic quadrature: not needed. For the record: a positive quadrature exact up to degree n exists on any grid of
  step h ≤ n^−4/16. Carathéodory works on the grid because a polynomial of degree < n that is ≥ 0 on the grid is
  ≥ −2n²h max|p| on [0,1] (Markov). But Markov's inequality is not in Mathlib, so avoid it.
- Letters: see §0.5. Deterministic: positions, sides, counts, κ, factorials, powers of a and σ. Real: the
  library (frame and slope gates, normalised terms, one index per position), the kernel moments (two indices, the
  same for every Hamiltonian), and the Suzuki constants. Rounding H to 10E bits is not needed in P1.

## 12. Status at the pause (23 Dec, about 02:20)

**Compiles.** /tmp/claude-0/s/988028553496/scratchpad/pf/ProductFormula.lean, a copy of pf/PF1.lean.
- Checked with pf/mk.sh against the project oleans: 0 errors, no sorry.
- Nothing has been written to the project folder.
- Contents: the formal layer over a ring with Algebra ℂ.
  - AgreeBelow with its API, including coeff_mul_sub (the first coefficient where two products can differ).
  - expS, scaleS, prodS, invS; expS_mul_expS for commuting elements; prodS * invS = 1.
  - The palindrome identity S(s) S(−s) = 1.
  - agreeBelow_succ_of_even: in a palindrome, an even first deviation F gives 2F = 0.
  - agreeBelow_succ_triple: the triple jump with 2c^m + d^m = 0.

**Open, in this order:**
1. derivS with the Leibniz rule; derivS (prodS l) = prodS l * genS l. flowGenS := genS − invS·C Q·prodS vanishes below p when prodS agrees with expS Q below p+1 (F4, formal).
2. The Suzuki recursion on stages (ℝ × colour), from the base list "half ++ half.reverse".
   - The order theorem: AgreeBelow (2k+3), so p = 2k+2.
   - Explicit coefficients c_k = 1/(2 − 2^{1/(2k+3)}), d_k = 1 − 2c_k.
3. Analytic layer:
   - Entire series and evalS: Cauchy product, exp, and the termwise derivative via hasDerivAt_tsum_of_isPreconnected over ℂ and comp_ofReal.
   - F1 via prop_unique: prop (fun s => −(I • R s)) t = exp(−(I t)•K) * S t for all real t.
4. Per-term residual resS = frame part − stage part, with Σ_Y resS = I • flowGenS (F4, F5). Coefficients Hermitian.
5. F2/F3 by a formal cone restriction (hitS/coneS) on gate descriptors (term, coefficient). Same-colour gates are disjoint, so the cone grows by r₀ per stage. Bound ‖R_Y^[m]‖ ≤ ‖h_Y‖ (1 + Σ_f|c_f|) (2M)^m/m!.

**Interface, decided so far.**
- **P3 (aad98f5249267a12d):** proposal in SHARP_IFACE.md sent; no reply yet. C.1 is open: the deduplicated union of balls versus a single ball.
- **T3 (a25266b8e03806a28):** accepts the flat records.
  - No space conflict with power slack (E ≤ L^{2−κ}). Every letter counts as an active site; the condition is (letters per word) × (sites per letter) ≤ αN².
  - Letters are unitary. A Hermitian contraction is the average of two unitaries, and a scalar of modulus ≤ 1 is the average of two phases; each costs one key bit. So there are no dilation ancillas.
  - Slot j is read from a fixed block of register spins. All decoding (the sort of E.2, the union D_i, predecessor pointers) happens in PREP.
  - Either choice in C.1 is fine for T3.
- **IntervalDyson (a4170abd9b7784656):** letters with degrees; Σ' over List α plus a fixed-length form; the forward Heisenberg expansion with corollaries; locality (linked lists); I3 for unitary gates via hit.
  - I asked in addition for the side expansion of nestedComm, and for the BACKWARD form V O Vᴴ with V = prop (I • A), earliest letter outermost. That form is for the partial interval with the frame inside.
- **Coordinator:** my judgement of remark 2 and the kernel statements were sent.
  - Remark 2: the general-order induction is adopted. Events are rare, with ball validity R(i, j). No time digits. Gap-encoded Bernoulli processes for the non-rare ordered choices.
  - The n! correction to my earlier note to T3 is in SHARP_IFACE.md, B.
