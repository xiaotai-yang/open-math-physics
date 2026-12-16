// Standalone source, tested with Typst 0.15.2. No external packages or fonts are required.
#set document(title:"Thermalization of two-dimensional Heisenberg systems with unfrustrated exchange signs",
    description:"Proposed proof for a quantum Gibbs sampler with fixed local rates. Research preprint.")
#let ink = rgb("#16232d")
#let blue = rgb("#155373")
#let muted = rgb("#495867")
#let hair = rgb("#a8b4be")
#let tint = rgb("#e8f1f5")
#let copper = rgb("#984729")
#let pageheads = (
  "Introduction", "The sampler", "Annular rotations", "Separated spin insertions",
  "Loop connections", "Lee–Yang stability and quantum measurements", "Thermal transport",
  "The comparison proof", "Weak pulses", "A pressure estimate", "Typical local states",
  "The physical swap", "Local free energy", "Interior recovery", "A thermal window", "Entropy along a seam",
  "Resetting a tile", "Mixing and entropy", "Discussion", "References"
)
#set page(paper:"a4", margin:(left:26mm,right:26mm,top:24mm,bottom:23mm), numbering:none,
 header:context {
    let num=counter(page).get().first()
    if num>1 {
      set text(8.5pt, fill:muted)
      let sec = counter(heading).get().first()
      let here-heads = query(heading.where(level:1)).filter(h => h.location().page()==num)
      if here-heads.len()>0 and here-heads.first().location().position().y < 130pt {
        sec=counter(heading).at(here-heads.first().location()).first()
      }
      let left = if calc.odd(num) { pageheads.at(calc.clamp(sec - 1,0,pageheads.len()-1)) } else {"Heisenberg systems with unfrustrated exchange signs"}
      [#left #h(1fr) #num]
      v(-4pt)
      line(length:100%,stroke:0.4pt+hair)
    }
 })
#set text(font:"Libertinus Serif",size:10.75pt,lang:"en",fill:ink,hyphenate:true)
#set math.equation(supplement:[Eq.])
#set par(justify:true,leading:0.655em,spacing:0.73em)
#set heading(numbering:"1.1")
#set block(spacing:0.75em)
#show heading.where(level:1): it => {
  set text(size:15pt,weight:"bold",hyphenate:false)
  set par(justify:false)
  block(above:1.25em,below:0.65em,sticky:true)[#it]
}
#show heading.where(level:2): it => {
  set text(size:11.9pt,weight:"bold",hyphenate:false)
  set par(justify:false)
  block(above:1em,below:0.48em,sticky:true)[#it]
}
#show math.equation.where(block:true): set block(above:0.72em,below:0.72em)
#show link: set text(fill:blue)
#show ref: set text(fill:blue)
#show figure.caption: set text(size:9.6pt)
#show figure.caption: set par(leading:0.57em,justify:true)
#show figure: set block(above:1.15em,below:1.1em)
#show raw: set text(size:9pt)
#let eq(body) = math.equation(block:true,numbering:"(1)",body)
#let er(id) = [(#ref(id,supplement:none))]
#let sec(id) = [§#ref(id,supplement:none)]
#let results = (
  gap: ("Theorem 1","Modified log-Sobolev inequality, gap and mixing time"),
  rows: ("Lemma 2","Dissipation as a mirror error"),
  ann: ("Proposition 3","An operator on a separating annulus"),
  multi: ("Proposition 4","Many separated probes"),
  spin: ("Theorem 5","Exponential decay of loop connections"),
  stable: ("Lemma 6","Stability of the thermal vector"),
  rayleighpair: ("Lemma 7","A conditional two-spin bound"),
  detector: ("Theorem 8","A bound for an arbitrary quantum measurement"),
  transport: ("Proposition 9","Local unitary transport of the purification"),
  variation: ("Proposition 10","Local free-energy optimality"),
  recovery: ("Proposition 11","Interior recovery with an entropy budget"),
  typical: ("Proposition 12","Quantitative mean local agreement"),
  seam: ("Proposition 13","Cost of a doubled swap"),
  tile: ("Lemma 14","A test on an interior tile"),
  pulses: ("Lemma 15","Stability under weak pulses"),
  words: ("Lemma 16","Pressure of growing words"),
  charge: ("Lemma 17","Approximate invariance at the chosen scale"),
  swap: ("Lemma 18","A physical swap with controlled mirror error"),
  cutoffs: ("Lemma 19","Two independently adjustable cutoffs"),
  smooth: ("Lemma 20","A dominated approximation of the minimizer"),
  comm: ("Lemma 21","A logarithmic commutator estimate"),
  window: ("Lemma 22","Thermal comparison on a window"),
  rate: ("Lemma 23","Comparison of entropy rates"),
  reset: ("Lemma 24","Cost of resetting a tile"),
  rough: ("Proposition 25","A preliminary entropy inequality"),
  gns: ("Proposition 27","GNS gap and complete entropy decay"),
  eb: ("Corollary 28","A logarithmic upper bound for exact entanglement breaking"),
  joint: ("Corollary 29","A joint trace norm estimate"),
  shield: ("Corollary 30","Screening a quantum exterior"),
  unbounded: ("Proposition 26","Two mixed-sign examples with slow relaxation"),
)
#let statement(key) = {
  let (num,name)=results.at(key)
  block(sticky:true,above:1.05em,below:0.35em)[#metadata(key)#label("th-"+key)#strong(num) #emph[(#name)]]
}
#let th(key) = link(label("th-"+key),results.at(key).first())
#let pf(key) = [*Proof of #th(key).*]
#let qed = box(width:0.65em,height:0.65em,stroke:0.55pt)

// Bibliography.
#let sources = (
  mw: ([N. D. Mermin and H. Wagner], [Absence of ferromagnetism or antiferromagnetism in one- or two-dimensional isotropic Heisenberg models], [_Phys. Rev. Lett._ *17*, 1133 (1966)], "https://doi.org/10.1103/PhysRevLett.17.1133"),
  beard: ([B. B. Beard, R. J. Birgeneau, M. Greven, and U.-J. Wiese], [The square-lattice Heisenberg antiferromagnet at very large correlation lengths], [arXiv:cond-mat/9709110 (1997)], "https://arxiv.org/abs/cond-mat/9709110"),
  ckg: ([C.-F. Chen, M. J. Kastoryano, and A. Gilyén], [An efficient and exact noncommutative quantum Gibbs sampler], [arXiv:2311.09207 (2023)], "https://arxiv.org/abs/2311.09207"),
  kb: ([M. J. Kastoryano and F. G. S. L. Brandão], [Quantum Gibbs samplers: the commuting case], [arXiv:1409.3435 (2014)], "https://arxiv.org/abs/1409.3435"),
  rfa: ([C. Rouzé, D. Stilck França, and Á. M. Alhambra], [Efficient thermalization and universal quantum computing with quantum Gibbs samplers], [arXiv:2403.12691 (2024)], "https://arxiv.org/abs/2403.12691"),
  bc: ([T. Bergamaschi and C.-F. Chen], [Fast mixing of quantum spin chains at all temperatures], [arXiv:2510.08533 (2025)], "https://arxiv.org/abs/2510.08533"),
  cd: ([H. Chen and Z. Ding], [Spectral analysis beyond the spectral gap: rapid mixing of quantum Gibbs samplers in one dimension], [arXiv:2610.05848 (2026)], "https://arxiv.org/abs/2610.05848"),
  on: ([OpenAI], [Exponential decay in two-dimensional classical $O(n)$ models], [Preprint, 23 September 2026], "https://github.com/openai/math/blob/main/preprints/Exponential-decay-in-two-dimensional-classical-On-models-September-23-2026/paper.pdf"),
  dhy: ([J. Ding, F. Huang, and P. Yang], [Exponential decay for the two-dimensional Heisenberg model], [arXiv:2611.04908 (2026)], "https://arxiv.org/abs/2611.04908"),
  loops: ([D. Ueltschi], [Random loop representations for quantum spin systems], [arXiv:1301.0811 (2013)], "https://arxiv.org/abs/1301.0811"),
  ly: ([S. Bravyi, D. Gosset, Y. Liu, and B. Wong], [Efficient quantum algorithm for Heisenberg spin systems], [arXiv:2607.14401 (2026)], "https://arxiv.org/abs/2607.14401"),
  lr: ([B. Nachtergaele, R. Sims, and A. Young], [Quasi-locality bounds for quantum lattice systems. Part I. Lieb–Robinson bounds, quasi-local maps, and spectral flow automorphisms], [arXiv:1810.02428 (2018)], "https://arxiv.org/abs/1810.02428"),
  jj: ([J. Jiang and N. Ju], [Quantum simulation of low-temperature impurity models], [arXiv:2611.30187 (2026)], "https://arxiv.org/abs/2611.30187"),
  qbp: ([Á. Capel, M. Moscolari, S. Teufel, and T. Wessel], [From decay of correlations to locality and stability of the Gibbs state], [arXiv:2310.09182 (2023)], "https://arxiv.org/abs/2310.09182"),
  uhl: ([A. Uhlmann], [The “transition probability” in the state space of a $*$-algebra], [_Rep. Math. Phys._ *9*, 273–279 (1976)], "https://doi.org/10.1016/0034-4877(76)90060-4"),
  yang: ([T. H. Yang], [Improved estimate of local Markovianity for quantum Gibbs states], [arXiv:2609.38007 (2026)], "https://arxiv.org/abs/2609.38007"),
  winter: ([A. Winter], [Tight uniform continuity bounds for quantum entropies: conditional entropy, relative entropy distance and energy constraints], [arXiv:1507.07775 (2015)], "https://arxiv.org/abs/1507.07775"),
  lm: ([E. Lieb and D. Mattis], [Ordering energy levels of interacting spin systems], [_J. Math. Phys._ *3*, 749–751 (1962)], "https://doi.org/10.1063/1.1724276"),
  cdl: ([H. Chen, Z. Ding, and J. Lu], [Size-independent logarithmic Sobolev inequalities for quantum Gibbs samplers], [arXiv:2610.31571 (2026)], "https://arxiv.org/abs/2610.31571"),
  gg: ([L. Gao and J. Guo], [Tight entropy contraction beyond detailed balance], [arXiv:2609.24953 (2026)], "https://arxiv.org/abs/2609.24953"),
  ggw: ([L. Gao, J. Guo and S. Wang], [Complete modified logarithmic Sobolev inequalities for one-dimensional quantum spin chains], [arXiv:2610.28600 (2026)], "https://arxiv.org/abs/2610.28600"),
  locent: ([M. Popp, F. Verstraete, M. A. Martín-Delgado and J. I. Cirac], [Localizable entanglement], [arXiv:quant-ph/0411123 (2004)], "https://arxiv.org/abs/quant-ph/0411123"),
  hrf: ([E. P. Hanson, C. Rouzé and D. Stilck França], [Eventually entanglement breaking Markovian dynamics. Structure and characteristic times], [arXiv:1902.08173 (2019)], "https://arxiv.org/abs/1902.08173"),
)
#let citep(..keys) = {
  let nums = keys.pos().map(k=>link(label("ref-"+k),str(sources.keys().position(i=>i==k)+1)))
  box[\[#nums.join([, ])\]]
}
#let references() = {
  set text(size:9.8pt)
  set par(leading:0.52em,justify:false)
  for (idx,p) in sources.pairs().enumerate() {
    let (id,vals) = p
    let (authors,title,pub,url)=vals
    block(breakable:false,spacing:6.4pt)[
      #metadata(id)#label("ref-"+id)
      #grid(columns:(2.8em,1fr), [\[#(idx+1)\]], [#authors. #title. #link(url,pub).])
    ]
  }
}

#align(center)[
  #set par(justify:false,leading:0.52em)
  #v(1mm)
  #text(size:17pt,weight:"bold",hyphenate:false)[Thermalization of two-dimensional \ Heisenberg systems with unfrustrated exchange signs]
  #v(2.5mm)
  #text(9.6pt,fill:muted)[Proposed proof · Research draft for independent review · 13 December 2026]
]
#v(1.5mm)
#pad(x:5mm)[
  #set text(size:10.1pt)
  #set par(leading:0.58em)
  *Abstract.* We propose a proof of rapid mixing for the exact quantum Gibbs sampler of Chen, Kastoryano and Gilyén at each fixed positive temperature. We allow ferromagnetic and antiferromagnetic bonds on the same sample. The exchanges have bounded magnitude and fixed finite range. Each cycle of nonzero bonds must contain an even number of antiferromagnetic bonds. We combine noncommuting spin rotations and a representation by random loops with two types of vertices to prove exponential decay of loop connections. A Lee–Yang argument controls joint measurements in the purification. We then compare the dissipation with a transported sum of commuting projections. This gives a uniform gap, a modified logarithmic Sobolev inequality and worst-input mixing time of order $log(2+N)+log(1/epsilon)$ at fixed rates per spin. A signed long-range example shows that a bound on incident exchange alone is insufficient.
]
= Introduction <intro>

How slowly can a two-dimensional quantum magnet relax when a thermal bath acts at every spin? Spin symmetry rules out spontaneous magnetization of the usual ferromagnetic or staggered type at positive temperature in the homogeneous setting #citep("mw"). Numerical studies of the antiferromagnet nevertheless find very large correlation lengths #citep("beard"). With spatially varying couplings one can also ask whether rotation-invariant observables or quantum coherences on whole regions relax slowly. Here the exchange pattern may depend on sample size, and even the preferred relative alignment can alternate from bond to bond.

== Statement

Let $Lambda$ be a nonempty finite subset of $ZZ^2$ or of a square discrete torus $(ZZ \/ L ZZ)^2$. Use maximum-coordinate distance $d$, with shortest periodic differences on the torus. At each of $N=abs(Lambda)$ sites put one qubit. Write $bold(sigma)$ for the Pauli triple. For an integer range $R_0>=1$, $0<beta,J<infinity$ and unordered pairs $e={x,y}$ with $0<d(x,y)<=R_0$, consider
#eq($ H=sum_(e={x,y}) J_e bold(sigma)_x dot bold(sigma)_y, quad
 J_e=-a_e epsilon_x epsilon_y, quad 0<=a_e<=J, quad
 rho=e^(-beta H)/Z . $) <model>
The labels $epsilon_x in {+1,-1}$ can be chosen arbitrarily. Thus $J_e>0$ means antiferromagnetic exchange across labels, $J_e<0$ ferromagnetic exchange within a label. Pairs may be absent, recorded by $a_e=0$. Each pair is counted once. If one uses spin matrices $bold(sigma)/2$, the exchange coefficient is $4 J_e$.

We call the signs _unfrustrated_ if the labels exist. Equivalently, every cycle in the graph of nonzero pairs has an even number of positive couplings. Multiplication of the edge sign equations proves necessity. Conversely, choose one label per component and propagate it along paths. The cycle rule gives path independence. This definition concerns the signs. A spin need not be able to minimize each incident quantum term separately. In particular a local change of basis cannot exchange the two signs of an isotropic qubit bond, whose lower eigenspace has dimension one for positive exchange and three for negative exchange.

We use the exact Chen–Kastoryano–Gilyén (CKG) generator #citep("ckg") with Gaussian energy bandwidth $1/beta$, shifted Metropolis acceptance and the three onsite Pauli inputs at unit rate each. The mixing time is the least time at which the trace norm distance to $rho$ is at most $epsilon$ for every initial density matrix. See #sec(<sampler>) for precise conventions.

#block(breakable:false)[
#statement("gap")
For every choice of the exchanges in #er(<model>), the spectral gap of minus the generator is bounded below by a positive constant depending only on $beta,J,R_0$. Moreover, for the channel on states $Phi_t$, every initial density $sigma$ and every $t>=0$,
#eq($ D(Phi_t (sigma) parallel rho)<=e^(-kappa t)D(sigma parallel rho), quad kappa=kappa(beta,J,R_0)>0 . $) <ordinary>
Equivalently $-tr((cal(L)_* sigma)(log sigma-log rho))>=kappa D(sigma parallel rho)$ for every faithful input. This is the ordinary modified logarithmic Sobolev inequality, with constant $kappa/2$ in the convention using twice the constant in the exponent. For $0<epsilon<=1/2$,
#eq($ t_"mix" (epsilon) = Theta_(beta,J,R_0) (log(2+N)+log(1/epsilon)) . $) <mixbound>
More precisely, in the amplitude coordinates of #sec(<amplitudes>), let $K$ represent minus the generator. There is an exponentially localized unitary $U$ on the doubled lattice carrying a product of Bell pairs to $psi=sqrt(rho)$. Let $cal(N)_U$ be the conjugate by $U$ of the sum of the projections off the Bell state at each doubled site. Then
#eq($ c cal(N)_U <= K <= C cal(N)_U, quad
 D(Y^2 parallel rho)<=C ⟨Y,cal(N)_U Y⟩ quad (Y>=0, norm(Y)_2=1). $) <form>
The conclusions also hold for the Gaussian acceptance specified in #sec(<mixing>). There is no lower bound on the nonzero couplings. If all input rates are divided by $3N$, the time in #er(<mixbound>) is multiplied by $3N$. Section 19 treats the role of the strength and range, the complete entropy inequality with an untouched reference, and a logarithmic upper bound for exact entanglement breaking.

]

== Relation to earlier work

In the commuting setting, Kastoryano and Brandão related sampler gaps to strong clustering #citep("kb"). For noncommuting systems there are high-temperature results #citep("rfa") and all-temperature results in one dimension #citep("bc","cd"). The general criterion of Chen, Ding and Lu #citep("cdl") gives an entropy inequality after one verifies local relaxation and a comparison of quadratic forms along the temperature path. We verify these inputs at the end of the argument. We derive a gap and a preliminary mixing bound with $log^3 (2+N)$ in the size term before using that criterion. Section #ref(<poq>,supplement:none) also gives a direct proof of a stronger amplitude inequality, using their Poisson construction and an elementary tracial estimate.

Our equilibrium argument draws on the fourth variation of rotations for the two-dimensional classical $O(n)$ model #citep("on") and on the random loop representation of quantum spins #citep("loops"). See also #citep("dhy") for a classical loop approach. In the quantum problem the order of the derivatives matters. We keep the resulting commutators and localize their coefficients. The next step uses the Lee–Yang property of tensors, developed for Heisenberg systems in #citep("ly"). We use signed half planes for the purification and a disk at each leg of a time-ordered tensor network. We derive a covariance bound between two arbitrary regional observables and give the proof from the gates onward.

== Where the signs enter

For example, a lattice with ferromagnetic rows and antiferromagnetic couplings between rows has labels $epsilon_(i,j)=(-1)^j$. All magnitudes can vary independently along and between the rows. With diagonal edges allowed, even a triangle is admissible if two edges are antiferromagnetic and the third is ferromagnetic. A single antiferromagnetic edge on a cycle of otherwise ferromagnetic edges is excluded. On a torus the test includes noncontractible cycles.

Three properties connect these signs to the proof. In the expansion of the exponential a ferromagnetic edge is a crossing of two strands. An antiferromagnetic edge reverses the time direction along a strand. The labels make a consistent orientation possible. Second, both types of gate preserve the same domains for their complex variables, so a single stability argument applies after any sequence of gates. Third, we can generate the entire algebra of rotation-invariant tests on connected sets of sufficiently strong bonds. Each edge transposition is the crossing operator or the identity minus the other bond operator. All cuts decrease magnitudes while the labels remain fixed.

== Organization and dependence of the estimates

Sections 3–5 establish the loop bound. Section 6 gives a separate finite-dimensional theorem converting two-leg bounds into control of quantum measurements. Section 7 combines these results. It controls the joint marginal on a square and its distant exterior by cutting between them. It then constructs the unitary transport. None of these sections assumes a gap.

Section 8 proves the form comparison using four local estimates, proved in Sections 9–16. The essential scale is a single large tile. The entropy associated with exchanging its interior must be small compared with the length of its boundary. The quantitative estimates use the following auxiliary parameters, fixed here for ease of reference,
#eq($ w(r)=log(3+r), quad M_"rot"=8192(1+beta J)(1+R_0)^4, quad gamma_⋆=1/(10^4 M_"rot"), quad p=gamma_⋆/1000 . $) <parameters>
These small exponents enter the choice of the tile and have no dependence on $N$. Sections 17–18 deduce the entropy and mixing conclusions.

#block(breakable:false)[
#set text(size:9.6pt)
#set par(leading:.48em,spacing:.35em)
#show outline.entry.where(level:1): set block(above:.4em,below:.4em)
#outline(title:[*Contents*],depth:1,indent:0pt)
]

#v(.45em)
#block(width:100%,inset:10pt,fill:tint,radius:2pt)[
  #set text(size:10.0pt)
  #set par(leading:.53em)
  *Reading the proof.* The estimates below identify the steps that use the sign condition.

  #grid(columns:(27%,1fr),row-gutter:6pt,column-gutter:6pt,
    [*Static estimates* \ §§3–7],
    [The rotation estimates allow either sign on each bond. A common assignment of labels first enters at the loop expansion in §5. It enters a second time in the stability of the purification in §6. These give a unitary preparing the thermal vector in §7.],
    [*Local testing* \ §8, then §§9–16],
    [Read the implication from the four local estimates to the gap in §8 first. Only the estimate for typical local states uses the two bond vertices again. Its proof occupies §§9–11. The geometric dependence of the other three estimates is through the perimeter and through propagation.],
    [*Entropy* \ §§17–19],
    [A reset of a whole tile gives preliminary mixing. A comparison along the temperature path gives a sharp inequality. Copies of the sample turn this into ordinary entropy contraction. The companion article handles an idle quantum reference separately.])
]
#pagebreak(weak:true)

= The sampler in amplitude coordinates <sampler>

The generator is reversible in a weighted inner product on observables. A change of variables turns its quadratic form into a sum of squares in ordinary Hilbert space. In these coordinates one can work with spatial projections on a doubled lattice. We distinguish the locality of the physical Hamiltonian from that of the transformed generator. The latter has exponentially small tails, which will matter when we restrict the dissipation to a tile.

== From observables to a doubled lattice <amplitudes>

Suppress $L$ and let $cal(H)$ denote the spin Hilbert space. The Kubo–Martin–Schwinger (KMS) inner product and the associated isometry are
#eq($ ⟨ F,G ⟩_rho=tr(sqrt(rho) F^dagger sqrt(rho) G), quad
 cal(I)_rho (F)=rho^(1/4) F rho^(1/4)=Y. $) <isometry>
We call $Y$ an _amplitude_. It is a matrix with the Hilbert–Schmidt inner product, or equivalently a vector $sum_(i,j) Y_(i j) |i⟩ |j⟩$ on a physical and a reference copy of the lattice. The two descriptions will be used interchangeably. Left and right multiplication by $A$ act as $A⊗1$ and $1⊗A^top$ in the computational basis. A unit amplitude has marginals $Y Y^dagger$ and $(Y^dagger Y)^top$. We use the reference matrix before transposition and transpose its comparison state in the same way.

The identity observable corresponds to $psi=sqrt(rho)$. Thus $tr(rho F)=0$ becomes $Y perp psi$. At infinite temperature $psi$ is the product $Omega$ of normalized Bell vectors, one per doubled site. We write
#eq($ tau_t (A)=e^(i t H) A e^(-i t H), quad theta(A)=psi^(-1) A psi=tau_(-i beta/2) (A),
 quad A psi=psi theta(A). $) <mirror>
We call the last equality the _mirror identity_. Its error on $Y$ is $A Y-Y theta(A)$. The identity is exact on $psi$ even if $A$ changes the energy. This is why the same test can detect coherences and fluctuations within an energy eigenspace.

All logarithms are natural. We use $norm(dot)$ for operator norm, $norm(dot)_p$ for Schatten norms, and the Hilbert norm for a vector, so $norm(Y)_2=norm(op("vec") Y)$. Relative entropy $D(sigma parallel rho)=tr sigma(log sigma-log rho)$ is infinite when the support condition fails. Spatial neighborhoods use the maximum norm inside the sample. Constants $c,C$ may change between lines. They can depend on $beta,J,R_0$, and on explicitly fixed geometric bounds, but are independent of the volume. In equilibrium arguments we use $s in [0,beta]$ for the varying inverse temperature and keep estimates uniform on that interval. We use the finite-range and time-dependent Lieb–Robinson bounds in the form of #citep("lr").

== The Gaussian Metropolis generator <filter>

A _seed_ is the operator before energy filtering. For a Hermitian seed $P$ decompose $P=sum_nu P_nu$, where $[H,P_nu]=nu P_nu$. The CKG jumps and the acceptance function in our convention #citep("ckg") are
#eq($ A_omega &= hat(P)(omega)= sum_nu phi(omega-nu) P_nu, quad
 phi(v)=(beta^2/(2 pi))^(1/4) exp(-beta^2 v^2/4), \
 J_omega &=sqrt(gamma(omega)) A_omega, quad
 gamma(omega) = exp(-max(beta omega + 1/2,0)). $) <jump>
The contribution of $P$ in the Heisenberg picture is
$ cal(L)_P (F)= i [B_P,F]+integral_RR (J_omega^dagger F J_omega - 1/2 {J_omega^dagger J_omega,F}) dif omega. $
With $L_0=integral J_omega^dagger J_omega dif omega$ we take the Hermitian correction
$ B_P=frac(i,2) tanh((beta "ad"_H)/4) L_0, quad "ad"_H (X)=[H,X]. $
Indeed in the energy basis this makes $rho^(1/4) (L_0/2-i B_P) rho^(-1/4)$ Hermitian. Together with the jump symmetry calculated below it gives self-adjointness in the KMS inner product. Adding a scalar to $B_P$ leaves the generator unchanged.

Set $K_P=-cal(I)_rho cal(L)_P cal(I)_rho^(-1)$, $K=sum_P K_P$. We call $K$ the parent operator. The spectral problem becomes
#eq($ lambda_"CKG" = min_(Y perp psi, norm(Y)_2=1) ⟨Y,K Y⟩. $) <rayleigh>
For a region $B$ let $K_B$ be the sum over just the three onsite seeds at each $x in B$. We write $e_B (Y)=⟨Y,K_B Y⟩$ for the local dissipation. *Only the seed labels are restricted.* The filters still use the full Hamiltonian, so in general $K_B$ acts beyond $B$.

#statement("rows")
Let $g(t)=1/(beta cosh(2 pi t/beta))$ and $A=tau_t (hat(P)(omega))$. Then
#eq($ ⟨ Y,K_P Y ⟩ = integral_(RR^2) g(t) gamma(omega) norm(A Y-Y theta(A))_2^2 dif t dif omega. $) <row>
The form is invariant under $Y mapsto Y^dagger$. The maps $exp(-t K_B)$ for $t>=0$ are completely positive, fix $psi$, and contract Hilbert–Schmidt norm. For an onsite seed or any fixed Pauli pair within range, both $K_P$ and $sqrt(K_P)$ admit norm approximations supported in the doubled radius-$r$ ball about the seed with error $C e^(-c r)$.

#pf("rows") We give the calculation to fix all factors. See also the Dirichlet identity in #citep("jj"), Lemma A.1. Set $b_(nu mu)=integral gamma(omega) phi(omega-nu) phi(omega-mu) dif omega$. The substitution $omega mapsto -omega-1/beta$ and the Fourier transform of $g$ give
$ b_(-nu,-mu)= e^(beta(nu+mu)/2) b_(nu mu), quad
 integral g(t)e^(i t u) dif t = 1/(2 cosh(beta u/4)). $
Expand the square in #er(<row>). The two mixed terms, with the minus sign suppressed, give the coefficient on $P_nu^dagger Y P_mu$
$ b_(nu mu) (e^(beta mu/2)+e^(beta nu/2))/(2 cosh(beta(mu-nu)/4)) = b_(nu mu) e^(beta(nu+mu)/4). $
This is exactly the transformed jump map. For the other two terms use
#eq($ theta(hat(P)(omega))=e^(beta omega/2+1/4) hat(P)(omega+1/beta). $) <shift>
The same change of frequency variable exchanges their integrated coefficients. They give $D Y+Y D$ for the Hermitian $D=integral g gamma A^dagger A dif t dif omega$. The resulting operator is self-adjoint, preserves adjoints and annihilates $psi$ by #er(<mirror>).

These conditions determine the drift uniquely. On conjugating the anticommutator and coherent correction by $cal(I)_rho$ the drift has the form $M Y+Y M^dagger$. The transformed jump map is self-adjoint by the coefficient symmetry just computed. Self-adjointness of the full operator therefore makes $M-M^dagger$ scalar, which drops out. The Hermitian part is determined by the equation at $psi$, since the Sylvester map $D mapsto D psi+psi D$ is invertible. This identifies #er(<row>) with the CKG form. Both $cal(I)_rho$ and its inverse are completely positive sandwiches, so the transported semigroup is completely positive, also for a restricted set of seeds. Nonnegativity and $K_B psi=0$ give contraction and stationarity.

For locality view the integrand before squaring, including the square roots of the weights, as a linear map into square-integrable matrix-valued functions. Replace $H$ by its restriction to the radius-$r$ ball in that map. Both $gamma(omega)$ and $gamma(omega) e^(beta omega+1/2)$ are at most one. By #er(<shift>) and Plancherel in $omega$, the squared norm of the difference on any unit input is bounded by
$ C integral g(t) abs(tilde(phi)(s))^2 min(1,C exp(v abs(t+s)-c r))^2 dif t dif s <= C' exp(-c' r). $
Here $tilde(phi)$ is the inverse Fourier transform. The minimum uses real-time isometry and the Lieb–Robinson estimate. Split the integral at $abs(t+s)$ equal to a small multiple of $r$ to see the last inequality. The same estimate without differences gives a uniform bound on the map. Composing it with its adjoint in the order $cal(R)^dagger cal(R)$ gives the bound for $K_P$. For its positive square root use $norm(sqrt(X)-sqrt(Y))<=sqrt(norm(X-Y))$ for positive matrices. #qed

*Finite-volume simplicity.* Vanishing of #er(<row>) implies the mirror identity at every time and frequency by continuity and strict positivity of both weights. Integrate in frequency at time zero to recover it for $P$. If this holds for all onsite Pauli matrices then $Y psi^(-1)$ commutes with the entire matrix algebra. Hence $Y$ is proportional to $psi$. At any fixed size the minimum over the compact set of layouts is strictly positive by continuity.

= An annular representation of a spin rotation <rotation>

We begin the proof of #th("spin") with a local identity for a spin probe. Rotate the spins inside a square, leaving a distant test fixed. We want to measure the curvature of the resulting expectation by inserting an operator in the empty annulus between the two tests. Repeating this procedure should make the correlation small.

Two features of the identity make repetition possible. First, the inserted operator is a signed sum of positive operators. The expectation of their *unsigned* sum is small in the presence of a positive test invariant under the rotation. Second, the error retains a support radius. An error at one probe then costs only the estimates at other probes that it actually reaches.

== Setting and statement

Use the geometry of #er(<model>). The argument of this section and the next allows arbitrary signs with $abs(J_e)<=J$. Put $rho=exp(-s H)/(op("Tr") exp(-s H))$ for $0<=s<=beta<infinity$. Write $⟨ A ⟩=op("Tr")(rho A)$. Here a ball $B_u$ is the intersection of the sample and the square of radius $u$ in maximum norm about a chosen center. Constants are uniform in the position of the center, the sample, the couplings and $s$ for fixed $beta,J,R_0$. On a torus suppose also $8r<=L$, so the entire collar used below has a common coordinate chart.

Fix a unit vector $n$. Write $G=sum_(x in B_r) (n dot sigma_x)/2$. A test $P$ may be any matrix on the union of $B_r$ and the exterior at distance at least $2r$ from the center. Define
$
  P(theta)= e^(i theta G) P e^(-i theta G),
  quad cal(R)(P)=-⟨ P''(0) ⟩.
$
Call $P$ neutral when it commutes with $G$.

#statement("ann")
For all sufficiently large integer $r$, there are positive operators $J_1',J_2',J_3'$ supported in a common collar $W$ between the two test regions, at distance at least $c r$ from each. Set
$
  D_r=J_1'-J_2'-J_3', quad T_r=J_1'+J_2'+J_3',
  quad a_(r,t)=C (1+r)^d exp(-c(r+t)).
$
The operators are independent of the test and $norm(T_r)<=C(1+r)^d$. There are linear maps $Psi_(r,t)$ with
#eq($
  cal(R)(P)&=⟨ P D_r ⟩ + sum_(t>=0) ⟨ Psi_(r,t) (P) ⟩, \
  Psi_(r,t) (P)&=sum_j L_(t j) P R_(t j), quad sum_j norm(L_(t j)) norm(R_(t j)) <= a_(r,t).
$) <signed>
Both multipliers in each term are supported on $B_(C r+t)$. For neutral positive $P=∏_j P_j$ with disjointly supported positive factors in the test regions, let $F_t$ index those whose supports avoid $B_(C r+t)$. Then
#eq($
  ⟨ P T_r ⟩ <= C/(log(2+r)) ⟨ P ⟩
     +sum_(t>=0) a_(r,t) (∏_(j ∉ F_t) norm(P_j)) ⟨ ∏_(j in F_t) P_j ⟩ .
$) <unsigned>
The sums over $t$ are over nonnegative integers. The resulting bound also applies with one factor, regardless of the size of the test.

The simplest use of #er(<signed>) is a single transverse spin. If $P=sigma_x^1 A$ with $x$ inside, $A$ outside and $n$ the third axis, then $P''(0)=-P$. Thus the left side is the original correlation. For $P=1$, #er(<unsigned>) bounds the unsigned mass by $O(frac(1,log r))$. The version with additional positive factors is what allows the argument in #sec(<probes>) to keep this gain at many centers.

== Spatial functions and the plan of the proof

#pf("ann") The Lie bracket of two perpendicular infinitesimal spin rotations produces a rotation about the third axis. This is a second-order effect. To obtain the curvature about that axis we use it twice, which explains the fourth derivative in #er(<quartic>). A family of spatial functions amplifies the desired curvature while keeping the other terms small. We specify those functions first, then justify the differentiations and finally estimate the resulting operator products.

We adapt the geometric construction in Lemma 3.2 of #citep("on") to arbitrary bounded displacements. Only a deterministic estimate on the lattice enters. For an oriented edge $e=(x,y)$ put
$
  (d f)_e=f_y-f_x, quad S(f,g)_e=(f_x g_y-g_x f_y)/2.
$
Choose a smooth real $Theta$ equal to one near the closed unit square and zero near and beyond the boundary of the square of radius two. Put $h=d(Theta((dot)/r))$ in base coordinates. There are $O(r^2)$ complex functions $f_i$, supported in a fixed compact subannulus after rescaling by $r$, with polynomially bounded coefficients. Set
$
  u_i=d f_i, quad M_(e p)=sum_i u_i (e) overline(u_i (p)), quad ℓ=log(2+r).
$
For a real edge form $tilde(h)$, supported along with $h$ in the compact middle subannulus, the estimates are
$
  sum_i S(f_i,overline(f_i)) &=-i lambda tilde(h), quad lambda >= c ℓ, \
  norm(h)_2 &<= C, quad norm(h+tilde(h))_infinity <= C/r, quad norm(h-tilde(h))_1 <= C/sqrt(r), \
  norm(M)_"HS"^2 &+ sum_(i,j) min{norm(f_i)_infinity^2 norm(u_j)_2^2, norm(f_j)_infinity^2 norm(u_i)_2^2} <= C ℓ.
$
The important comparison is between $lambda^2$, at least of order $ℓ^2$, and the final line, at most of order $ℓ$. Dividing by $lambda^2$ is what produces the gain $1/ℓ$ in #er(<unsigned>). Here $lambda$ is a spatial normalization, unrelated to the sampler gap.

We use fewer Fourier modes than in the nearest-neighbor construction. This makes one set of coefficients work simultaneously in all allowed bond directions. Put $K_r=floor(r^(1/4))$ and $q=pi/8$. For $m=1,2$ take a smooth cutoff $chi_m$ equal to one on the support of $partial_m Theta$ and supported strictly inside the annulus. With $phi_(m,±)=(chi_m ± partial_m Theta)/2$ and $k=norm(p)_infinity$ for integer frequencies $p$ satisfying $1<=k<=K_r$ and $± p_m>0$, take
$
  f_(m,±,p) (x)=k^(-3/2) phi_(m,±) (x/r) exp((i q p dot x)/r),
  quad lambda=q sum_(1<=k<=K_r, p_1>0) k^(-3) p_1 .
$
The sum defining $lambda$ runs over the frequency vectors, with $k$ determined by $p$. Keeping $p_1=k$ gives $lambda>= q sum_(k=1)^(K_r) (2k+1)/k^2>=c ℓ$, and the full sum is $O(ℓ)$. Define $tilde(h)$ by the exact identity with the sum of $S$ above. For $y=x+v$, $norm(v)_infinity<=R_0$, a mode with profile $phi$ contributes
$
  -i k^(-3) phi(x/r) phi(y/r) sin((q p dot v)/r)
$
to that sum. Linearizing the sine incurs absolute error $C r^(-3)$ per mode and hence $C r^(-5/2)$ per edge. For profile $m$ the transverse term in $p dot v$ vanishes by reflection. The two signs give opposite sums of the longitudinal term. Thus at the midpoint $z=(x+y)/(2r)$,
$
  tilde(h)_(x y)
   &= r^(-1) sum_(m=1)^2 v_m sum_(eta=±1) eta phi_(m,eta) (x/r) phi_(m,eta) (y/r) + O(r^(-5/2)) \
   &= r^(-1) v dot nabla Theta(z)+O(r^(-5/2)).
$
Here $phi(x/r) phi(y/r)=phi(z)^2+O(r^(-2))$ and $phi_(m,+)^2-phi_(m,-)^2=partial_m Theta$. Centered Taylor expansion gives the same leading term for $h$ with error $O(r^(-3))$. Counting $O(r^2)$ edges gives the claimed bounds.

A shell-$k$ mode satisfies $norm(f)_infinity <= C k^(-3/2)$ and $norm(d f)_2<=C k^(-1/2)$ by differencing the profile and the phase. There are $O(k)$ such modes. For shells $b<=k$ use the supremum bound on shell $k$ and the gradient bound on shell $b$. Their contribution to the sum of minima is at most $C k b k^(-3) b^(-1)=C k^(-2)$. Summing over both shells and both orders costs $O(ℓ)$.

For the Hilbert–Schmidt estimate, fix one of the four profile groups. Let $U$ have columns $k^(1/2) d f_p$, with $k=norm(p)_infinity$. Extend the profile by zero to the lattice torus of side $16r$. Its unnormalized Fourier matrix $F$ restricted to the chosen frequencies has $F^† F=(16r)^2 I$ by orthogonality. For displacement $v$, write $phi_0 (x)=phi(x/r)$ and $phi_1 (x)=phi((x+v)/r)$. Before restricting to the desired rows, the corresponding block of $U$ equals
$
  op("diag")(phi_1-phi_0) F op("diag")(k^(-1))
  + op("diag")(phi_1) F op("diag")((exp((i q p dot v)/r)-1)/k).
$
The first left diagonal and the second right diagonal are $O(1/r)$ in norm. Stacking the bounded number of displacement blocks gives $norm(U)<=C$. The group's contribution to $M$ is $U op("diag")(k^(-1)) U^†$, with squared Hilbert–Schmidt norm at most $C sum_(k=1)^(K_r) k k^(-2)<=C' ℓ$. The triangle inequality combines the four groups.

Restrict the potentials to the physical sample. Removing edges amounts to restricting the edge fields and taking a principal submatrix of $M$. All three estimates persist, including the identity on each remaining edge. This treats open boundaries with the same constants. On a torus all active edges lie in the chart for $r$ sufficiently large, since each has length at most $R_0$.

== The current and its localized derivatives

For a family $B$ of real skew $3 times 3$ matrices on oriented edges put
$
  K(B)=-s sum_(e=(x,y)) J_e sigma_x dot exp(B_e) sigma_y, quad
  W_P (B)=(op("Tr")(P exp K(B)))/(op("Tr") exp K(0)).
$
The normalization is fixed even for $⟨P⟩=0$. Differentiate in real directions first and extend the derivatives by complex multilinearity. Along a straight path let $K$ denote the exponent and a dot above a symbol denote differentiation along the path. For the Jordan product $A ∘ B=(A B+B A)/2$ and its left multiplication map $cal(J)_A$ one has
$
  (exp K)' = cal(J)_X (exp K), quad
  X=integral k(u) e^(i u K) dot(K) e^(-i u K) dif u,
  quad hat(k)(omega)=(2 tanh(omega/2))/omega .
$
Indeed, evaluation between eigenvectors of $K$ gives the divided difference of the exponential. The multiplier at zero is one. Since it is $integral_0^1 op("sech")^2 (t omega/2) dif t$, its real-time kernel is an integrable probability density with an exponential tail. This follows by rescaling the Fourier transform of $op("sech")^2$, proportional to $u/sinh(pi u/2)$. For the first-order identity and localization see also Capel, Moscolari, Teufel and Wessel #citep("qbp").

Use $X,Y,Z_3,K_4$ for the current and its first three path derivatives at zero, with symmetric polarization as multilinear functions of orders one to four. Their values on real directions are self-adjoint. Extract the scalar edge coefficients of each direction, using unit rotation axes. A coefficient $A$ with $p<=4$ specified edge labels obeys
$
  norm(A)<= C exp(-a Delta), quad norm(A-op("E")_u A)<= C exp(-a u),
$
where $Delta$ is the diameter of the union of its labels and $op("E")_u$ is normalized partial trace onto the $u$-neighborhood of that union, extended by the identity.

To verify the bounds, differentiate real-time evolution in the interaction picture. Relative to its value at zero parameter, the perturbed evolution is a time-ordered expansion in commutators with evolved copies of the difference of the two Hamiltonians. A derivative of order $p-1$ on the integrand therefore gives nested commutators of at most $p$ evolved local derivatives of $K$, including the innermost current seed. Each local derivative of higher order requires coincident edge labels. The ordered time simplexes have volume bounded by $(1+abs(u))^(p-1)$ at time $u$. There is a uniform bound on the number of terms per label tuple, and all local norms are bounded. For times smaller in magnitude than a small constant times a localization radius, finite-range Lieb–Robinson bounds allow each factor to be truncated to that radius with exponentially small error. For longer times the kernel tail absorbs the polynomial. Conditional expectation costs at most twice the norm approximation error. Each graph step moves at most $R_0$ in the ambient metric, giving the second bound with adjusted constants.

For large $Delta$, cutting a longest edge of a minimum spanning tree separates the labels into two nonempty groups at distance at least $Delta/(2p)$, with the factor two absorbing the edge lengths. Truncate each evolved factor to radius $Delta/(10p)$ for short times. The resulting nested commutator vanishes since the groups commute. Long times again give an exponential tail. This proves the first bound. A commutator of two such coefficients obeys the same two bounds on the union of the labels. Either one constituent already has a comparable diameter or the two sets are separated by a comparable distance, in which case their truncations commute. This reasoning also treats nested commutators.

== Retaining the support of each error

Let $W$ be a slightly enlarged collar containing every active edge of the spatial family with a buffer of width $c r$ inside $W$, leaving another such buffer between $W$ and the two test regions. Denote by $E_t$ normalized partial trace onto the $t$-neighborhood of $W$. For every coefficient just described,
$
  norm(A-E_t A)<= C exp(-c(r+t)).
$
For a core calculation replace each coefficient separately by $E_0 A$. This preserves the adjoint and its diameter estimate. Commutators of core coefficients retain the diameter estimate as well. Indeed the change from the original commutator is exponentially small in $r$ and all active diameters are $O(r)$. In all Schur sums below there are at most $C(1+u)^2$ edge labels at maximum-norm distance $u$ or less from a given label.

We write $≃$ for equality up to a sum of expectations of local maps of the form in #er(<signed>). To prove this error assertion, differentiate the exponential by Jordan multiplication, transfer each word onto $P$ by cyclicity in reverse order, and before any further commutation apply $E_t$ to every coefficient in the word. At $t=0$ all coefficients commute with $P$. The word becomes exactly $P$ times its value on the identity. The differences between successive $t$ telescope to the original word. Each difference is a sum of terms $L P R$ with at least one coefficient difference. The two multipliers are supported on $B_(C r+t)$, increasing $C$ for rounding. The summed products of norms satisfy the bound $a_(r,t)$ since every word has at most four factors and all counts and weights in the expansions are polynomial in $r$. This applies also to derivatives using any unit $ℓ^2$ edge direction in the same support, since its entries are bounded by one. Polynomially many additional sums with polynomial weights are allowed by increasing $d$.

For a positive product as in the proposition, commute $P_"far"=∏_(j in F_t) P_j$ through $L,R$ and the other factors. The positive matrix $P_"far"^(1/2) rho P_"far"^(1/2)$ has trace $⟨P_"far"⟩$. Hence
$
  abs(⟨L P R⟩)<= norm(L) norm(R) ⟨P_"far"⟩ ∏_(j ∉ F_t) norm(P_j).
$
Thus even the sum of the absolute errors obeys the remainder in #er(<unsigned>). Denote a bound of this form by $epsilon(P)$, allowing constants to increase as above.

== The two rotation identities

Use $a,b,g$ for three orthogonal infinitesimal rotation matrices with $[a,b]=g$, where $g$ generates rotation around $n$. Put
$
  R_P (u,v)=-D^2 W_P (0)[u g,v g].
$
Conjugation by the tensor product of site rotations along $g$ gives $R_P (u,d f)=0$ if $f$ vanishes in both test regions. For the macroscopic potential it gives $W_P (theta h g)=⟨P(±theta)⟩$, so $R_P (h,h)=cal(R)(P)$. The sign convention for site rotations drops out of the second derivative.

Hereafter all operator coefficients are core versions and all directions used for core estimates are supported on the active middle subannulus. Suppress the axis of a current when fixed. For a real edge direction $u$ along that axis,
$
 R_P (u,u) ≃ -⟨P(X(u)^2+Y(u,u))⟩.
$
Two-label decay gives $norm(Y(u,v))<= C norm(u)_2 norm(v)_2$ by the Schur bound. For a unit gradient $u$ whose potential vanishes in both test regions the left side is zero. For every positive product $P$ as above, with or without neutrality, we therefore have
$
  ⟨P X(u)^2⟩ <= C ⟨P⟩ + epsilon(P).
$
This uses commutation between $P$ and the core, and applies for any real axis. For a complex unit gradient the same bound holds for $X(u)^† X(u)$ and $X(u) X(u)^†$ by splitting into real and imaginary gradients and applying $(B ± i C)^† (B ± i C)<=2(B^2+C^2)$ for self-adjoint $B,C$. Always normalize the gradient before applying the estimate. For $u=h$ the bound holds when $P$ is neutral, by $cal(R)(P)=0$ and $norm(h)_2<= C$.

The fourth derivative in one direction has core expression
#eq($
  F_4=X^4+6 op("Sym")(X,X,Y)+3Y^2+4X ∘ Z_3 + K_4 - [X,[X,Y]]/4,
$) <quartic>
where $op("Sym")$ averages all permutations. Indeed, differentiating $cal(J)_X (exp K)$ three times gives the mixed words
$
  3 cal(J)_Y cal(J)_X^2 + 2 cal(J)_X cal(J)_Y cal(J)_X + cal(J)_X^2 cal(J)_Y.
$
Transferring these in reverse order and evaluating on the identity gives coefficients $7/4,5/2,7/4$ on $X^2 Y,X Y X,Y X^2$, respectively. The remaining words give the other terms directly. For directions $1,2,3,4$ use symmetric polarization to get
$
  D^4 W_P (0)[1,2,3,4] ≃ ⟨P F_4 (1,2,3,4)⟩ .
$

We now apply the fourth derivative to gradients whose individual rotations leave the test fixed. Choose the four directions
$
  1=u_i a, quad 2=overline(u_i) b, quad 3=overline(u_j) a, quad 4=u_j b .
$
Let $v_(i j)$ denote $S(f_i,f_j)$ plus or minus $d(f_i f_j)/2$. The two choices give the endpoint average of $f_i$ times $u_j$ or the negative endpoint average of $f_j$ times $u_i$. Choose the smaller bound from the geometric estimate so that $sum_(i,j) norm(v_(i j))_2^2<=C ℓ$. Then exactly
#eq($
  lambda^2 R_P (tilde(h),tilde(h)) =
    sum_(i,j) R_P (v_(i j),overline(v_(i j))) -
    sum_(i,j) D^4 W_P (0)[1,2,3,4].
$) <gauge>

To verify this, let $F$ be a small real Lie-algebra-valued vertex function vanishing in both test regions. A change of site basis gives $W_P (d F)=W_P (B)$ for
$
  B_(x y)=log(exp(F_x) exp(F_y-F_x) exp(-F_y)).
$
The linear part vanishes. The quadratic part is $[F_x,F_y]/2$, whose mixed derivative on $f a$ and $q b$ is $S(f,q)g$. The mixed $a,b,a,b$ fourth derivative vanishes because it is fixed by conjugation by both axial half-turns, whose fixed Lie subspaces meet only at zero. The chain rule leaves the Hessian pairings. The pairing $(12)(34)$ gives $-lambda^2 R_P (tilde(h),tilde(h))$ after summing over $i,j$. The pairing $(14)(23)$ has the opposite sign since $[b,a]=-g$, and $(13)(24)$ vanishes. Adding the zero-boundary gradients to the second pairing does not change the Hessian. Complex multilinearity completes the identity.

== The grouped square and the crossed terms

Equation #er(<gauge>) contains many fourth-order terms. The terms in which the two designated pairs stay separate assemble into a single positive square. Every other term links labels from different pairs, and spatial summability will make its contribution smaller. The following calculation keeps track of the commutators needed to sort the factors.

Write $X_1,Y_(1 2)$ and so on for the polarized core coefficients evaluated on the indicated directions. In the sum of the $F_4$ put directions $1,2$ in the first group and $3,4$ in the second group. In the four-current terms and terms containing only currents and internal pairs $Y_(1 2),Y_(3 4)$, move the first group to the left by adjacent transpositions of different groups. Keep every commutator as a separate term. The sorted terms sum to $B B^†$, where
$
  B=sum_i (X_1 ∘ X_2 + Y_(1 2)).
$
In fact the symmetrized four-current product assigns independent uniform orders within the two groups. Each specified second derivative times two currents occurs with total coefficient one after polarization, as does each partition into two pairs. Thus the internal products after sorting give the displayed square, since the second group is the adjoint of the first after summation.

Here is a termwise way to make the sorting check. Polarize the coefficients $6,3,4$ of the second, third and fourth terms of #er(<quartic>). A fixed block partition of the four distinct labels of sizes $2+1+1$, $2+2$ or $3+1$ then has weight one in total, with uniform order of its blocks. The respective counts of such partitions are $6,3,4$. In the terms made of singleton and internal blocks, use $V U=U V+[V,U]$ whenever a block $V$ from the second group precedes an adjacent block $U$ from the first. Continue sorting only the first term of that replacement. For instance
$
 X_3 X_1 X_4 X_2
 &= X_1 X_2 X_3 X_4 + [X_3,X_1] X_4 X_2 \
 &quad + X_1 X_3 [X_4,X_2] + X_1 [X_3,X_2] X_4 .
$
The first term has the prescribed order within each group. The three errors have a crossed commutator. In the first error move $X_4$ past the commutator to its left and in the second move $X_3$ past the commutator to its right. Each such move generates one nested commutator. This procedure handles all singleton words. For longer blocks, the first swap producing a commutator already involves at least three labels. The explicit double commutator in #er(<quartic>) remains intact throughout.

Call a coefficient linked on its labels if it has the exponential diameter bound proved above. This applies to each derivative and to commutators of linked coefficients arising from the sort. The remaining terms with a linked pair and two free currents have a crossed pair, one direction from each group. This pair is either an original crossed second derivative or a commutator from permuting two singleton currents. Move it between the free currents, retaining the additional three-label commutators. Every remaining product of two pairs consists of two crossed pairs. Commuting a current through an internal pair produces a three-label coefficient, and commuting two internal pairs produces a four-label coefficient. The polarized double commutator in $F_4$ has four linked labels.

The total remainder after subtracting $B B^†$ is Hermitian since conjugation exchanges $i,j$ and the polarization is symmetric. We bound both signs of its Hermitian part in operator order. Sum the scalar coefficients over $i,j$ first. The two directions from each group contract to entries of $M$ or their conjugates. Put $b_e=norm(M_(e,dot))_2$. Each nonzero row divided by $b_e$ is a unit gradient with zero boundary potential, since the row is $d(sum_i u_i (e) overline(f_i))$.

*One crossed pair and two currents.* With crossed labels $e,f$ fixed the free currents have the form $b_e U,b_f V$, using the normalized rows or their conjugates. Skip zero rows. If $A$ is the crossed coefficient then
$
  ± op("Re")(U A V)<= norm(A)/2 (U U^†+ V^† V)
$
by testing against vectors and applying Cauchy–Schwarz. The scalar weights $b_e b_f norm(A)$ sum to at most $C norm(M)_"HS"^2$ by exponential decay in the distance between the labels and the Schur bound.

*Three linked labels and one current.* Two labels $p,q$ lie in one group and the third label $v$ in the other. The free current uses a normalized row indexed by $v$. Apply the same operator inequality with one of $U,V$ equal to the identity, absorbing any scalar phase in $A$. The sum of weights is bounded by
$
  C sum_(p,q,v) exp(-a op("diam")(p,q,v)) abs(M_(p q)) b_v <= C' norm(M)_"HS"^2 .
$
Indeed the kernel is summable in $v$ at fixed $p,q$ and in $p,q$ at fixed $v$, so weighted Cauchy–Schwarz applies.

*Two crossed pairs or four linked labels.* Use the norm times the identity. Up to relabeling, the kernels against $abs(M_(p q) M_(v w))$ are bounded by constants times
$
  exp(-a (op("dist")(p,v)+op("dist")(q,w))) quad "or" quad exp(-a op("diam")(p,q,v,w)).
$
Both have bounded row and column sums between the two label pairs. Their cost is at most $C norm(M)_"HS"^2$.

In the remaining Hessians each $R_P (v,overline(v))$ contributes the negative squares $-X(op("Re") v)^2 - X(op("Im") v)^2$ and the term $-Y(v,overline(v))$. The latter has a scalar norm majorant, of total cost $C ℓ$ after summing. Thus dividing the fourth-order identity by $lambda^2$ gives core operators $E_1,N_0,T_1$ such that
$
  R_P (tilde(h),tilde(h)) ≃ ⟨ P(E_1-N_0) ⟩, quad
  N_0 >= 0, quad ± E_1 <= T_1.
$
Here $N_0$ is the sum of $B B^†$ and the positive Hessian squares divided by $lambda^2$. The majorant $T_1$ is a sum of the identity and ordered squares of normalized gradient currents with total nonnegative weight at most $C/ℓ$. These operators have polynomial norm since unit rows are supported on $O(r^2)$ edges. The gradient estimate yields
$
  ⟨P T_1⟩ <= C/ℓ ⟨P⟩ + epsilon(P)
$
for every positive test product.

== The macroscopic profile and the unsigned mass

Let $z=h-tilde(h)$. The geometric estimates and two-label summability give
$
  norm(X(z)) <= C norm(z)_1 <= C/sqrt(r), quad
  norm(Y(z,h+tilde(h))) <= C norm(z)_1 norm(h+tilde(h))_infinity <= C' r^(-3/2).
$
The Hessian formula changes $E_1$ to the operator
$
 E=E_1 - X(h) X(z)-X(z) X(h)+X(z)^2 - Y(z,h+tilde(h)).
$
By squaring $r^(-1/4)X(h) ± r^(1/4)X(z)$, both signs of this correction are majorized by $r^(-1/2) X(h)^2 + C r^(-1/2) I$. Add this majorant to $T_1$ to obtain $T$. We have
$
  cal(R)(P) ≃ ⟨P(E-N_0)⟩, quad ±E <= T .
$
For neutral positive products the earlier estimate on $X(h)^2$ gives $⟨P T⟩<= (C/ℓ) ⟨P⟩+epsilon(P)$. Since $cal(R)(P)=0$ for these tests, it also gives $⟨P N_0⟩<=⟨P T⟩+epsilon(P)$. All inequalities under the trace use that $P$ commutes with the entire core algebra. Finally take
$
  J_1'=(T+E)/2, quad J_2'=(T-E)/2, quad J_3'=N_0 .
$
The signed operator is $D_r=E-N_0$ and the positive sum is $T_r=T+N_0$. Both #er(<signed>) and #er(<unsigned>) now follow from the localized remainder bounds. This construction uses operator order in the two inequalities $±E<=T$ and avoids any requirement that the noncommuting absolute value of $E$ be majorized by $T$. #qed

= Many separated spin insertions <probes>

A long loop will supply many places to insert a spin, but we will have to sum over their possible positions. A fixed power of the separation saved per probe may be lost in that sum. We therefore apply #th("ann") on order $log N$ annuli at each center, where $N$ is the separation. The gain per center will beat every fixed power of $N$. In this section and the next, $N$ denotes a separation scale, local to the proof of the loop bound.

Use the clipped balls $B(x,r)$ of #sec(<rotation>). Let $tau_z (A)=e^(i z H) A e^(-i z H)$ and let $⟨ dot.op ⟩_s$ denote the Gibbs expectation at inverse temperature $s in [0,beta]$. A probe has frequency one about an axis if $[G,[G,A]]=A$ for the generator $G$ of simultaneous spin rotations about that axis. Here the generator uses spin $sigma/2$. In particular the second derivative of the rotated probe at zero is $-A$. The probes need not be self-adjoint.

#statement("multi")
Fix a support radius $r_0$, a norm bound $M$ and a density bound $D$. Let $x_1,dots,x_k$ be centers separated by at least $N$, with at most $D(1+t/N)$ centers in any ball of radius $t>=0$. Let $A_j$ be frequency-one probes of norms at most $M$ supported in $B(x_j,r_0)$. Their axes may differ. For all sufficiently large $N$, uniformly in the number of probes, volume, permitted couplings and $s$,
#eq($
  abs(⟨ tau_(i u_1) (A_1) dots tau_(i u_k) (A_k) ⟩_s)
  <= exp(-c k log N log log N), quad
  0<=u_1<=dots<=u_k<=s .
$) <many>
The same bound holds for any relabeling with its times so ordered. Constants may depend on the fixed bounds and $beta,J,R_0$.

#pf("multi") We first normalize the probe norms to at most one. The resulting factor $M^k$ can be absorbed by decreasing $c$ and raising the threshold on $N$.

== Several annuli about one center

Suppress the subscript $s$. Put $h=ceil(sqrt(N))$, $K_j=B(x_j,N/8)$. About each center use the $m$ annuli with inner radii
$
  r=h,4h,16h,dots, quad 2r<=N/10 .
$
Thus $m$ is comparable to $log N$. The annuli at a given center are disjoint, and all lie in $K_j$. The sets $K_j$ are pairwise disjoint. For each annulus use the signed operator $D_r$ and positive majorant $T_r$ of #th("ann"), for the chosen axis at $j$. Define
$
  cal(D)_j=product_r D_r, quad cal(T)_j=product_r T_r, quad
  W=exp(C log^2 N), quad p=(C/(log h))^m.
$
The bound $W$ holds for the norm of any partial product of these operators with at most one per annulus, since the individual bounds are polynomial in $r$. Choose $C$ large enough throughout, and then $N$ so large that $p<1/4$. We have $T_r ± D_r>=0$. Expanding $D_r$ into the difference of $(T_r+D_r)/2$ and $(T_r-D_r)/2$ writes $cal(D)_j$ as a signed sum of positive terms whose unsigned sum is $cal(T)_j$. Only products on disjoint annuli occur.

For a frequency-one probe $B_j$ supported in $B(x_j,h/3)$ and any operator $Q$ outside $K_j$, successive signed identities give
$
  ⟨ B_j Q ⟩
  = ⟨ B_j Q cal(D)_j ⟩
  + sum_(t>=0) ⟨ Phi_(j,t) (B_j Q) ⟩ .
$
Here $t$ is an integer and $Phi_(j,t)$ is a sum of maps $P ↦ L P R$ with both multipliers supported in $U_(j,t)=B(x_j,C_0 N+t)$ and
$
  sum norm(L) norm(R) <= w_t, quad
  w_t=exp(C_1 log^2 N - c_1 (h+t)).
$
Indeed, insert the signed factors from the outermost annulus inward, continuing only on the term with all previous signed factors retained. On this term the next inner rotation acts on $B_j$ alone, so its negative second derivative is the input operator itself. If the error map $Psi_(r,t)$ occurs, absorb the already inserted exterior factors into its right multiplier. Their cost is at most $W$. The sum over $m$ possible first errors and polynomial prefactors are absorbed into $C_1$. Choose $C_0$ large enough that $U_(j,t)$ contains $K_j$ and all the indicated error supports.

For a product $Q=product_l Q_l$ of disjoint positive factors outside $K_j$, we also have
$
  ⟨ Q cal(T)_j ⟩ <= p ⟨ Q ⟩
   + sum_(t>=0) w_t
      (product_(l in cal(N)_t) norm(Q_l))
      ⟨ product_(l ∉ cal(N)_t) Q_l ⟩ ,
$
where $cal(N)_t$ includes every factor meeting $U_(j,t)$. To prove this inequality, remove the positive factors from the innermost annulus outward. At each step the remaining factors are exterior and hence neutral for the current inner rotation. Each ordinary step gains at most $C/(log h)$. At the first error bound the remaining factors of this center by $W$ in total. Enlarging the set of affected factors is legitimate since commuting positive factors can be replaced by their norms times the identity in an upper bound. The same $w_t$ works after increasing its constants.

== Controlling errors that reach other centers

The positive estimate closes an induction on the number of centers. It bounds products of the unsigned sums, even though these products can have large operator norm. A second induction inserts the signed operators one center at a time. Both arguments charge the norm loss only to centers reached by the same error term. This explains the linear density hypothesis in #th("multi").

Let $d_t=ceil(C_D (1+t/N))$ bound the number of $K_l$ meeting $U_(j,t)$, including $K_j$. This follows by increasing the ball radius by $N/8$ in the density hypothesis. Put $b=2p$. For sufficiently large $N$,
$
  epsilon_N = sum_(t>=0) w_t (W/b)^(d_t) <= 1/2.
$
In fact $log(W/b)<=C log^2 N$, so the logarithm of each summand is at most $-c_1 h+C' log^2 N-(c_1-C' (log^2 N)/N)t$. The error sum tends to zero. A planar packing estimate of order $(1+t/N)^2$ would allow a quadratic loss in the exponent. The exponential tail in $t$ could no longer absorb it.

For any subset $I$ of $n$ centers, induction on $n$ gives
$
  ⟨ product_(j in I) cal(T)_j ⟩ <= b^n .
$
For $n=0$ this is equality. At $j in I$ apply the preceding positive estimate with the other $n-1$ factors. Its ordinary term costs $p b^(n-1)$. In the error term remove all centers in $I$ whose balls $K_l$ meet $U_(j,t)$. Their number $a$ lies between one and $d_t$. Bound the removed factors by $W^a$ and apply induction to the rest. After division by $b^n$ the sum of the bounds is at most $p/b+epsilon_N<=1$.

Now let $S ⊆ I$ be the centers at which the signed factors have already been inserted. Put $u=n-abs(S)$. For $norm(B_j)<=1$ and an arbitrary operator $E$ supported outside $union_(j in I) K_j$, we claim
$
  abs(⟨ E (product_(j in I) B_j) (product_(j in S) cal(D)_j) ⟩)
  <= norm(E) b^n 2^u .
$
For $u=0$ expand the signed product into positive terms. Every such term $P$ commutes with $F=E product_(j in I) B_j$. Thus
$abs(⟨ F P ⟩)=abs(⟨ P^(1/2) F P^(1/2) ⟩)<=norm(E) ⟨ P ⟩$.
Summing these bounds gives the first induction times $norm(E)$.

For $u>0$ choose $j in I ∖ S$. Apply the signed identity there. Its first term has $u-1$ unprocessed centers and costs at most half the claimed bound by induction on $u$. In a term from $Phi_(j,t)$ remove the same $a$ centers as in the positive induction. Commute only the surviving factors past the multipliers $L,R$. The removed factors and $E$, in their original order between $L$ and $R$, form a new exterior operator together with the multipliers. Its norm is at most $norm(L) norm(R) norm(E) W^a$. It is supported in the union of the old exterior support, $U_(j,t)$ and the removed balls. This union misses every surviving ball, even if the new error overlaps earlier errors. The surviving product has $n-a$ centers and at most $u-1$ still unprocessed, since $j$ was removed. Applying induction and summing the multiplier bounds costs at most $epsilon_N$ times the claimed bound. This proves the claim. In particular the equal-time product costs at most $(2b)^k$.

== Time evolution and the imaginary-time simplex

For each real $v_j$, approximate $e^(-v_j^2) tau_(v_j) (A_j)$ by normalized partial trace onto $B(x_j,floor(h/3))$, tensored with the identity on the complement. This gives a probe $B_j$ of norm at most one. The operation is equivariant for spin rotations, as is the dynamics, so $B_j$ still satisfies the frequency-one condition. Telescope the approximations to radii $floor(h/3)+t$ for integers $t>=1$. Each difference is supported in $U_(j,t)$ and has norm at most $C exp(-c(h+t))<=w_t$, with constants adjusted if needed. Indeed the finite-range Lieb–Robinson estimate before damping has the extra factor $exp(C abs(v_j))$, absorbed by the Gaussian. The original supports have uniformly bounded radius. All distances in this estimate use the fixed bound $R_0$ on the spatial extent of a graph step.

Expand the damped real-time product in its given order. For a selection of tail terms at centers $j$ with labels $t_j$, remove every center whose ball meets any selected $U_(j,t_j)$. At most $sum_j d_(t_j)$ centers are removed. All remaining factors commute with the product of removed factors in its original order. The latter is an exterior operator of norm at most $product_j w_(t_j)$. Sums and products over $j$ here range only over the selected tails. The signed induction with no previously inserted factors bounds this term by $(2b)^k product_j (w_(t_j) (2b)^(-d_(t_j)))$. Summing all choices independently, including the empty choice, gives
$
  abs(⟨ product_(j=1)^k e^(-v_j^2) tau_(v_j) (A_j) ⟩)
  <= (2b (1 + sum_(t>=1) w_t (2b)^(-d_t)))^k
  <= (2b(1+epsilon_N))^k .
$
The same argument works in any order. The choices and norm bounds are uniform in the real times.

For $z in CC^k$ consider the entire function
$
  f(z)=exp(-sum_j z_j^2) ⟨ tau_(z_1) (A_1) dots tau_(z_k) (A_k) ⟩ .
$
It is bounded for fixed finite volume on the tube with imaginary parts $0<=u_1<=dots<=u_k<=s$. At each vertex of this simplex a suffix of the factors has imaginary part $s$ and the other factors have imaginary part zero. The suffix is conjugated by $e^(-s H)$, so cyclicity of the Gibbs trace moves it to the front at real times. The modulus of the Gaussian brings an extra factor at most $exp(k beta^2)$. Hence the real-time bound multiplied by this factor holds on every vertex fiber.

For two imaginary vectors $u,u'$ in the simplex, apply the three-lines theorem to $w ↦ f(v+i u+i w(u'-u))$ on $0<="Re" w<=1$, for arbitrary real $v$. On each boundary line the varying imaginary part of $w$ changes only the real vector. Taking suprema in $v$ shows that the supremum along the segment is bounded by the larger endpoint supremum. Iterating proves the vertex bound on the full simplex. At $z=i u$ the damping factor is at least one. Finally $m$ is of order $log N$, so $p$ decays at least as fast as $exp(-c log N log log N)$. This absorbs all fixed factors per center and proves #er(<many>). #qed

= From spin insertions to exponential decay of loop connections <looplaw>

To turn #er(<many>) into exponential decay in distance we mark one long loop at many of its vertices. A vertex can join two strands on the same side of the vertex or let them cross. Both types permit a positive expansion for the exchange signs in #er(<model>).

#statement("spin")
Let $0<=s<=beta$ be the inverse temperature and $bb(P)_s$ the loop law below for #er(<model>). Uniformly over these choices,
#eq($ bb(P)_s ( "some loop visits both" x "and" y ) ≤ C exp(-c d(x,y)). $) <longloop>
The event allows visits at any times, including different ones. In particular the absolute two-point function of a Pauli component is bounded by the same expression at any two given imaginary times.

#pf("spin") The geometric issue is to find linearly many well-separated insertions on one loop while keeping the number of possible choices sufficiently small.

== Two bond vertices and one orientation

In physical coordinates set $S_x^j=epsilon_x sigma_x^j$ for $j=1,2,3$. On every allowed edge, even one of zero strength, put
#eq($ B_e=1/2 (I+sum_(j=1)^3 S_x^j S_y^j), quad
 -H=sum_e a_e (2 B_e-I). $) <vertices>
Write $P_(x y)$ for the transposition of the two spins. The identity $P_(x y)=(I+bold(sigma)_x dot bold(sigma)_y)/2$ gives two cases. At equal labels $B_e=P_(x y)$ is a swap. At opposite labels $B_e=I-P_(x y)$ is twice the singlet projector.

Rotate the negative sites through $pi$ about the second axis. At opposite labels $B_e$ becomes the outer product of $|00⟩+|11⟩$ with itself. Its matrix entries identify the two bottom bits with one another and the two top bits with one another. This is the _double bar_ of the loop representation #citep("loops"). At equal labels the same rotation acts on both spins, leaving their swap unchanged. Its entries identify each incoming bit with the other outgoing bit. This is a _crossing_. All these entries are nonnegative. The swap has a negative eigenvalue, a distinction that will matter when inserting additional interactions.

#let strand-panel(kind) = block(width:126pt,height:91pt,{
  let seg(a,b,c,d,pen) = place(top+left,line(start:(a*1pt,b*1pt),end:(c*1pt,d*1pt),stroke:pen))
  let wire(a,b,c,d,col)=seg(a,b,c,d,1.45pt+col)
  let arrow(x,y,up,col) = {
    let s = if up {1} else {-1}
    wire(x - 2.4,y+s*2.7,x,y,col)
    wire(x + 2.4,y+s*2.7,x,y,col)
  }
  let tag(x,y,body) = place(top+left,dx:(x - 10)*1pt,dy:y*1pt,box(width:20pt,align(center,body)))
  for x in (40,86) {
    let col = if x==86 and kind==2 {copper} else {blue}
    let up = x==40 or kind!=2
    tag(x,0,if up {[$+$]} else {[$-$]})
    wire(x,14,x,26,col)
    wire(x,54,x,66,col)
    arrow(x,19,up,col)
    arrow(x,61,up,col)
  }
  if kind==0 {
    for x in (40,86) {wire(x,26,x,54,blue)}
  } else if kind==1 {
    wire(40,26,86,54,blue)
    seg(86,26,40,54,4.9pt+white)
    wire(86,26,40,54,blue)
  } else {
    wire(40,26,40,31,blue)
    wire(40,31,63,31,blue)
    wire(86,26,86,31,copper)
    wire(63,31,86,31,copper)
    wire(40,49,40,54,blue)
    wire(40,49,63,49,blue)
    wire(86,49,86,54,copper)
    wire(63,49,86,49,copper)
  }
  place(top+left,dy:72pt,box(width:126pt,align(center,([Identity],[Crossing · $J_e<0$],[Double bar · $J_e>0$]).at(kind))))
})
#figure(grid(columns:(126pt,126pt,126pt),gutter:12pt,strand-panel(0),strand-panel(1),strand-panel(2)),
 caption:[The two possible exchange vertices beside an identity strand pair. Time increases upward. Plus and minus are site labels, and arrows follow loop orientation. At a crossing the two lines pass through without joining. Reversing both site labels reverses every arrow.]) <strandfig>

To expand the trace, drop the scalar in #er(<vertices>) and use the ordered exponential series. Each occurrence of $B_e$ at time $v$ carries measure $2 a_e dif v$. Identify times zero and $s$ at each site. The pairings at all occurrences close into loops. The trace gives two choices of a bit per loop. Equivalently, weight independent Poisson processes of rates $2 a_e$ by two to the number of loops and normalize. This defines $bb(P)_s$. Conditional on a diagram, the loop colors are independent fair bits. For $s=0$ the claim is immediate.

Orient time forward at positive labels and backward at negative labels, as in @strandfig. A double bar changes both the time direction and the label, and a crossing preserves both. Every strand thus has a consistent orientation. In the rotated basis $S_x^j$ is $sigma^j$ at a positive label and $(sigma^j)^top$ at a negative one. Following a loop against time transposes a mark once more. Consequently for arbitrary marks each loop contributes half the trace of the ordered product of its ordinary Pauli matrices, by summing over its bit indices. This also describes coincident marks with a prescribed order. A single mark gives zero and every such normalized trace has modulus at most one.

For the common third axis each mark simply reads the sign of its loop. The conditional color average is the indicator that each loop carries an even number of marks, counting zero as even. Two marks give precisely the indicator of a common loop. Returning to physical Pauli matrices introduces the factor $epsilon_x epsilon_y$ in the two-point function. Spin symmetry gives the result for each axis.

== Marking an occurrence

Choose $k ≥ 2$ distinct edges and specify one endpoint and one temporal side of the vertex on each. Sum the sign products over all choices of one occurrence per edge. Marking a particular occurrence replaces $B_e$ by
$ A = (epsilon_x sigma_x^z) B_e quad "or" quad A = B_e (epsilon_x sigma_x^z). $
These matrices have norm at most two. The bond operator commutes with the total spin on its endpoints. Since $sigma_x^z$ has frequency one under rotations about the second axis, so does $A$. The double commutator with the rotation generator gives $A$ itself.

In the ordered series, fixing the marked times leaves all remaining vertices to exponentiate on the intervening intervals. Thus the expectation of the occurrence sum is an integral over $[0,s]^k$ with measure $product_i 2a_(e_i) dif v_i$. At distinct times sorted as $v_1 < dots < v_k$, relabel the marked operators in this order. The integrand is
$ frac("Tr" (e^(-(s-v_k)H) A_k e^(-(v_k-v_(k-1))H) dots A_1 e^(-v_1 H)), "Tr" e^(-s H)). $
The exponential series with finitely many marks is absolutely convergent in finite volume. By cyclicity this expression equals the thermal expectation of the reversed list of operators evolved to ordered imaginary times $i(s-v_k), dots, i(s-v_1)$, with $tau_z (A)=e^(i z H) A e^(-i z H)$. All ordering regions partition the one cube up to a null set. Consequently a uniform bound $b$ on the integrand gives an upper bound $(2 beta J)^k b$ on the absolute value of the integrated sum. No factorial remains.

== Bounded jumps and a plane chart

Put $R=d(x,y)$ and $t=floor(R/3)$. Follow a loop from a visit to $x$ to one to $y$. At each crossing or double bar it moves from one site to the other endpoint. For geometry alone subdivide each such step into unit coordinate steps in the ambient lattice, using shortest coordinate differences, taking horizontal steps first. The extra points require no physical spins. On a torus lift the resulting walk to the plane starting at a chosen representative of $x$. Its endpoint has maximum-coordinate distance at least $R$ from the start. Keep the walk to its first visit to distance $t$. All bonds meeting this segment stay within the radius-$(t+R_0)$ chart. For large $R$ the distance between points of this chart is their planar distance, since $L>=2R$.

== A sparse family of marks

Fix a large even integer $N$. For sufficiently large $R$, take $d=2^q N$ in $[t/4,t/2]$ with $q$ a nonnegative integer. Stop the projected segment when its running maximum coordinate span first reaches $d$. Each span increases by at most one per step. The bounding rectangle fits inside an integer square of side $d$ measured as a coordinate span. Along an axis attaining $d$, a subpath joins opposite faces. The initial square, orientation and direction have at most $C t^2$ choices.

For a square of side $l>N$ with such a subpath, bisect across the traversed axis. In the first closed half take the segment up to the first arrival at the middle face. In the other half take the segment from the last departure from the middle face to the terminal face. Each segment crosses its half-slab. Stop each when its own running maximum coordinate span first reaches $l/2$. Its bounding rectangle extends to a square of side $l/2$ inside the half-slab. Along an axis realizing that span, retain a subpath between opposite faces of the child square. This permits projected stationary steps. The child squares have disjoint interiors, even if the path recrosses the middle face many times. The squares and the artificial unit steps are allowed outside the sample. Only the original bonded endpoints will be used for the marks.

#let tree-panel(level) = block(width:138pt,height:120pt,{
  set text(size:9.25pt)
  let offset=21pt
  let square-at(x,y,side,color,pen)=place(top+left,dx:offset+x*1pt,dy:y*1pt,
    rect(width:side*1pt,height:side*1pt,stroke:pen,fill:color))
  let seg(p,q,pen) = place(top+left,dx:offset,
    line(start:(p.at(0)*1pt,p.at(1)*1pt),end:(q.at(0)*1pt,q.at(1)*1pt),stroke:pen))
  square-at(0,0,96,white,0.55pt+muted)
  if level==0 {
    seg((48,0),(48,96),(paint:muted,thickness:0.7pt,dash:"dashed"))
  } else {
    for (x,y) in ((0,5),(48,32)) {square-at(x,y,48,if level==1 {tint} else {white},0.65pt+muted)}
    if level==2 {
      for (x,y) in ((0,9),(24,22),(48,40),(72,51)) {square-at(x,y,24,tint,0.65pt+blue)}
    }
  }
  let points=((0,18),(7,18),(7,12),(14,12),(14,28),(24,28),(29,28),(29,39),(43,39),(43,33),(48,33),(55,33),(55,48),(42,48),(42,60),(48,60),(51,60),(51,45),(60,45),(60,54),(72,54),(77,54),(77,70),(90,70),(90,63),(96,63))
  for i in range(points.len()-1) {
    let middle= i >= 10 and i < 15
    seg(points.at(i),points.at(i+1),if middle {(paint:copper,thickness:1pt,dash:"dashed")} else {1.25pt+blue})
  }
  for y in (33,60) {place(top+left,dx:offset+46pt,dy:(y - 2)*1pt,circle(radius:2pt,fill:copper))}
  place(top+left,dy:105pt,box(width:138pt,align(center,([One crossing of span $d$],[Two squares of side $d/2$],[Four squares of side $d/4$]).at(level))))
})
#figure(grid(columns:(138pt,138pt,138pt),gutter:10pt,tree-panel(0),tree-panel(1),tree-panel(2)),
 caption:[Selecting subpaths of a projected loop. The dots are the first and last visits to the bisector. Discarding the intervening dashed segment leaves one crossing in each half. The shaded squares need only contain the retained crossings. Their disjoint interiors let us count possible positions without counting the walks inside them.]) <treefig>

Iterate the construction of @treefig to side $N$. There are $d/N$ leaves. A projected ball of radius $v$ meets at most $C(1+v/N)$ leaves. For $N ≤ v ≤ d$ choose the generation whose side lies in $[v,2v]$. A bounded number of these squares meet the ball by area packing, and each has at most $2v/N$ descendants at the last generation. For smaller $v$ use leaf packing and for larger $v$ use the total leaf count.

In a fixed lexicographic order keep leaves greedily subject to center separation at least $4N$. The packing bound guarantees a fixed positive fraction. Discard one if necessary to make the count $k$ even. Then $k ≥ c_0 d/N$ for all large $R$. In each retained subpath choose a unit step, then mark the actual vertex occurrence responsible for that step, on a leg of the loop. Each endpoint of its bond is within $R_0$ of the leaf. Take $N>=10R_0$. The enlarged retained leaves are disjoint, the marked bonds are distinct and their selected endpoints have separation at least $N$. Any ball of radius $v$ contains at most $C(1+v/N)$ selected endpoints by the packing estimate with radius increased by $R_0$. For a ball centered outside the chart use one of the counted points as center and double the radius.

== Summing over choices

For each parent of side $2^j N$ the children have fixed placements along the bisected coordinate. They admit at most $(C 2^j N)^2$ choices of transverse placements, axes and directions. There are $(d/N) 2^(-j)$ such parents. Summing the logarithms over $j≥1$ bounds the number of trees by
$ C t^2 exp(C(d/N) log(C N)). $
Greedy retention is determined by the tree. Each retained leaf offers at most $C N^2$ edge and leg choices in its $R_0$-enlargement. This counts a whole bond once per leg, independently of the number of unit steps used to represent it. The intermediate walk is never counted.

For a fixed diagram, the conditional color average is nonnegative for every tuple of marked occurrences. If the crossing occurs, one tuple just constructed has all $k$ marks on the same loop. Its conditional average is one since $k$ is even. The sum over all trees, edge and leg choices and occurrences therefore dominates the crossing indicator.

For each edge and leg choice, the separated insertions satisfy the assumptions of #th("multi") at every ordered set of imaginary times. The absolute value of the integrand is at most
$ C^k exp(-a k log N log log N). $
Apply the occurrence integral and sum over the geometric choices. Since $k≥c_0 d/N$, increasing constants gives an upper bound
$ C t^2 sup_(k ≥ c_0 d/N) ((C N)^C exp(-a log N log log N))^k. $
Choose $N$ once so the base of this power is below $1/2$. Now $d$ is bounded below by a fixed positive multiple of $R$, so this estimate is at most $C' exp(-c'R)$. Increasing the prefactor handles the remaining bounded distances. This proves #er(<longloop>). #qed

= From Lee–Yang stability to a quantum measurement bound <lee>

The loop estimate controls a pair of spins. When we change a bond we will have to test the change against a joint quantum measurement of arbitrarily many distant spins, possibly on both copies of the lattice. This section gives the passage between these statements. All the arguments through #th("detector") work on a general collection of qubits, with no metric.

== Half planes and contraction of tensors

Index tensor entries by subsets of the legs, using a one for membership. For signs $s_i in {1,-1}$ call a real tensor $v$ stable with these signs if
#eq($ p_v (z) = sum_S v_S product_(i in S) z_i != 0 quad "when" quad s_i Im z_i > 0 " for every " i. $) <halfplanes>
Equivalently $p_v ((s_i z_i)_i)$ is real stable in the ordinary upper half planes. This is a half-plane version of the Lee–Yang property. The elementary closure rules we need are recorded here to make the boundary cases explicit. See also the tensor formulation of Lee–Yang theory in #citep("ly").

A contraction on one leg by a real vector preserves stability on the remaining legs or gives zero. Indeed it specializes a variable to a real point or takes its leading coefficient. Both follow by a limit from the open half plane and Hurwitz's theorem. The zero alternative means identically zero throughout. A real change of basis by a two by two orthogonal matrix of determinant one preserves the half plane by a fractional linear change of variable. Complex conjugation of the arguments reverses all signs simultaneously because the coefficients are real.

A contraction of two legs of opposite signs against $⟨00|+⟨11|$ also preserves stability or gives zero. Write the polynomial in these variables as $A+B z+C w+D z w$. Substitute
$ z=i (1-u)/(1+u), quad w=-i (1-v)/(1+v) $
and multiply by $(1+u)(1+v)$. The result $A'+B' u+C'v+D' u v$ is nonzero in the two open disks for every admissible setting of the remaining variables. On the diagonal $u=v$, the product of the two roots has modulus at least one when the degree is two. Hence $abs(D')<=abs(A')$ and $A'!=0$. Thus $A'+t D'$ is nonzero for $0<=t<1$. At $t=1$ it equals $2(A+D)$, which proves the assertion by another application of Hurwitz. The several-variable form used here follows by restricting to complex lines through a putative zero.

#statement("stable")
For any interaction graph with $J_e=-a_e epsilon_x epsilon_y$, $a_e>=0$, the normalized vector $psi=op("vec") sqrt(rho)$ is stable for
$ s_(x,"phys")=epsilon_x, quad s_(x,"ref")=-epsilon_x . $
This holds also at zero inverse temperature. The basis is the original computational basis.

#pf("stable") Consider a single gate $e^(-u J_e bold(sigma)_x dot bold(sigma)_y)$, $u>=0$. Give output legs signs $epsilon_x,epsilon_y$ and input legs the reversed signs. We can take $epsilon_x=+1$ by complex conjugation.

*Opposite labels.* Up to a positive factor it is $I+t (|01⟩-|10⟩)(⟨01|-⟨10|)$, $t=(e^(4 u J_e)-1)/2>=0$. Its polynomial with signs $(+,-,-,+)$ on the two output and two input indices is
$ (1+z_1 z_3)(1+z_2 z_4)+t (z_1-z_2)(z_3-z_4). $
Write $z_3=-1/d$, $z_4=-1/b$, $z_1=a$, $z_2=c$. Now $a,b$ lie above the real line and $c,d$ below. Multiplication by $-b d$ gives
$ (a-d)(b-c) + t (a-c)(b-d). $
For $c!=d$ the function $w(z)=(z-d)/(z-c)$ maps the upper half plane to a disk whose closure avoids zero. In fact its pole and its zero are strictly below the line. The disk is contained in a half plane through the origin, so $w(a)/w(b)$ cannot be negative real. If $c=d$ the ratio is one. This proves stability in the first case.

*Equal labels.* Up to a positive factor the gate is $I+v P_(x y)$ for $v=tanh(2u a_e)>=0$, since $P_(x y)^2=I$. Its polynomial has signs $(+,+,-,-)$ and is
$
 (1+z_1 z_3)(1+z_2 z_4)+v (1+z_1 z_4)(1+z_2 z_3).
$
Take $c=-1/z_3,d=-1/z_4$. Both lie strictly below the line. The ratio of the first product to the second unweighted product is $w(z_1)/w(z_2)$ with $w(z)=(z-c)/(z-d)$. The same disk argument gives nonvanishing, also when $v=0$.

Tensor products multiply polynomials. Matrix multiplication joins opposite signs by the contractions above. A finite Trotter product is invertible, excluding the zero alternative at any stage of its contraction. Its limit $e^(-beta H/2)$ is nonzero, so Hurwitz gives the claim after normalization. #qed

== A two-spin inequality after conditioning

Any branch of a sequence of real one-qubit projective measurements on a stable pure vector leaves a stable real pure vector on the unmeasured legs, provided the branch has positive probability. Bases may depend on earlier outcomes. Taking the reduced density matrix on a subset gives a stable tensor with the original signs on the ket indices and opposite signs on the bra indices. To see this, take two copies, reverse the signs of the second and contract all the traced pairs. A normalized density matrix is nonzero.

Below $X,Y,Z$ denote Pauli matrices in this section. Write $op("cov")(A,B)=⟨A B⟩-⟨A⟩⟨B⟩$. On distinct unmeasured legs define
#eq($ g_(i j)=s_i s_j ⟨Y_i Y_j⟩ . $) <transverse>
Expectations refer to the current state. In particular, the average of this quantity over any intermediate measurements on other legs is its original value. This follows from completeness at every step.

#statement("rayleighpair")
For any two unit real spin directions $P,Q$ in the $X,Z$ plane, in every such branch,
#eq($ abs(op("cov")(P_i,Q_j)) <= g_(i j) . $) <rayleighpair>
In particular the right side stays nonnegative after arbitrary real conditioning.

#pf("rayleighpair") Real rotations leave $Y$ invariant, so it suffices to use $P=Q=X$. Write the two-spin reduced state as a real symmetric matrix $R$. Put $s=s_i s_j$ and
$ a=R_(00,00), quad b=R_(10,00), quad c=R_(01,00), quad
 d=R_(10,01), quad e=R_(11,00). $
For a real stable bivariate polynomial $a+b z+c w+e z w$ with upper half planes, $b c-a e>=0$. Indeed, the root $w=-(a+b z)/(c+e z)$ must have nonpositive imaginary part. Degenerate cases follow directly. Specializing the other two variables to zero, use first the pair of ket variables, then the first ket and second bra. Their sign products are $s$ and $-s$, respectively. This gives
$ s(b c-a e)>=0, quad s(a d-b c)>=0 . $
For each corner $u v in {0,1}^2$ repeat this argument with that corner as the origin. A bit interchange reverses the corresponding half plane under $z mapsto 1/z$ on ket and bra. Thus $s$ and the difference $d-e$ both change sign at an odd corner. Since at least one diagonal entry is positive, $s(d-e)>=0$.

More explicitly set $p_(u v)=R_(u v,u v)$, $b_v=R_(0v,1v)$, $c_u=R_(u 0,u 1)$. At every corner $b_v c_u$ lies between $p_(u v) d$ and $p_(u v) e$. Sum over all four corners to obtain
$ abs((b_0+b_1)(c_0+c_1)-(d+e)/2) <= abs(d-e)/2 . $
The single-spin means are $2(b_0+b_1)$ and $2(c_0+c_1)$, while $⟨X_i X_j⟩=2(d+e)$ and $⟨Y_i Y_j⟩=2(d-e)$. This proves #er(<rayleighpair>). #qed

*The cycle rule is exact for stability along the temperature path.* Fix a finite interaction graph and its real couplings. Suppose the purification is stable for some choice of half-plane signs at each of a sequence of positive inverse temperatures $s$ decreasing to zero. The signs may even vary with $s$. At any site the physical and reference signs must be opposite, since the expectation of their two second components is $-tr(sqrt(rho_s) Y_x sqrt(rho_s) Y_x)<0$. Here $Y_x$ is a Pauli matrix and strict positivity inside the negative sign follows by squaring the Hermitian sandwich by $rho_s^(1/4)$. For distinct physical sites,
$ tr(rho_s Y_x Y_y)=-s J_(x y)+O(s^2) $
by expansion in the orthogonal Pauli basis. On every nonzero bond the sign is eventually that of $-J_(x y)$, simultaneously for this finite graph. By #th("rayleighpair"), the physical signs at any such $s$ supply the labels of #er(<model>). Conversely #th("stable") gives stability along the whole path from those labels. This characterizes the sign condition needed for this use of the half-plane method. It makes no assertion about mixing when the condition fails.

== Preserving a mean while removing the intervening qubits

#statement("detector")
Let $S,E$ be disjoint sets of legs in a stable normalized real pure state. Measure one real spin direction on each leg in $S$, and let $F$ be any function of these outcomes bounded by one in modulus, viewed as a diagonal observable in those bases. For every operator $G$ on $E$ with $norm(G)<=1$,
#eq($ abs(op("cov")(F,G)) <= sum_(x in S) sum_(j in E) g_(x j) . $) <detector>
There is no restriction on the matrix entries of $G$ or on how many legs it can measure jointly. For any size of $S$, #er(<detector>) holds also for every Hermitian contraction $F$ on the whole of $S$, including operators with complex entries. The constant one is optimal, as the Bell pair with opposite signs and the two third components show. Write $g(S,E)$ for the sum on the right. If $S,E$ together contain all legs, the joint density $omega$ also satisfies
#eq($ norm(omega-omega_S ⊗ omega_E)_1<=2 g(S,E) . $) <purejoint>

#pf("detector") We use measurements that preserve a conditional mean, related to the argument for localizable entanglement in #citep("locent"). First take $S={x}$ and a Hermitian contraction $A$ there. On the legs outside $x$ and $E$ measure one spin at a time. At each step choose the direction $P$ at the next leg $k$ perpendicular in the real plane to the current vector
$ (op("cov")(A,X_k), op("cov")(A,Z_k)) . $
The two entries are real because the factors commute. If the vector vanishes any real direction works. For any observable $T$ on the other legs the exact binary update for outcome $a=plus.minus 1$ of probability $p_a>0$ is
#eq($ p_a (⟨T⟩_a-⟨T⟩)=a/2 op("cov")(T,P_k). $) <update>
A zero-probability outcome contributes zero on both sides. Thus every branch retains precisely the original mean of $A$. By completeness the original covariance with $G$ is the average of the final branch covariances. Each branch now has a pure real state on $x E$.

*A second adaptive experiment.* Fix one of these branches, with one-spin marginal $r$. If it is a product the covariance vanishes. Otherwise take a real orthonormal eigenbasis of $r$ of determinant one. In that basis let $Z'$ be the diagonal spin and $X'$ the real off-diagonal spin. Write $p,q$ for the diagonal entries of $r$, so $p+q=1$. Imagine measuring all the legs of $E$, one by one. This time use the preceding perpendicular rule to keep the conditional mean of $Z'$ fixed. The two diagonal probabilities thus remain exactly $p,q$. At the end the unmeasured spin is pure and real, so its $X'$ mean is $plus.minus 2 sqrt(p q)$. Its initial mean was zero.

For the step measuring $j$ in direction $P_j$, the conditional expected absolute increment of the $X'$ mean is exactly $abs(op("cov")(X',P_j))$ by #er(<update>). By #th("rayleighpair") this is at most the current $g_(x j)$. The average over all preceding outcomes of that experiment restores the original branch value. Thus the triangle inequality gives
#eq($ 2 sqrt(p q) <= sum_(j in E) g_(x j) . $) <unravel>
This step uses purity and reality simultaneously. No measurement on $E$ is actually applied to the test $G$.

*Returning to the joint detector.* In the chosen basis write $A=a_0 I+a_1 X'+a_2 Y+a_3 Z'$, where $sum_(k=1)^3 a_k^2<=1$. Let $D$ be the branch density and $D_E$ its marginal. In the paired Schmidt basis of $E$ the matrix
$ T=tr_x ((A ⊗ I) D) - tr(A r) D_E $
is supported on two dimensions. Its diagonal is $(2p q a_3,-2p q a_3)$ and its off-diagonal entries are $sqrt(p q)(a_1 plus.minus i a_2)$. Therefore
$ abs(op("cov")(A,G)) = abs(tr(T G)) <= norm(T)_1
 =2 sqrt(p q) sqrt(a_1^2+a_2^2+4p q a_3^2) <= 2 sqrt(p q) . $
Apply #er(<unravel>) and average over the first experiment. Completeness gives the one-leg estimate with the original $g_(x j)$.

*Product measurements on one region.* Measure the legs of $S$ successively in the specified bases. The covariance is the expectation of $F$ times the change in the conditional mean of $G$ over the sequence. Telescope the change and use #er(<update>) at each step. The expected absolute increment, given earlier outcomes, is the absolute covariance of the current spin direction with $G$. Apply the one-leg estimate to this conditional pure state. Average by completeness as before, then sum over the measured legs. This proves #er(<detector>) for outcome functions.

== Two unrestricted regional observables

*The size of a Schmidt coefficient.* Suppose first that $S,E$ form a partition of all legs. Let $p$ be the largest eigenvalue of $omega_E$ and $|u⟩$ a corresponding unit vector. Measure the legs of $S$ one at a time in adaptively chosen real bases, always preserving the mean of $|u⟩⟨u|$ by the perpendicular rule. Each final branch on $E$ is a pure vector $|v⟩$ satisfying $abs(⟨u,v⟩)^2=p$. We claim
#eq($
 max{2 sqrt(p (1-p)),2(1-p)} <= g(S,E) .
$) <leading>
In fact at any step on leg $x$, the expected trace norm of the increment of the conditional state on $E$ is at most $sum_(j in E) g_(x j)$ in the current branch. To check this, let $L$ denote the matrix on $E$ pairing each $G$ with the covariance of the measured spin and $G$. By #er(<update>) the unnormalized increment for either outcome is $±L/2$. The one-leg estimate gives the stated bound on $norm(L)_1$. Average over the preceding outcomes and telescope as above. For $pi_v=|v⟩⟨v|$ we obtain $bb(E) norm(pi_v-omega_E)_1<=g(S,E)$. Test the difference first with $2 pi_v-I$ to obtain $2(1-⟨v,omega_E v⟩)>=2(1-p)$. For the second test choose the phase of $v$ so that $v=sqrt(p)u+sqrt(1-p)w$, $w perp u$, when $p<1$. The off-diagonal contraction $|u⟩⟨w|+|w⟩⟨u|$ gives $2 sqrt(p(1-p))$ since $u$ is an eigenvector. This proves #er(<leading>).

For $p<=1/2$, #er(<purejoint>) follows from the trivial bound two. For $p>=1/2$ the fidelity estimate and Schmidt expansion give
$ norm(omega-omega_S ⊗ omega_E)_1<=2 sqrt(1-tr omega_E^3)<=2 sqrt(1-p^3)<=4 sqrt(p(1-p)) . $
Use #er(<leading>) to obtain #er(<purejoint>). By partial trace, for disjoint sets a bound of twice the minimum of $g(S',E')$ over all bipartitions extending $S,E$ follows as well.

*The sharp covariance bound.* For Hermitian $F$ one may take $G$ Hermitian by choosing the phase of the covariance and taking the Hermitian part. By convexity one can take both operators to be differences of two complementary projections. Indeed a Hermitian contraction is an average of signs in its own eigenbasis. When $p<=1/2$ use Cauchy–Schwarz and #er(<leading>) to get $abs(op("cov")(F,G))<=1<=g(S,E)$. Otherwise let
$ mat(a,b;c,d) $
be the table of joint probabilities for the two binary measurements. In the two local bases adapted to the projections, the coefficient matrix of the pure vector has four blocks of Hilbert–Schmidt norms $sqrt(a),sqrt(b),sqrt(c),sqrt(d)$. Its operator norm $sqrt(p)$ is bounded above by the norm of
$ T=mat(sqrt(a),sqrt(b);sqrt(c),sqrt(d)). $
Indeed the two norms of the output pieces are bounded componentwise by $T$ applied to the two norms of the input pieces. Now $norm(T)_2^2=1$ and $norm(T)^2>=p>=1/2$. The product of its singular values is at most $sqrt(p(1-p))$, so
$
 abs(op("cov")(F,G))=4 abs(a d-b c)
 =4 abs(det T)(sqrt(a d)+sqrt(b c))<=2 sqrt(p(1-p)).
$
This proves #er(<detector>) for a bipartition.

For general disjoint $S,E$, measure all legs outside their union in real bases preserving the mean of $F$. Each positive-probability branch is pure and stable on $S E$. The covariance is the average of the branch covariances. Each $g_(x j)$ also averages to its initial value. The bipartition estimate therefore proves the assertion for arbitrary disjoint regions. #qed

= Cutting bonds and transporting the purification <transport>

Write $D_r (x)$ for a ball of radius $r$ in $d$, intersected with the sample, $X[r]$ for the union of these squares over $x in X$. Throughout this section the inverse temperature $s$ ranges over $[0,beta]$. No spectral estimate for the sampler enters here.

#statement("transport")
There is a doubled unitary $U$ with $U Omega=psi$. Take any set of bonds $E$, for example the bonds $partial B$ linking a rectangle $B$ to its complement, and put $h_e=J_e bold(sigma)_x dot bold(sigma)_y$. There is a doubled unitary path $V_u$, $V_0=1$, taking $psi$ to the thermal vector for
$ H(u)=H-u sum_(e in E) h_e, quad 0<=u<=1 . $
The generator $i(partial_u V_u) V_u^dagger$ is a sum of self-adjoint operators supported on radius-$r$ neighborhoods of $e in E$, one per bond and integer $r>=0$, of norm at most $C exp(-c r)$. The temperature path producing $U$ has this property with all bonds as anchors. Every conjugation in either direction along these paths takes a unit test on $X$ to within $C abs(X) exp(-c r)$ of a test on $X[r]$.

== A bond tested against an arbitrary distant operator

#pf("transport") Let $G$ be any contraction on the doubled spins outside the radius-$r$ neighborhood of an edge $e$. For either left or right multiplication $A$ by $h_e$ we claim
#eq($ abs(⟨A G⟩-⟨A⟩ ⟨G⟩)<=C exp(-c r) . $) <cluster>
The brackets now use the normalized thermal vector at $s$. By #th("stable") and #th("spin"), the two-leg quantities #er(<transverse>) obey
$ 0<= g_(i j)<= C exp(-c d(x_i,x_j)), $
where $x_i$ is the lattice position of the leg $i$. On a single copy this is the equal-time spin correlation up to signs. On opposite copies the expectation is $-tr(sqrt(rho_s) sigma_(x_i)^2 sqrt(rho_s) sigma_(x_j)^2)$, where $sigma^2$ denotes the second Pauli component. The minus sign comes from transposition. This is covered by the same loop bound at time separation $s/2$. Thus for a leg at either endpoint the sum over all legs available to $G$ is at most $C exp(-c' r)$ by polynomial growth.

Now apply #th("detector") with $S$ the two endpoints of the bond in the chosen copy and $F$ the corresponding action of $h_e$ divided by $3J$. This is a Hermitian contraction also on the reference side, where the bond is transposed. The detector on the distant region is unrestricted. Summing the two endpoint estimates proves #er(<cluster>). In fact this proof works for any bounded Hermitian operator of these two spins. For an exchange one can alternatively use only the first part of #th("detector") on the two third components and rotate both axes by spin symmetry.

== Local derivatives of the thermal vector

For the temperature path the derivative $i partial_s ψ_s$ is the sum over bonds of the actions of
$ C_e=−i/2 (h_e−⟨h_e⟩_s I) $
on the physical spins. Each term has zero mean. Here and below the bond can be anchored at either endpoint.

For varying couplings at fixed $s$, write $P=exp(−s H(u)/2)$ and $W=partial_u H=∑_(e∈E) w_e$, with $w_e=−h_e$. As in quantum belief propagation #citep("qbp"), the divided difference of the matrix exponential gives
$ partial_u P=−s/4 {Φ_s (W),P}, quad Φ_s (X)=frac(tanh((s "ad"_H)/4),(s "ad"_H)/4) X. $
Here braces denote the anticommutator, $"ad"_H (X)=[H,X]$, and the multiplier equals one at zero. In an energy basis, the ratio of the difference to the sum of the two eigenvalues of $P$ is $−tanh(s(E_i−E_j)/4)$, proving the formula also by continuity at degeneracies. With $L_A,R_A$ denoting left and right multiplication, the contribution of a bond to $i partial_u ψ$ is therefore the action on $ψ$ of
$ −(i s)/4 (L_(Φ_s (w_e)) + R_(Φ_s (w_e)) − 2 ⟨Φ_s (w_e)⟩ I). $
The mean subtraction is the normalization derivative because $"Tr" ρ Φ_s (w_e)="Tr" ρ w_e$.

Each $Φ_s (w_e)$ is exponentially localized uniformly in $s∈[0,β]$. Indeed
$ tanh(x)/x=∫_0^1 "sech"^2 (t x) dif t. $
The Fourier kernel of $"sech"^2$ is a nonnegative integrable density proportional to $v/sinh(π v/2)$, with an exponential tail. Scaling the frequency argument by $t s/4$ gives a real-time probability measure with a uniform exponential tail, including the point mass at scale zero. Split at times a sufficiently small constant times the localization radius and use a finite-range Lieb–Robinson bound for the shorter times. Telescoping the normalized partial-trace approximations at increasing radii then gives continuous self-adjoint shells with exponentially decreasing norms. Center each shell individually in the displayed tangent so its mean is zero. This derivation of the half-density filter uses only real-time localization.


== A joint trace norm estimate

Write $omega$ for the density of the normalized thermal vector. For $I=D_r (x)$, $D=D_(4r) (x)$, $O=Lambda ∖ D$, we claim
#eq($ norm(omega_(I O)-omega_I ⊗ omega_O)_1 <= C exp(-c r). $) <decouple>
Each region includes both copies. Take a joint test $G$ of norm at most one on $I union O$. Cut the bonds leaving $D_(2r) (x)$ by linear interpolation. At every intermediate point the model still satisfies #er(<model>). The changed bonds lie within $R_0$ of the radial boundary, so their distance from $I union O$ is at least $r-R_0$. If $D$ already contains the sample the estimate is automatic. The derivative of $⟨G⟩$ is a sum of centered terms with $G$ and the left or right action of $Φ_s (w_e)$, in both orders, by the preceding formula.

For a real time $t$, let $cal(U)_t$ act on amplitudes by $Y mapsto e^(i t H) Y e^(-i t H)$ at the current Hamiltonian. It fixes the current thermal vector and conjugates both multiplication actions by the same evolution $tau_t$. Move this evolution from $w_e$ to $G$. The transformed $cal(U)_t^dagger G cal(U)_t$ is approximated outside the radius-$floor(r/3)$ neighborhood of $e$ by a contraction with error $C(1+r)^2 exp(v abs(t)-c r)$ when $r$ is large. Indeed, average over unitaries on each doubled site in that neighborhood. The commutator with each unitary is bounded by propagating the single-site unitary toward $G$ and truncating it before it reaches $I union O$. This avoids any factor from the size of $O$. Apply #er(<cluster>) to the truncated test in either order. Up to a small fixed multiple of $r$ in time the error is exponentially small. Beyond this, the tail of the real-time measure of $Φ_s$ suffices. Each changed edge thus costs $C exp(-c' r)$.

There are $O(1+r)$ changed edges and the parameter interval has length one. Taking the supremum over $G$ bounds the trace norm distance of the joint marginal to its value in the cut system. There the purification is a tensor product across the cut. Each original marginal is within the same error of its cut value by contractivity. The triangle inequality proves #er(<decouple>), also for clipped squares and absent bonds.

== Representing tangents by self-adjoint local operators

Take an operator $B_0$ of support $I$ with $⟨psi,B_0 psi⟩$ real. By #er(<decouple>), Uhlmann's theorem #citep("uhl") and the fidelity bound, an isometry on $D ∖ I$ takes $psi$ to within $C exp(-c r)$ of a product of purifications of $omega_I,omega_O$, with a pure idle factor if needed. Take the auxiliary output space large enough to admit the isometry. In the first purification $phi$ put $v=B_0 phi$. The operator
$ |v⟩⟨phi|+|phi⟩⟨v|-⟨phi,v⟩|phi⟩⟨phi| $
is self-adjoint, sends $phi$ to $v$ and has norm at most $3 norm(B_0 psi)$. Compressing through the isometry yields $A_0$ on $D$ with this norm bound and $norm((A_0-B_0)psi)<=C exp(-c r) norm(B_0)$. The isometry intertwines $B_0$. If $D$ is the whole sample the same formula on $psi$ works exactly.

Iterate on $B_j=B_0-sum_(i<j) A_i$, starting at $r_0$ above the fixed threshold and the support radius, taking $r_(j+1)=4r_j$ and stopping at the full sample. The means stay real. Put $b_j=norm(B_0)+sum_(i<j) norm(A_i)$. Then $b_1<=4 norm(B_0)$ and
$ norm(A_(j+1))<=C e^(-c r_j) b_j, quad b_(j+2)<=(1+C e^(-c r_j)) b_(j+1). $
The product of the factors is bounded since $r_j=4^j r_0$. Each $A_(j+1)$ has support radius at most $r_(j+2)<=16 r_j$. This accounts for two enlargements. For continuity in the path parameter one may at each nonterminal step minimize
$ norm((A_j-B_j)psi)^2+e^(-2c r_j) tr(A_j^2)/d_j $
over self-adjoint matrices on the enlarged region of doubled dimension $d_j$, with norm at most $3 norm(B_j psi)$. The candidate above gives the required residual bound. Strict convexity and compactness give uniqueness and continuity by scaling the unit ball, with continuity at zero following from the norm constraint.

Apply this construction to each centered tangent shell. For a shell of starting radius $r_0$ above the threshold its norm already decays exponentially in $r_0$. Later contributions have just been estimated. Grouping by support radius costs at most a polynomial from the starting radii and iteration indices. The result is a continuous generator with the claimed bounds and exact action $i partial psi$ on the thermal vector. Solving its unitary evolution carries that vector along the path. At zero inverse temperature it starts from $Omega$.

Finally the sum over terms meeting any given site of their norm times support size times $exp(mu "diam")$ is bounded for some $mu>0$ by polynomial ball growth. Iteration of the real-time commutator integral, using the triangle inequality, bounds the sum of onsite commutator norms beyond radius $r$ by $C abs(X) exp(-mu r)$ for a unit test on $X$ over bounded path lengths. Haar averaging over those sites gives the asserted approximation in both directions. This proves #th("transport"). #qed

= Proof of the uniform form comparison <mainproof>

We now work on full open squares $Lambda_L={1,dots,L}^2$, with any set of bonds of range $R_0$ and signs as in #er(<model>). The transfer to arbitrary subsets, tori and a bounded number of layers is given in #sec(<transfer>). The following argument uses one sufficiently large but fixed length. We derive the estimates as this length increases in order to justify its choice. On the doubled lattice let $q_x$ project off the Bell state of site $x$ and put
#eq($ P_X=1-product_(x in X) (1-q_x), quad Q_X=U P_X U^dagger, quad
 cal(N)_0=sum_x q_x, quad cal(N)_U=U cal(N)_0 U^dagger . $) <test>
Our goal is $K>=c cal(N)_U$, which implies the gap conclusion because $cal(N)_0$ has gap one. We state four estimates before combining them.

== Two consequences of small local dissipation

Let $B$ be a rectangle of sides at most $R$ and $E=B^c$. The first estimate uses only the sampler and the bounded local interactions. The second also uses the preparation of #th("transport").

#statement("variation")
For each $a>0$ there is $D_0<infinity$ such that for a unit amplitude $Y$ and all sufficiently large $R$,
#eq($ e_B (Y)<=e^(-D_0 R) quad ==>
 D(sigma parallel rho) - min_(xi_E=sigma_E) D(xi parallel rho) <= e^(-a R), $) <localvar>
both for $sigma=Y Y^dagger$ and for $sigma=Y^dagger Y$. The minimum runs over all density matrices with the prescribed exterior marginal. Constants are independent of its rank and smallest nonzero eigenvalue.

Indeed $D(sigma parallel rho)= beta tr(sigma H)-S(sigma)+log Z$. Hence #er(<localvar>) limits how much free energy any replacement of the interior could save, even if it also rearranges correlations with the exterior. The proof in #sec(<localenergy>) tests this optimality through a logarithmic commutator. No localization of $U$ is used there.

#statement("recovery")
Fix $delta>0$ and let $I subset.eq B$ be at distance at least $delta R$ from $E$. Allow idle systems of arbitrary dimensions on each side of the amplitude. Put $q_l=rho⊗eta_l$, $q_r=rho⊗eta_r$ for arbitrary spectator densities. There is $D_0<infinity$ such that for a unit amplitude $Y$ mapping the right space to the left,
#eq($ cases(D(Y Y^dagger parallel q_l)+D(Y^dagger Y parallel q_r)<=C R w(R)^(-gamma_⋆/20),
    e_B (Y)<=e^(-D_0 R)) quad ==> quad norm(Q_I Y)_2^2<=C' w(R)^(-gamma_⋆/30). $) <interior>
Both operators are amplified by spectator identities. The constant $C'$ can depend on $C,delta$. The proof in #sec(<recover>) uses a logarithmic density cutoff at $R/w(R)^(4p)$. The entropy hypothesis allows this cutoff and the preparation is accurate enough to absorb its cost.

== A local comparison near a possible cut

Take $L>=m^2$ and partition each coordinate into intervals of length between $m$ and $2m$. For a resulting tile $I$ let
$ B_0=I[m], quad G=I[5 b m], quad C=I[6 b m], quad W=w(m), quad
 l=ceil((log W)^9). $
Take $b>=2$ a fixed integer. All enlargements are clipped to the physical square. $C$ denotes a region in subscripts and can still denote a generic constant in bounds. Let $omega_Y$ denote the vector density of $Y$ on doubled sites.

#statement("typical")
For every positive unit amplitude $Y$ with $e_C (Y)<=exp(-d m)$ and sufficiently large fixed $d$ depending on $b$,
#eq($ frac(1,abs(G)) sum_(x in G) norm((omega_Y-omega_psi)_(D_l (x)))_1 <= C W^(-gamma_⋆). $) <meanlocal>
This estimate is proved in Sections 9–11. Its assertion for positive amplitudes will suffice. The Gibbs law of an exterior chosen by the test need not have any spin symmetry.

For a bond write $D_j (e)$ for the union of the corresponding balls at its endpoints. Take $B=I[r]$ with $3b m<=r<=4b m$ and use the thermal transport of #th("transport"). In the second panel of @swapsfig exchange both physical and reference spins within $B$ after cutting, then reverse both cuts.

#let wire-panel(doubled) = block(width:208pt,height:102pt,{
  set text(size:9pt)
  let tag(x,y,xsize,txt) = place(top+left,dx:x*1pt,dy:y*1pt,box(width:xsize*1pt,align(center,txt)))
  let seg(x1,y1,x2,y2,pen) = place(top+left,line(start:(x1*1pt,y1*1pt),end:(x2*1pt,y2*1pt),stroke:pen))
  tag(0,0,208,if doubled {[*Doubled exchange* $W_B$]} else {[*Physical swap* $S$]})
  let yy=(29,46,72,89)
  for (i,pos) in yy.enumerate() {
    let j=if doubled or calc.even(i) {calc.rem(i+2,4)} else {i}
    let pen=if calc.even(i) {1.2pt+blue} else {(paint:copper,thickness:1.05pt,dash:"dashed")}
    let sym=($P_1$,$R_1$,$P_2$,$R_2$).at(i)
    tag(0,pos - 4.2,18,sym)
    tag(190,pos - 4.2,18,sym)
    seg(18,pos,76,pos,pen)
    seg(132,pos,190,pos,pen)
    seg(76,pos,132,yy.at(j),2.85pt+white)
    seg(76,pos,132,yy.at(j),pen)
  }
  if doubled {
    for (x,txt) in ((32,[$V_1$]),(148,[$V_1^dagger$])) {
      place(top+left,dx:x*1pt,dy:18pt,rect(width:28pt,height:82pt,stroke:0.55pt+muted,fill:tint,radius:1.5pt))
      for y in (33,76) {tag(x,y,28,txt)}
      seg(x,59,x+28,59,0.55pt+muted)
    }
  }
})
#figure(grid(columns:(208pt,208pt),gutter:16pt,wire-panel(false),wire-panel(true)),
 caption:[The two swaps, read from left to right. Solid lines are physical spins $P$, dashed lines are references $R$, and the subscripts index replicas. Crossings exchange only the indicated spins in $B$. The physical swap tests the mirror identity. For the doubled swap, $V_1$ first removes the interactions across the seam in each replica. Reversing the two paths after the exchange restores the interactions.]) <swapsfig>

#statement("seam")
Suppose that
#eq($ 1/m sum_(e in partial B) norm((omega_Y-omega_psi)_(D_(l-R_0) (e)))_1 <= C W^(-gamma_⋆). $) <localagree>
Let $S_B$ be the doubled swap and set
#eq($ W_B=(V_1^dagger⊗V_1^dagger) S_B (V_1⊗V_1), quad Z=W_B (Y⊗psi). $) <doubleswap>
In the following estimates one may also truncate both paths to generator radii $< b m/4$. Then, with $sigma'=Z Z^dagger$, $tau'=Z^dagger Z$,
#eq($ D(sigma' parallel rho⊗rho) &= D(Y Y^dagger parallel rho)+O(m W^(-gamma_⋆/20)), \
 D(tau' parallel rho⊗rho) &= D(Y^dagger Y parallel rho)+O(m W^(-gamma_⋆/20)). $) <entropychange>
The proof in #sec(<entropy>) compares entropy rates by the finite thermal window of #sec(<window>). Truncation leaves the exterior of $C$ unchanged in both copies.

== Eliminating a defect on a tile

#statement("tile")
With suitable fixed $b,d$ as above and all sufficiently large $m$, every unit amplitude satisfies
#eq($ e_C (Y)<=exp(-2 d m) quad ==> quad norm(Q_I Y)^2<=C W^(-gamma_⋆/30). $) <witnessbound>

#pf("tile") First prove this for positive unit amplitudes under the weaker premise $e_C (Y)<=exp(-d m)$. Apply #th("recovery") at $R=4m$, $delta=1/4$, writing its energy requirement as $exp(-d_1 m)$. Choose $b$ so large that the errors for truncating the original parent terms anchored in $B_0$ at radius $b m$ total $o(exp(-d_1 m))$ by #th("rows"). Choose $d>d_1+1$ large enough for #th("typical") and #th("variation") on $C$ at $a=1$, $R=(2+12b)m$.

Sum the left side of #er(<localagree>) over the candidate radii. The endpoint neighborhoods fit inside $D_l (x)$ at one endpoint $x in G$. Each such root has bounded degree, and a fixed incident edge straddles the boundary for at most $R_0$ integer radii since the distance to $I$ is Lipschitz. Thus the multiplicity is bounded. By #er(<meanlocal>) the sum is $O(m W^(-gamma_⋆))$. Averaging selects a radius satisfying #er(<localagree>).

Take a second thermal square and apply #th("seam") to $Y ⊗ psi$. Cut the bonds of $B$ in both replicas, exchange the doubled spins inside $B$, and reverse both cuts. Truncate the generators at shell radius $b m/4$ in both directions. Write $W'$ for the truncated version of #er(<doubleswap>), $Z=W' (Y ⊗ psi)$, $sigma'=Z Z^dagger$, $tau'=Z^dagger Z$. The two relative entropies against $rho ⊗ rho$ equal their respective input relative entropies up to $O(m W^(-gamma_⋆/20))$. The first output marginals agree exactly with the corresponding inputs on $C^c$. Hence #th("variation") on $C$ gives
$
 D(sigma'_1 parallel rho) &>= D(Y Y^dagger parallel rho)-o(1), \
 D(tau'_1 parallel rho) &>= D(Y^dagger Y parallel rho)-o(1).
$
The key equality is the chain rule for relative entropy,
#eq($ D(sigma' parallel rho⊗rho) = D(sigma'_1 parallel rho) +D(sigma' parallel sigma'_1⊗rho). $) <chain>
To see #er(<chain>), expand the logarithms of tensor products on the marginal supports. The whole first marginal on the right can be subtracted, even if its entropy is extensive. Using the corresponding identity on the reference side, the two lower bounds and #er(<entropychange>) give
#eq($
 D(sigma' parallel sigma'_1 ⊗ rho) + D(tau' parallel tau'_1 ⊗ rho) <= C m W^(-gamma_⋆/20).
$) <cancellation>
In particular the first replica can serve as an arbitrary spectator in the recovery theorem. Its two marginal densities can be different and singular.

*Returning the test to the tile.*

On the $b m$-neighborhood of $B_0$ the operation $W'$ acts as the exact doubled swap. All retained generator supports are farther out, since the seam has distance at least $3 b m-R_0$ from $I$ and each such support reaches at most $b m/4$ further. Approximate each onsite parent term in $B_0$ on that neighborhood, conjugate through the swap and use the energy bound on $Y$. The resulting energy on the second replica obeys
$
 e_(B_0,2) (Z) <= e^(-d m)+C' m^2 exp(-c b m) <= e^(-d_1 m)
$
for sufficiently large $m$, by the initial choices. The sides of $B_0$ are at most $4m$ and the distance from $I$ to the physical complement of $B_0$ is at least $m$. Equation #er(<cancellation>) supplies the other hypothesis of #th("recovery") with the first replica as idle system. We conclude that $norm(Q_(I,2) Z)^2<=C W^(-gamma_⋆/30)$. The locality of $Q_I$ lets us conjugate this projection through the same exact interior swap, with error $O(m^2 exp(-c b m))$. This proves the asserted bound for positive amplitudes.

For a general amplitude take Hermitian real and imaginary parts, then split each into its positive and negative parts. The squared norms of the four parts sum to one. Their energies sum to at most the input energy. Indeed adjoint invariance makes the energy additive on the real and imaginary parts. For a Hermitian $X=X_+-X_-$, positivity of $e^(-t K_C)$ and orthogonality give $⟨X_+,K_C X_-⟩<=0$ by differentiation at zero. The signs in the energy of the difference therefore give the bound. Discard parts of squared norm below $e^(-d m)$, costing at most $4 e^(-d m/2)$ in vector norm. The other normalized parts satisfy the positive premise. Summing their bounds by the triangle inequality proves #er(<witnessbound>). #qed

== Compressing before summing <absorbsite>

Write $K_x$ for the sum of the three onsite terms at $x$, $k_x=U^dagger K_x U$, and $C_I=I[6b m]$. By #th("rows") and #th("transport") the operators $k_x$ have tails bounded by $C exp(-a r)$. One may first truncate $K_x$ at half the target radius, then conjugate and truncate again, absorbing the polynomial support factor by decreasing the rate. Each $k_x$ kills $Omega$.

In product coordinates #er(<witnessbound>) gives the operator inequality
#eq($ P_I <= epsilon_m 1 + e^(2 d m) sum_(x in C_I) k_x . $) <operator>
For a unit vector violating the antecedent the last term already has expectation at least one. We must remove the identity term before summing.

Telescope the compressions of $k_x$ against the exterior Bell vacuum on balls of integer radius $r$, extending each compression by identities outside. Since compression is contractive and fixes operators on the ball, its error is at most twice the best local approximation error. The increments $k_(x,r)$ are Hermitian, kill the vacuum of their ball and obey
#eq($ -C exp(-a r) P_(B_r (x)) <= k_(x,r) <= C exp(-a r) P_(B_r (x)) . $) <tails>
Compress #er(<operator>) on both sides by $P_(F_I)$ for $F_I=I[ceil(A m)]$, $A=W^(4p)$. This fixes $P_I$. Each increment with $B_r (x) subset.eq F_I$ is fixed as well since it kills the vacuum on that ball. The remaining ones have $r>=(A-6b)m-1$. For their changes use #er(<tails>) and commutation of all $P$'s to bound either sign by $2 C exp(-a r) P_(B_r (x))$.

Write $P=sum_I P_I$. A tile meets at most $C A^2$ enlarged tiles $F_I$, whence $sum_I P_(F_I)<= C A^2 P$. Each $x$ is in at most $C_b$ sets $C_I$, and $sum_x P_(B_r (x))<= (2r+1)^2 cal(N)_0$. Summing the compressed inequalities gives
#eq($
 P <= C A^2 epsilon_m P + C_b e^(2 d m) U^dagger K U
   + C'_b exp(2 d m-a ((A-6b)m-1)/2) cal(N)_0 .
$) <absorb>


Here $epsilon_m=C W^(-gamma_⋆/30)$ and $A=W^(4p)$. In estimating the last term we used the summability of $(2r+1)^2 exp(-a r/2)$. The first coefficient is $O(W^(8p-gamma_⋆/30))=o(1)$, while $(A-6b)m-1>=c m W^p$ for large $m$. Since $cal(N)_0<=4m^2 P$, the two error terms together are at most $P/2$ for one sufficiently large fixed $m$. This proves $K>=c cal(N)_U$ for every $L>=m^2$. At each smaller size use simplicity, compactness and $cal(N)_U<=L^2 (1-|psi⟩⟨psi|)$. Summing the shell inequalities without compression also gives $K<=C cal(N)_U$. This proves the form comparison and gap assertions of #th("gap") subject to Propositions 10–13. The implication uses only the uniform local estimates and the actual preparation constructed in #sec(<transport>). #qed

= Weak pulses in imaginary time <pulses>

We now prove the auxiliary statements used in #sec(<mainproof>). The first step towards #th("typical") is to control small changes to the loop law. We need this control simultaneously at an arbitrary number of bonds, with a small budget at each bond. The derivative of a two-spin function under such a change is a four-spin function. Its estimate must retain enough distance dependence to sum over the changed bond.

Write $b_e=2a_e$, $D_0=sum_e b_e B_e$ using #er(<vertices>), so $D_0$ equals $-H$ up to a scalar. On the circle of length $beta$ let $Z$ be the time-ordered trace generated by $D_0$. We allow changes to its rates and point insertions $I+v B_e$, $v>=0$. The coefficient $v$ is called the mass of that point. Use a fixed order to resolve ties. The pairing expansion in #sec(<looplaw>) still applies. For a point gate, sum over omitting the vertex or including it with weight $v$. Inserting one vertex reconnects two pairs of strands and changes the number of loops by at most one. In particular for the trace before insertion
#eq($ 0<=⟨ B_e ⟩<=2, quad 1<=Z_"with point"/Z_"without point"<=1+2v . $) <onevertex>
These bounds use the trace of diagrams. They require no positivity in operator order for a crossing.

Write $G_(i j)$ for the expectation of $S_i^z S_j^z$ at two space-time marks in the network, with $S_x^a=epsilon_x sigma_x^a$. It is the probability that the marks are on a common loop. Spatial distances between marks use $d$ from #sec(<intro>), ignoring time. Between edges we take the minimum endpoint distance. Results also hold for two independent copies, with zero cross correlations.

#statement("pulses")
Start with any constant-in-time rates in $[0,2J]$. Add nonnegative bounded piecewise continuous rates and finitely many point gates of total mass at most $delta$ on each edge, counting the integral of the additional rate. There are $delta,c,C>0$ depending only on $beta,J,R_0$ such that
$
 G_(i j)<=C exp(-c d(i,j)).
$
The mixed second derivative of $log Z$ per unit of mass at two disjoint edges $e,f$ is bounded by $C exp(-c d(e,f))$ in absolute value. For continuous changes this means a bound on the kernel integrated against the changes.

== Real stability for four space-time marks

#pf("pulses") At four distinct marks use the sign $ξ_i=+1$ on $|0⟩$ and $-1$ on $|1⟩$ determined by independent fair loop colors. Define the multiaffine polynomial
$
 F(z) &= bb(E) product_(i=1)^4 (1+upright(i) z_i ξ_i) \
      &= 1 - sum_(i<j) G_(i j) z_i z_j + Q z_1 z_2 z_3 z_4,
 quad Q=bb(E) ξ_1 ξ_2 ξ_3 ξ_4.
$
Odd terms vanish by global spin flip. The number $Q$ is the probability that each loop sees an even number of marks, and equals the four-point function of the $S^z$ insertions. We verify that $F$ is nonzero when all its arguments have positive imaginary part. The proof uses the Lee–Yang tensor method of Bravyi, Gosset, Liu and Wong #citep("ly").

First consider the generating polynomial with a factor $u_i$ for a zero bit at mark $i$ and a factor one otherwise. Use the same convention for tensor legs, assigning an independent variable to every uncontracted leg. A gate $exp(t B_e)$, $t>=0$, is proportional to $I+v B_e$, with $v=(exp(2t)-1)/2$ at a double bar and $v=tanh t$ at a crossing. In either case, after the rotation of #sec(<looplaw>), the polynomial of $I+v B_e$ is, up to permuting its four legs,
$
 (1+u_1 u_2)(1+u_3 u_4) + v (1+u_1 u_3)(1+u_2 u_4).
$
For $abs(u_i)<1$, divide the first product by the second unweighted product. This gives $w(u_1)/w(u_4)$ with $w(x)=(1+x u_2)/(1+x u_3)$. Its Möbius map sends the open disk to a disk avoiding zero, or to a single nonzero point. The image is convex, so the ratio cannot be negative real. The gate is therefore nonvanishing in the open polydisk. Identity strands and the marked equality tensor with polynomial $1+a b u_i$ share this property.

A contraction identifies two bits and sums them out. At fixed other variables in the disk it sends $A+B z+C w+D z w$ to $A+D$. Nonvanishing at $z=w$ in the disk gives $abs(D)≤abs(A)$ by the product of the two roots when $D≠0$, with $A≠0$. Thus $A+t D$ is nonzero for $0≤t<1$. At $t=1$, Hurwitz's theorem preserves nonvanishing since the all-bits-one configuration gives a positive constant coefficient. In several variables this use of Hurwitz follows by restricting to complex lines through a putative zero. Taking products and successive contractions proves nonvanishing in the polydisk for the marked Trotter network. The product formula in each interval between marks and the same limiting argument give it for the exact normalized polynomial, which equals one when all $u_i=1$. Substituting
$
 u_i=(1+upright(i) z_i)/(1-upright(i) z_i)
$
and multiplying by $product_i (1-upright(i) z_i)$ gives $F$. The substitution maps the upper half-plane into the unit disk.

== A four-point inequality

Temporarily put $A=G_(1 2)$, $B=G_(3 4)$, $C=G_(1 3)$, $D=G_(2 4)$, $E=G_(1 4)$ and $F'=G_(2 3)$. The Rayleigh difference $(partial_1 F)(partial_3 F)-F partial_1 partial_3 F$ at $z_1=z_3=0$, $z_2=u,z_4=v$ for real $u,v$ satisfies
$ C+A F' u^2+E B v^2+D Q u^2 v^2+(A B+E F'-Q-C D)u v >=0 . $
Indeed real specialization leaves a real stable bivariate polynomial or zero, as in #th("rayleighpair"). Divide by $abs(u v)$, allow both signs and take the infimum separately over $abs(u/v)$ and $abs(u v)$. This gives
$ abs(A B+E F'-Q-C D)<=2 sqrt(A B E F')+2 sqrt(C D Q). $
One direction gives $(sqrt(Q)-sqrt(C D))^2<=(sqrt(A B)+sqrt(E F'))^2$, the other $(sqrt(A B)-sqrt(E F'))^2<=(sqrt(Q)+sqrt(C D))^2$. Thus
#eq($ abs(sqrt(Q)-sqrt(A B))<=h, quad h=sqrt(C D)+sqrt(E F'), quad
 abs(Q-A B)<=2 h sqrt(A B)+h^2 . $) <ray>

Place marks three and four on the edge where mass is added. By #er(<vertices>),
#eq($ "Cov"(S_1^z S_2^z,B_e)<=3/2 (Q-A B). $) <onepulse>
Here covariances use the specified order. The individual two-mark expectations are unchanged on replacing $z$ by any common Pauli axis. In a mixed four-mark expectation every diagram with an odd number of marks on some loop has a singleton loop and gives zero. On all other diagrams the normalized trace has modulus at most one. The mixed expectation is real, since every term contains an even number of imaginary Pauli matrices. It is therefore at most $Q$. This proves the upper bound, including for the swap.

We also need an absolute estimate. Write $P=C+D+E+F'$ for the sum of cross correlations. We have $abs(Q-A B)<=2h<=P$ by the square-root bound. With a common axis on each pair, a mixed trace agrees with the all-$z$ trace on diagrams where no loop meets both pairs. A loop meeting both has probability at most $P$. Thus each mixed trace average differs from $Q$ by at most $2P$. Applying #er(<vertices>) twice gives
$ abs("Cov"(B_e,B_f))<= (9+2 dot 6) P/4 . $

== A uniform bound along the interpolation

Multiply all additions by $lambda in [0,1]$. For continuous rates the derivative of $G_(1 2)$ is the integral of the covariances in #er(<onepulse>) against the added masses. For a point of mass $v$ its contribution is
$ frac(v "Cov"_0 (S_1^z S_2^z,B_e),(1+lambda v ⟨B_e⟩_0)^2) , $
where the subscript omits this point only. This follows by differentiating a ratio of affine functions. In the omitted network each $G$ is at most $(1+2v)$ times its current value. Indeed the unnormalized numerator is a sum of nonnegative even-mark diagram weights, and #er(<onevertex>) controls the denominator. Place any comparison marks at a side of the point consistent with the order of insertion.

Set $g_(i j)=exp(-c_0 d(i,j))(1+d(i,j))^(-8)$ and let $M(lambda)$ be the supremum of $G_(i j)/g_(i j)$ over marks and times. Choose $c_0>0$ smaller than the exponent in #th("spin"), which applies at any two times and gives $M(0)<=M_0$ uniformly. Both $f=g$ and $f=sqrt(g)$ satisfy $sum_z f_(i z) f_(z j)<=C f_(i j)$ for spatial summation. Use the triangle inequality for the exponential, take the polynomial decay from a distance at least half the total, and sum the other polynomial by quadratic volume growth. Moving either site by at most $R_0$ changes $f$ by at most a fixed factor.

Restore generic constants. Use $B<=1$ in #er(<ray>). For $delta<=1$ the $h^2$ term summed against the added masses costs at most $C delta M^2 g_(1 2)$ by convolution and bounded degree. The square-root term costs at most
$
 C delta M^(3/2) sqrt(g_(1 2)) sum_z sqrt(g_(1 z) g_(z 2))
 <= C' delta M^(3/2) g_(1 2).
$
The point comparisons cost only fixed factors by #er(<onevertex>). Integrating gives
$ M(lambda)<=M_0+C delta integral_0^lambda (M(u)^2+M(u)^(3/2)) dif u . $
All ratios are bounded in finite volume and uniformly continuous in $lambda$ for that volume by the insertion formulas. Comparison at the first possible doubling gives $M(lambda)<=2M_0$ for sufficiently small $delta$.

For the second assertion use the absolute covariance estimate. At two point gates omit both when computing the covariance. The partition function has the form $a+b v+c w+d' v w$, so the mixed logarithmic derivative equals $(a d'-b c)/Z^2$, the omitted covariance times $(a/Z)^2<=1$ in modulus relative to that covariance. The omitted network is itself allowed. The same identity at zero point mass gives a continuous rate derivative by the ordered insertion formula, also in the mixed case. #qed

= A pressure estimate for growing words <words>

Keep $W=w(m)$ from #sec(<mainproof>) and let
#eq($ b_0=floor(W^(1/500)), quad eta=exp(-W^(0.03)), quad R=ceil(W^3). $) <wordscales>
At each of $m_0$ centers separated by at least $R$ choose an ordered word $W_i$ of a common length $1<=k<=W^(0.02)$ in the matrices $B_e$ of #sec(<pulses>). Its edges must be contained in $D_(b_0) (i)$ and satisfy $a_e=abs(J_e)>=eta$. The letters may repeat and the words can differ between centers. Put $A_i=(W_i+W_i^dagger)/2$ and choose signs $s_i=plus.minus 1$. We allow words on two independent copies with these same geometric restrictions. In that case $rho$ denotes the product thermal density. Fix
#eq($ K=2k, quad v=e^(-W^(0.04)), quad u=e^(-W^(0.30)), quad a=(u e^(-u) v)^k . $) <pulsescales>
Here $K$ is a cutoff on the number of pulses, local to this section. For sufficiently large $m$ we have $e^(-W^(0.34))<=a<=e^(-W^(0.30))$.

#statement("words")
For all sufficiently large $m$, uniformly in the number and location of centers, the layout and the words,
#eq($ log tr rho exp(2a sum_i s_i A_i) <= 2a sum_i s_i tr(rho A_i)+2a m_0 exp(-W^(0.22)) . $) <mgf>

*Idea of the proof.* A positive coefficient of either vertex in #er(<vertices>) can be replaced exactly in the mean by a process of random point gates. Changing the probability of one pulse relative to no pulse isolates a single insertion. Correlating the changes in $k$ successive short intervals isolates an ordered word with either sign. The two issues are uniformity in the number of centers and the difference between a short time interval and an equal-time insertion. We treat them separately.

== The pulse law

#pf("words") Put $d=k u<beta/2$. Reserve the last interval of length $d$ in the ordered product and a reflected interval of length $d$ at its other end. In each reserved interval, at each center, use the $k$ consecutive slots of duration $u$ for the letters of $W_i$ in chronological order, so the latest letter multiplies on the left. On the reflected interval use the reversed order. By #er(<pulsescales>) we have $v<=eta$ and $(beta+2K)v<delta$ of #th("pulses"). In a slot on edge $e$ reduce the continuous rate by $v$ and put a Poisson process of intensity one there, independently in every slot. At each event insert $1+v B_e$. The mean evolution is exactly the original one, since the mean generator adds back $v B_e$. The statement follows also by the ordered series over event times.

For a count $N$ in a slot use the bounded function $f(N)=1_(N=1)-u 1_(N=0)$, of mean zero. On each center in each reserved interval change the probability law by the density
#eq($ 1+s_i product_(j=1)^k f(N_j). $) <law>
It is nonnegative and normalized. The two reflected intervals are independent. If $M$ denotes the new mean evolution through the last interval, the other mean is $M^dagger$. With $B=M e^(-d D_0)$ the ratio of the modified annealed trace to the original partition function is exactly
#eq($ cal(R)=tr rho B^dagger B . $) <anneal>
Here and below the partition function uses the scalar-shifted exponent $beta D_0$. The word “annealed” means that the unnormalized trace is averaged over all the random choices before division.

== Separating centers in the trace

Truncate the pulse law at each center by discarding configurations with more than $K$ total events over both intervals. A discarded tail costs $O((C k u)^(K+1))$ in log trace per center. To check this uniformly, condition on all other configurations and compare with the value at zero pulses there, retaining the reduced continuous rates. The trace for $n$ extra pulses lies between this value and $(1+2v)^n$ times it by the loop insertion rule. The law is bounded by four times the original Poisson law. The probability weight of the empty configuration stays bounded below since the original mean count is $2 k u$ and the density at zero in each interval is at least $1-u^k$. The same bounds hold without #er(<law>). Apply the comparison successively to the centers. We use unnormalized restrictions to the good configurations.

Every retained network lies above the static background with rate $b_e-v$ on affected edges, $b_e$ elsewhere. Its added mass on any edge is at most $(beta+2K)v$. A center modifies the original background over its two intervals by total absolute mass at most $(2 k u+K)v$. Interpolate two separate center modifications by scaling each of their signed changes from the original rates and scaling their pulses. All interpolates satisfy #th("pulses"). Integrating its mixed derivative bounds gives a mixed difference of log trace at most $C exp(-c d(i,j))$ for centers $i,j$, since $2 b_0$ is negligible compared with $R$, the masses are uniformly bounded and only disjoint edges enter the mixed derivative. Telescoping in the other centers and summing the exponential by packing shows that, pointwise on retained configurations,
$ abs(log(Z_"all"/Z)-sum_i log(Z_i/Z))<=C m_0 exp(-c' R), $
where $Z_i$ contains only center $i$’s changes. Integrate the two resulting multiplicative bounds using independence across centers. Restoring the discarded tails, for the one-center versions $cal(R)_i$ of #er(<anneal>) we get
#eq($ abs(log cal(R)-sum_i log cal(R)_i)<=C m_0 ((C k u)^(K+1)+exp(-c' R)). $) <separate>

== Returning to equal time

We prove the following operator comparison, writing $a=(u e^(-u) v)^k$ and $P=product_i (1+a s_i W_i)$,
#eq($ exp(-D_W m_0 a u) P^dagger P <= B^dagger B <= exp(D_W m_0 a u) P^dagger P . $) <short>
Here $D_W=exp(W^(0.09))$. In the proof we use $C_W$ for quantities bounded above by $exp(C(1+b_0^2+k))$, which absorb any fixed polynomial in $k,b_0$. Fixed products of such quantities are $o(D_W)$. The constants are independent of $m_0$. A bound on the additive error in $B$ growing exponentially with $m_0$ would be inadequate.

Expand the product of the densities #er(<law>) in the last interval. A selected center supplies a signed factor in each of its $k$ slots. In a slot the signed law is $u e^(-u)$ times the difference between one uniformly placed pulse and no pulse. By multilinearity this inserts exactly $v B_e$ at an independent uniform time in the slot. Unselected centers average back to the original evolution. Hence each selected center has coefficient $a s_i$, its $k$ ordered letters, and the continuous rate reduction $-v B_e$ in those slots. This identity is exact even when events at distinct centers interlace.

Expand the remaining reductions in their ordered series about $D_0$ and multiply on the right by $e^(-d D_0)$. Each letter, including each reduction insertion, is now conjugated to
$ e^(r D_0) B_e e^(-r D_0)=sum_(j>=0) r^j /j! "ad"_(D_0)^j (B_e), quad 0<=r<=d . $
For order $j$ retain individual nested commutators in the sum. At step $h$ only $C(h+1)$ edge choices touch the preceding support, each adding at most one site, and each commutator costs at most a fixed factor in norm. Thus the sum of the norms at order $j$ is bounded by $C(C d)^j$, with support size at most $2+j$. This expansion is uniform for small $u$.

For bookkeeping, a choice at a center consists of its letters, times, reduction insertions and commutator terms. Its grade $n$ is the sum of the commutator orders plus the number of reduction insertions. Include in its support $E$ all sites involved and the fixed ball of radius $b_0$ (on both copies when used). Then $|E|<=C(1+b_0^2+n)$ and the radius is at most $b_0+R_0 (n+1)$. Take as weight the integral of the product of factor norms against absolute scalar weights, including $a$. At one center the total weight of grade $n$, even after multiplication by $2^(abs(E)) exp(abs(E))$, is at most
#eq($ C_W a (C k u)^n . $) <graded>
Indeed $j$ reductions supply at most $(C d)^j/j!$, and allocating the remaining order among $k+j$ letters costs at most $2^(k+2n)$. The independent uniform times have total mass one. The support weight is at most $exp(C(1+b_0^2+n))$. This proves the claim, also when time ordering interleaves distinct centers, since operator norms are submultiplicative. The sole grade-zero term after integration is $a s_i W_i$.

Group selected centers into connected components by intersection of their chosen supports. Disjoint components commute, and their time integrals factor by independent time variables, since the order between commuting factors is immaterial. Regard each possible connected component as a polymer $P'$ with support $E(P')$ and operator weight $L(P')$. One can group by the lists of discrete choices before integrating. Then $B$ is the sum over collections of mutually disjoint polymers of the products of their weights, with empty product one. Repetition of a center is excluded by the ball included in its support. An ordinary polymer consists of a single grade-zero term. Every other polymer contains a positive grade since the original balls are disjoint.

Here are the needed absolute bounds, with all constants uniform in the number of centers,
#eq($ sup_z sum_(P':z in E(P')) 2^(abs(E(P'))) norm(L(P')) <= C_W a, quad
sum_(P' " other") 2^(abs(E(P'))) norm(L(P')) <= C_W m_0 a u . $) <poly>
To see this, give each individual choice its absolute weight multiplied by $2^(abs(E))$, denoting the result by $w$. By #er(<graded>) and the polynomial number of centers within distance $b_0+R_0 (n+1)$ of $z$,
$ sup_z sum_("choices with " z in E) w exp(abs(E))<=C_W a . $
Summing $w exp(abs(E))$ over positive grades at a specified center costs $O(C_W a u)$. Bound every connected collection by summing rooted spanning trees of overlapping choices. At a fixed root choice, the sum of trees including its weight is at most $w exp(abs(E))$. Indeed truncate tree height and induct. Summing over unordered children gives at most the exponential of the sum of their rooted bounds over choices meeting $E$, hence at most $exp(C_W a |E|)<=exp(abs(E))$. In this upper bound one can allow repetitions after dividing ordered lists of children by their factorial, as every original tree has distinct center labels. Send the height to infinity. Rooting at a choice containing $z$ proves the first bound, and rooting at a positive-grade choice proves the second.

Multiply all other polymer weights by $theta in [0,1]$, leaving ordinary terms unchanged. Write $B_theta (X)$ for the sum excluding polymers meeting a forbidden site set $X$. For $z$ outside $X$, the recursion by the unique polymer containing $z$, if any, is
$ B_theta (X)= B_theta (X union {z}) + sum_(P': z in E(P'), E(P') inter X=emptyset) L_theta (P') B_theta (X union E(P')). $
For small $u$ every such sum is invertible and
$ norm(B_theta (X union {z}) B_theta (X)^(-1))<=2 . $
Induct downward from the full forbidden set. Right multiplying the recursion by $B_theta (X union {z})^(-1)$ makes its first term the identity. In the others the ratio of the two restricted sums costs at most $2^(abs(E(P')))$ by deleting one further site at a time. The first bound of #er(<poly>) makes the norm of the sum of these terms smaller than $1/2$. The inverse bound follows by the geometric series.

Set $B_theta=B_theta (emptyset)$. Differentiating marks a single other polymer, leaving the sum excluding its support. Therefore #er(<poly>) and the ratio bound imply
$ norm((partial_theta B_theta) B_theta^(-1)) <= C_W m_0 a u . $
At $theta=0$ the sum is $P$, and at one it is $B$. Integrating the upper and lower bounds on the derivative of $norm(B_theta xi)^2$ for each vector $xi$ proves #er(<short>).

The calculation proves #er(<short>) already with $C_W$ in place of $D_W$. Since $norm(W_i)<=2^k$, for one center it gives $log cal(R)_i=2a s_i tr(rho A_i)+O(C_W (a u+a^2))$. Also
$ log ((1+a s_i W_i)^dagger (1+a s_i W_i))=2 a s_i A_i+O(C_W a^2) $
in operator norm. By the exponential series the single-center product differs from $exp(2a s_i A_i)$ in norm by $O(C_W a^2)$. The latter is bounded below by $1/2$ times the identity for small $a$. Thus it bounds the product on both sides in operator order after multiplication by the respective factors $exp(plus.minus C_W a^2)$. Tensor these inequalities on the disjoint supports. Combining #er(<short>) and #er(<separate>) yields
$ log tr rho exp(2a sum_i s_i A_i) <= 2a sum_i s_i tr(rho A_i)
+ D_W m_0 (a u+a^2+(C k u)^(K+1)+exp(-c' R)). $
The first two terms inside the parentheses are at most $a exp(-W^(0.30))$ each. For the third, after division by $a$, the logarithm is at most
$ -(k+1) W^(0.30)+k W^(0.04)+O(k log(2+k)) . $
The last term is smaller still because $R>=W^3$ and $log(1/a)<=W^(0.34)$. This proves #er(<mgf>). #qed

= Typical local states <agree>

We prove #th("typical") in three steps. The first treats physical observables generated by exchange operators. The second uses a slowly varying rotation to eliminate nonsymmetric observables directly on the double. In the third we eliminate the reference spins and control the resulting coefficients.

== Comparison to a free rectangle

Use $C,G,l,W$ of #sec(<mainproof>) and $b_0,eta$ from #er(<wordscales>). Write $sigma=Y^2$, $E=C^c$ and $gamma_C$ for the Gibbs state with free boundary on $C$. Apply #th("variation") with $R=(2+12 b)m$ and $d$ sufficiently large. Denote the minimizer in #er(<localvar>) by $xi$. On the tensor product of $C$ and the support of $sigma_E$ it is faithful. Indeed, mixing with the feasible state $gamma_C ⊗ sigma_E$ would improve the free energy at any singular minimizer, by the divergent entropy derivative in newly populated directions. Strict convexity gives uniqueness. Stationarity under variations with zero partial trace over $C$ gives
#eq($ xi=exp(-beta H')/Z', quad H'=H_C+H'_(partial C)+1_C ⊗ V_E, $) <exterior>
where $H'_(partial C)$ consists of the crossing interactions compressed to the exterior support and $V_E$ is an arbitrary Hermitian operator there. This follows since the annihilator of the constraint kernel is precisely the range of its adjoint. The same stationarity gives the first equality below, by expanding the logarithms on this support,
$ D(sigma parallel xi)=D(sigma parallel rho)-D(xi parallel rho)<=exp(-c m). $
Pinsker and the Powers–Størmer inequality imply
$ norm(Y-sqrt(xi))_2^2<=norm(sigma-xi)_1<=C exp(-c' m). $

Use the product competitor above in #er(<localvar>). The terms of the free energy involving $H_E$ and $S(sigma_E)$ cancel. The excess from crossing bonds costs at most twice their summed norm times $beta$, hence $O(m)$. The remaining difference is $D(sigma_C parallel gamma_C)$ plus the nonnegative mutual information. Repeating this comparison for the exact minimizer $rho$ with its own exterior density gives
#eq($ D(sigma_C parallel gamma_C)+D(rho_C parallel gamma_C)<=C m. $) <areacost>

At each $x in G$ take the maximum over words $U$ of #sec(<words>) centered at $x$ of length at most $W^(0.015)$, including the identity. All their supports lie in $C$. We claim
#eq($ frac(1,abs(G)) sum_(x in G) max_U abs(tr((sigma-rho) U)) <= exp(-W^(0.12)) . $) <worderror>
For $tau=sigma_C$ or $rho_C$, choose a maximizing word at each center for the real part of the difference against $gamma_C$, with sign making the contribution nonnegative. The identity contributes zero. Group the centers by length and by residues of both coordinates modulo $R$ of #er(<wordscales>). There are only polynomially many groups in $W$. On each, with $F=sum_i s_i A_i$, the variational formula and Golden–Thompson give
$ 2a tr(tau F)<= D(tau parallel gamma_C)+log tr(gamma_C exp(2a F)). $
By #th("words") the sum of absolute real discrepancies in the group is at most $C m/a + m_0 exp(-W^(0.22))$. Since $abs(G)>= m^2$, $m=e^W-3$ and $1/a<=exp(W^(0.34))$, their mean over all sites is at most $2 exp(-W^(0.22))$ for large $m$.

For the imaginary part choose maximizing words anew. Put $T_U=(U-U^dagger)/(2 upright(i))$. Its free expectation is zero by reality. Apply the real-part estimate on two copies to $T_U ⊗ T_U$, whose expectation in $tau⊗tau$ is the square of the imaginary part. Indeed this product equals one half the difference of the Hermitian parts of $U⊗U^dagger$ and $U⊗U$. Both words have admissible length $2k$, and the relative entropy cost doubles. Cauchy–Schwarz gives the mean absolute imaginary discrepancy. The triangle inequality through the free state proves #er(<worderror>).

== Removing the noninvariant part

For each center $x$ join the vertices in $D_(b_0) (x)$ by just the edges with $a_e=abs(J_e)>=eta$. For a doubled test $Z$ on $D_l (x)$, let $overline(Z)$ be its Haar average under independent spin rotations of the resulting connected components, including singletons. A rotation by $V$ acts on amplitudes by $cal(R)(V) X=V X V^(-1)$, so physical and reference spins rotate in conjugate representations. Averaging preserves support and is contractive.

#statement("charge")
For $X=sqrt(xi)$ or $psi$ and any contraction $Z$ as above,
#eq($ abs(⟨X,(Z-overline(Z)) X⟩)<= C W^(-gamma_⋆). $) <chargecost>

#pf("charge") Fix a component meeting $D_l (x)$ and a unit axis $n$. Write $r$ for the maximum-coordinate distance from $x$, $Lambda=log(b_0/l)$. On this component use the profile
$ phi(r)=min{1,log(b_0/max{l,r})/Lambda} $
and put it equal to zero elsewhere. On strong edges with at least one endpoint in this component the sum of the squared profile differences is at most $128 (1+R_0)^4/Lambda$ for large $W$. Indeed, if both endpoints belong to $D_(b_0) (x)$, the other endpoint is in the component too. If one is outside the ball, its assigned value zero agrees with the radial continuation by zero. For a contributing edge let $r$ be the smaller radius, so $l-R_0<=r<b_0$. The difference is at most $R_0/(max(l,r) Lambda)$. There are at most $8r(2R_0+1)^2$ choices at that radius. Sum the harmonic series and use $l$ sufficiently large. Weak edges will be charged separately. Since $D_(b_0+R_0) (x)$ lies in $C$, the terms crossing from $C$ to the exterior are unaffected.

Put $G_phi=sum_y phi_y n dot bold(sigma)_y /2$ and $V=exp(s G_phi)$ with
$ s=Lambda/M_"rot" . $
Let $H''$ denote $H'$ or $H$ according to the vector. In #er(<exterior>) the crossing terms and exterior potential commute with this rotation. On an interior edge the Hermitian part of the conjugation differs from the original term by norm $2 abs(J_e) (cosh(s (phi_y-phi_z))-1)$, by taking the axis to be the third axis. On strong edges the argument has modulus at most one for large $W$. On weak edges we can use $e^s$. Thus for either sign,
#eq($ beta norm(op("Re")(V^(plus.minus 1) H'' V^(minus.plus 1))-H'') <= 256 beta J (1+R_0)^4 s^2/Lambda+C beta eta b_0^2 e^s <= s/4+o(1). $) <rotcost>
For any matrix $M$, $norm(e^M)_2<=norm(e^(op("Re") M))_2$. Indeed split the exponential by the Lie product formula. The skew part contributes unitaries and Schatten Hölder bounds the product of the other factors by the asserted norm. Eigenvalue monotonicity applied to the Hermitian part and #er(<rotcost>) therefore imply
$ norm(cal(R)(V^(plus.minus 1)) X)_2^2 <= exp(s/4+o(1)). $

Decompose $Z$ into Fourier components $Z_j$ for rotations of the whole chosen component about $n$. These are contractions with integer charges since a full turn acts trivially by conjugation. The profile on the support gives the same action there. Thus conjugation by $cal(R)(V)$ multiplies $Z_j$ by $e^(s j)$, choosing the sign convention for $j$ accordingly. Taking the favorable sign and bounding the two transformed vectors gives
$ abs(⟨X,Z_j X⟩)<=2 exp(-s abs(j)+s/4). $
The sum over nonzero charges bounds the change under any real rotation about this axis by $C exp(-s/2)$, with no dimension factor. Every element of $op("SU")(2)$ rotates about some axis. Telescope the component averages, each time testing another contraction on the same support. At most $(2l+1)^2$ components matter. As $Lambda>=log(W)/1000$ eventually, the choice of $gamma_⋆$ in #er(<parameters>) absorbs this factor. #qed

== Eliminating reference operators

*Conclusion of the proof of #th("typical").* The same estimate holds for $Y$ by its Hilbert–Schmidt proximity to $sqrt(xi)$. We compare the averaged tests in $Y$ and $psi$. Expand a doubled contraction on $D_l (x)$ in left and right Pauli strings, absorbing transpose signs in the coefficients. Their absolute sum is at most $16^((2l+1)^2)$. Use the same ordering of sites in a right string throughout. Put $T=ceil((log W)^25)$.

For an onsite Pauli $P$ in the ball, the filter and row estimates proved in #sec(<swap>) give
$
 norm(P-M_T (P)) &<= C exp(-c T), quad norm(theta(M_T (P)))<=e^(C T), \
 norm(Y M_T (P)-theta(M_T (P))^dagger Y)_2 &<=e^(C T) sqrt(e_C (Y)).
$
The second line is the adjoint of the row estimate, using positivity of $Y$ and the real even multiplier. It holds with zero error on $psi$. Replace all right factors by their filters first, using the first norm bound. Only then move them to the left one at a time. For example, $Y M_1 M_2$ becomes $theta(M_1)^dagger theta(M_2)^dagger Y$.

In each resulting mirror replace the Hamiltonian by the strong edges within $D_(b_0) (x)$ alone. The error per mirror in operator norm is at most
$ C exp(C T) (exp(-c(b_0-l))+b_0^2 eta). $
Indeed the shifted real-time kernel in #sec(<swap>) has exponential moments at cost $exp(C T)$. Cutting the ball first costs an exponentially small boundary term by Lieb–Robinson propagation. Deleting weak internal edges next costs $C abs(t) b_0^2 eta$ at real time $t$ by Duhamel. This estimate concerns the complete filtered mirror and avoids applying imaginary-time conjugation to an uncontrolled error.

The resulting linear map from doubled tests to physical operators acts on both amplitudes in exactly the same way. Its output $A_x$ for $overline(Z)$ has norm at most $exp(C l^2 T)$ and
#eq($
 abs(⟨X,overline(Z) X⟩-tr(X^2 A_x)) &<= exp(C l^2-c T) \
 &quad + exp(C l^2 T)(e^(-d m/2)+e^(-c' b_0)+b_0^2 eta)
$) <mirrorerror>
for $X=Y,psi$. Constants absorb all string counts. This is smaller than $W^(-M)$ for each fixed $M$. The map intertwines the component rotations. Indeed each right letter rotates by a real orthogonal matrix on the three Pauli directions, the truncated Hamiltonian is invariant, and the rule is extended complex-linearly from this basis. The fixed ordering is preserved under rotations. Thus $A_x$ commutes with the full product of component rotations.

Write $S=abs(D_(b_0) (x))$. By Schur–Weyl duality on each component the commutant is spanned by the representation of the product $cal(G)$ of the component permutation groups. The same assertion for special unitaries follows since scalar phases commute with all operators. One can expand $A_x$ with sum of absolute coefficients at most $4^S norm(A_x)$. To see this, on each occurring irreducible block let $A_lambda$ be its matrix, $pi_lambda$ the irreducible group representation and $d_lambda$ its dimension. Use coefficients
$ c_g=1/abs(cal(G)) sum_lambda d_lambda tr(pi_lambda (g)^dagger A_lambda). $
Matrix coefficient orthogonality gives the desired expansion and $sum_lambda d_lambda^2<=4^S$ since the representation space has dimension $2^S$.

A permutation within components uses at most $S$ transpositions. Each transposition uses at most $2 S$ edge swaps by moving along a simple path and back. By #er(<vertices>) a swap is $B_e$ on an equal-label edge and $I-B_e$ on an opposite-label edge. Expanding, all words have length at most $2S^2<=W^(0.015)$ eventually, and the absolute coefficient sum is at most $exp(C(S^2+l^2 T))$. Its product with the right side of #er(<worderror>) is smaller than any inverse power of $W$. Apply this bound to the average over $G$, allowing the contraction at each root to be a maximizer for the doubled trace distance. Equations #er(<chargecost>) and #er(<mirrorerror>) prove #er(<meanlocal>). #qed

= Approximating a physical swap with filtered Pauli operators <swap>

A swap on $R^2$ spins is a product of $R^2$ one-site swaps. Bounding the mirror norm separately at each site would introduce a factor of order $exp(C R^2)$. Instead, a partial exchange changes the energy only at its boundary. We multiply in an order that keeps this boundary short and filter the partial products to control their imaginary-time translates. The final cost is $exp(C R)$.

Let $B$ be a rectangle with sides at most $R$ in the physical square, allowing contact with an open edge. Adjoin a second system, either an identical square or just the open rectangle $B'$ congruent to $B$ with the same internal bonds. Let $H_2$ denote the sum of the two Hamiltonians, $psi'$ the normalized thermal amplitude of the second system and $S$ the unitary swapping the two copies of $B$ on the physical spins. Here the prime on $psi'$ labels the ancillary system. Set
$
  Psi = psi ⊗ psi', quad
  cal(Y) = -beta [H_2,·], quad
  theta(W) = Psi^(-1) W Psi = e^(-cal(Y)/2) W .
$
For a primary amplitude $Y$, write $Z=Y ⊗ psi'$ and $cal(R)_Z (W)= W Z-Z theta(W)$. Real-time translation $tau_t$ on the pair uses $H_2$. The energy $e_B (Y)$ uses only the original onsite Pauli seeds and the full original Hamiltonian. The two lemmas below hold in both geometries for all sufficiently large $R$.

#statement("swap")
For each $a_0>0$ there exist a constant $C_0$ and an approximant $A_0$, independent of $Y$, with
#eq($
  norm(S-A_0) &<= e^(-a_0 R), quad norm(theta(A_0)) <= e^(C_0 R), \
  norm(cal(R)_Z (tau_t (A_0)))_2 &<= e^(C_0 R+pi abs(t)/beta) sqrt(e_B (Y)) quad (t in RR).
$) <coarseswap>
The constant is independent of the ambient volume. The linear dependence on $R$ in the exponent will be essential.

== Cutoff and imaginary translations

#pf("swap") Take a smooth real even function $chi$ between zero and one, equal to one on $[-1,1]$ and supported in $[-2,2]$. Let $r$ be a centered normal density with a fixed positive variance $s^2$. Normalize $f(u)=c_f phi(u) e^(-s^2 u^2/2)$ to integral one, so $f(u)=sqrt(b/pi)e^(-b u^2)$ for $b=beta^2/4+s^2/2$. For $T>=1$ define $M_T$ by its multiplier on a Bohr frequency $E$,
$
  m_T (E) = integral chi(omega/T) f(omega-E) dif omega .
$
We use this multiplier on the pair or on either individual system, with its corresponding Hamiltonian. Its time kernel is given by
$
  M_T (W)&=integral k_T (x) tau_x (W) dif x, \
  k_T (x)&=integral chi(omega/T) h_omega (x) dif omega,
  quad h_omega (x)= (1/(2pi)) e^(-x^2/(4b)-i x omega).
$
In particular $k_T (x)=T chi_0 (T x)e^(-x^2/(4b))$, with $chi_0 (u)=(2pi)^(-1) integral chi(v)e^(-i u v) dif v$. Its rapid decay gives
$
  sup_(T>=1) integral abs(k_T (x)) e^(alpha abs(x)) dif x < infinity quad (alpha >= 0 " fixed").
$
Indeed the Gaussian times the weight is bounded and the remaining rescaled Fourier transform has fixed $L^1$ norm.

Since $e^(v cal(Y))=tau_(i beta v)$, moving the contour to real times gives the kernel $k_T (x-i beta v)$. Thus the kernel for $theta M_T$ is $k_T (x+i beta/2)$. The operator $cal(Y)$ on a time translate equals $i beta partial_x$, so a derivative on the output replaces the kernel by $-i beta k'_T$ after integration by parts. These operations are legitimate in each finite volume by Gaussian decay on fixed horizontal strips. For $abs(v)<=1$ and $j=0,1$,
$
  abs(h_omega^((j)) (x-i beta v))
  <= C (1+abs(x)+abs(omega)) e^(-x^2/(4b)+beta abs(v) abs(omega)).
$
Integrating over $abs(omega)<=2T$ gives, for each fixed $alpha>=0$,
$
  integral abs(k_T^((j)) (x-i beta v)) e^(alpha abs(x)) dif x <= e^(C_alpha T), quad
  norm(e^(v cal(Y)) cal(Y)^j M_T (W)) <= e^(C T) norm(W).
$

== A perimeter estimate for unfiltered partial swaps

Consider any exact swap $W$ of an initial segment of a row in $B$ or of consecutive complete rows of $B$. The difference $Delta=W H_2 W^dagger-H_2$ is a sum of $O(R)$ bounded terms, each on at most two spins. Internal bonds in the swapped region exchange in pairs, while the bonds that can change the sum meet a strip of width $R_0$ about the perimeter. This strip has $O(R)$ sites, each incident to boundedly many edges. This includes the case of the open ancillary rectangle. The same bound holds for $W$ an onsite Pauli.

There is $u>0$ independent of volume such that every one of these terms $D$ satisfies $norm(tau_(i y) (D))<=C$ for $abs(y)<=u$. Indeed a nonvanishing nested commutator must add a bond touching the current support at each step. After $l$ steps there are at most $C(2+l)$ choices, and each step costs a fixed factor in norm. Thus the $k$-fold commutator is bounded by $C^(k+1) k!$, and the Taylor series converges uniformly for small enough $u$. The identity
$
  partial_y tau_(i y) (W) = tau_(i y) (Delta) tau_(i y) (W)
$
then implies $norm(tau_(i y) (W))<= e^(C R)$ by Grönwall's inequality.

Write $1-m_T$ using $1-chi(omega/T)$ in place of $chi(omega/T)$. For each $omega$ first integrate the Gaussian kernel on the line $x-i u "sgn"(omega)$, gaining $e^(-u abs(omega))$ and incurring the preceding imaginary-time cost. For one derivative use $-i beta h'_omega$ on the same line, adding at most $C(1+abs(x)+abs(omega))$. The resulting bound is integrable in $abs(omega)>=T$. This yields
$
  norm((I-M_T)W)+norm(cal(Y)(I-M_T)W)
  <= C(1+T) e^(C R-u T).
$

== Controlling the translated error by the onsite energy

For each $W$ let $d(W)$ be the least coefficient making
$
  norm(cal(R)_Z (tau_t (W)))_2 <= d(W) e^(pi abs(t)/beta) sqrt(e_B (Y))
$
valid for all $Y,t$. A coefficient of infinity is allowed. Multiplicativity of $theta$ and the weighted kernel estimate give
$
  d(V W) &<= norm(V) d(W)+d(V) norm(theta(W)), \
  d(M_T (W)) &<= C d(W).
$
Here the last constant is independent of $T$. This follows by integrating the translated error at $t+x$ against $k_T (x)$. Every observable acting on the ancillary system alone has zero error, because $psi'$ is its thermal amplitude.

For an onsite Pauli $P$ of the first copy at a site of $B$, the Gaussian multiplier definition gives exactly
$
  M_T (P)=c_f integral integral chi(omega/T) r(x) e^(-i x omega) tau_x (hat(P)(omega)) dif x dif omega .
$
Apply the CKG row identity for $P$ and Cauchy–Schwarz with weights $g(t+x) gamma(omega)$. The coefficient of the single-seed energy $e_P (Y)=⟨Y,K_P Y⟩$ in the bound on the squared error is bounded by
$
  c_f^2 integral_(-2T)^(2T) integral_RR
  (r(x)^2)/(g(t+x) gamma(omega)) dif x dif omega
  <= e^(C T) e^(2 pi abs(t)/beta).
$
Indeed $g(t+x)^(-1)<= C e^(2pi(abs(t)+abs(x))/beta)$ and $gamma(omega)^(-1)<=e^(2 beta T+1/2)$. Taking square roots gives $d(M_T (P))<=e^(C T)$. The coefficient $pi/beta$ of $abs(t)$ stays unchanged throughout the product construction.

== Two levels of multiplication

Set $T=t_0 R$ for a sufficiently large fixed $t_0$. Approximate a single-site swap by
$
  (1/2) (I + sum_(a=1)^3 M_T (P_a) ⊗ M_T (P'_a)),
$
where the two factors use the appropriate individual Hamiltonians. The formula without the filters is the exact swap. For the displayed approximation both $d$ and the mirror norm are at most $e^(C T)$, by the product estimates above. Its operator error is at most $C(1+T)e^(C R-u T)$.

Build each row from its first site onwards. At each step multiply the existing partial approximation $W$ on the *left* by the next site approximation $V$ and use $M_T (V W)$ as the new approximation. Then build the rectangle in the same way with the finished rows as the incoming factors. For a multiplication with input errors $delta_V, delta_W <=1$, the new operator error is at most
$
  C(delta_V+delta_W)+C(1+T)e^(C R-u T)
$
by the uniform kernel bound and the exact partial-swap estimate above. Each input norm is at most two. The depth is at most $2R+2$, so the total amplification of the additive errors to any node is bounded by $e^(C' R)$ with $C'$ independent of $t_0$. Choosing $t_0$ large gives operator error at most $e^(-a_0 R)$ at every node, closing the induction. Each filtered output has mirror norm at most $e^(C T)$ by the complex shift estimate applied to the bounded product.

For $d$ the recursion is
$
  d(M_T (V W)) <= C d(W)+ e^(C T) d(V).
$
The incoming site factor in a row costs at most $e^(C T)$. After at most $R$ steps, each finished row costs at most $e^(C' R)$ with $C'$ allowed to depend on $t_0$. Applying the same recursion to at most $R$ incoming rows costs at most $e^(C_0 R)$. The potentially large mirror norm multiplies only the incoming cost at each step. This gives #er(<coarseswap>). #qed

== A self-adjoint approximation with two independently adjustable errors

We will need both a norm approximation and a small residual. The order of choices matters. Once the desired operator accuracy $p$ has fixed the bound $c$ on the imaginary translates, we must still be able to raise the residual accuracy $q$ without changing $c$.

#statement("cutoffs")
For each $p>0$ there exist a Hermitian $A$ and $c=c(p)$ with
#eq($
  norm(A-S)+norm(cal(Y)(A-S)) &<= e^(-p R), \
  norm(e^(v cal(Y)) cal(Y)^j A)&<= e^(c R)
    quad (abs(v)<=1, quad j=0,1).
$) <swapoperator>
For every $q>0$ there is $c'=c'(p,q)$ such that for $norm(Y)_2=1$,
#eq($
  norm(B_0 Z-Z theta(B_0))_2 &<= e^(pi abs(t)) (e^(c' R) sqrt(e_B (Y))+e^(-q R)), \
  B_0 &=e^(i t cal(Y)) e^(v cal(Y)) cal(Y)^j A
    quad (t in RR, quad abs(v)<=1/2, quad j=0,1).
$) <swapresidual>

#pf("cutoffs") Choose $T=t_0 R$ using the perimeter estimate for the exact full swap and the desired $p$. Set $A=M_T (S)$, which is Hermitian because the multiplier is real and even. The complex shift and derivative bounds give the asserted $c$, with no dependence on $q$.

For the error estimate first replace $A$ by $M_T (A_0)$, where $A_0$ is the regional approximation with accuracy $e^(-a_0 R)$ constructed using its own, larger cutoff. The time kernel for the shifted output is $(-i beta)^j k_T^((j)) (x-i beta v)$ with the translation acting at time $x-beta t$. Its weighted integral gives the bound
$
  e^(C_0 R) sqrt(e_B (Y)) integral
  beta^j abs(k_T^((j)) (x-i beta v)) e^(pi abs(x-beta t)/beta) dif x
  <= e^(C_0 R+C T+pi abs(t)) sqrt(e_B (Y)).
$
Finally the contribution from $M_T (S-A_0)$ costs at most $2e^(C T-a_0 R)$ in the residual. For the two sides use the shifts $v$ and $v-1/2$, both of absolute value at most one, and real-time isometry. Fix $a_0$ large enough after $t_0,q$ so this last term is at most $e^(-q R)$. Only the energy coefficient $c'$ needs to absorb $C_0$ from this finer approximation. This proves #er(<swapresidual>). #qed

= Local free energy at fixed exterior density <localenergy>

Let $B$ be a rectangle with side lengths at most $R$. Write $E$ for its complement and $H=H_B+H_E+W$, where $W$ consists of the $O(R)$ bonds crossing the boundary. Let $gamma_B=e^(-beta H_B)/Z_B$ on the isolated rectangle.

#pf("variation") Set $sigma=Y Y^dagger$. Let $xi$ minimize relative entropy with $xi_E=sigma_E$ and put $tau=gamma_B ⊗ sigma_E$. In the difference of the two free energies all terms confined to the exterior cancel. The remaining interaction with that exterior, $W$, has norm at most $C R$.

We will compare the first variation of the free energy at a regularization of $sigma$ with its value at $xi$. There are two difficulties. The minimizing state may be poorly conditioned, so we first approximate it by a state dominated by a multiple of $tau$. Then we use the physical swap with an isolated copy of $B$ to show that the logarithmic derivative of free energy is almost constant on $B$ in an averaged sense. These estimates are independent. Their combination at the end gives #er(<localvar>).

== Domination after smoothing a minimizing extension

Assume first that $sigma_E>0$. The minimizer is faithful since at a singular point mixing with $tau$ increases the entropy with infinite right derivative. Variation in all Hermitian directions of zero partial trace on $B$ now gives
$ xi = exp[-beta(H_B+V_E+W)]/Z_* $
for a Hermitian $V_E$ on the exterior. Indeed the orthogonal complement to these directions consists precisely of the exterior matrices with identity on $B$.

#statement("smooth")
For each fixed $k>0$ there is a positive subnormalized matrix $xi'$ satisfying
#eq($ norm(xi'-xi)_1<=e^(-k R), quad xi' <= e^(c_k R) tau. $) <smoothbound>
The coefficient $c_k$ is independent of $V_E$.

#pf("smooth") *Removing small Schmidt coefficients.* Decompose $W=sum_j A_j ⊗ B_j$ with $sum_j norm(A_j) norm(B_j) <= C R$, the $A_j$ being single-site Pauli matrices with scalar coefficients. Expand the half-exponential for $sqrt(xi)$ in the time-ordered Duhamel series about $H_B+V_E$. For any fixed word the sum of the lengths $t$ of the heat intervals is $beta/2$. By Schatten Hölder with exponents $beta/t$ in each region the product of Hilbert–Schmidt norms of the word's two factors is at most
$ sqrt(Z_B Z_E) product_j norm(A_j) norm(B_j), quad Z_E=op("Tr") exp(-beta V_E), $
where the product follows the chosen word. The ordered simplex factor at order $l$ is $(beta/2)^l/l!$. Also $abs(log Z_* -log(Z_B Z_E))<=beta norm(W)$. Summing and normalizing therefore bounds the sum of Schmidt coefficients of $sqrt(xi)$ on doubled $B$ against doubled $E$ by $e^(C R)$. Here the Schmidt sum is a trace norm on the reshaped vector, so the integral triangle inequality applies.

Keep only coefficients $s_j >=e^(-u R)$. The total discarded squared mass is at most $e^((C-u)R)$ and at most $e^(2u R)$ coefficients remain. Denote the resulting vector by $v$. Each of its two doubled reduced matrices is dominated by the original one. Moreover, writing the original doubled marginals as $alpha,delta$,
$ |v⟩⟨v| <= e^(4u R) alpha ⊗ delta . $
In fact the squared norm of the vector after applying the inverse square root of the product on its support is the sum of the retained $s_j^(-2)$. Tracing the reference legs yields domination by $e^(4u R) xi_B ⊗ sigma_E$.

*Changing the interior comparison state.* The Schmidt truncation by itself gives the interior marginal $xi_B$. We need $gamma_B$ instead, since it is $gamma_B$ that is invariant under exchange with a second open rectangle. For some small fixed $s in (0,1/2)$,
$
 norm(gamma_B^(-s) xi_B)_(1/(1-s)) <= e^(C R), quad
 op("Tr") gamma_B^(-s) xi_B^(1+s) <= e^(C R).
$
Use now the full $beta$ expansion of $xi$ and trace the exterior factors by Hölder, at cost $Z_E$ times the exterior norms. The factor $e^(s beta H_B)$ on the left cancels the first $s beta$ of the heat intervals, conjugating intervening $A_j$ by imaginary times of magnitude at most $s beta$. These conjugates have bounded norm for sufficiently small $s$ by the local nested-commutator bound $C^l l!$, independently of the volume. The remaining heat intervals total $(1-s)beta$, so their cost in the indicated Schatten norm is $Z_B^(1-s)$. The factor $Z_B^s$ in $gamma_B^(-s)$ restores the normalization. Sum as above, then use Hölder against $xi_B^s$ for the second bound.

*Cutting off the density ratio.* For a large positive number $h$, put
$
 C_h=(e^h gamma_B)^(1/2) (xi_B+e^h gamma_B)^(-1/2).
$
This is a contraction and $C_h xi_B C_h^dagger<=e^h gamma_B$. The preceding moment gives an exponentially small bound at any required rate for $norm((I-C_h)sqrt(xi_B))_2$ when $h$ is a sufficiently large multiple of $R$. Here are details. In the mixed eigenbases of $gamma_B$ and $xi_B$, with eigenvalues $p$ and $lambda$ respectively, divide entries of $sqrt(xi_B)$ by $1+exp(ell-h/2)$, where $ell=log(lambda/p)$, and call the result $T$. The original squared mass of the region $ell>h/4$ is bounded by $e^(C R-s h/4)$ by the moment. Below it the change has Hilbert–Schmidt norm at most $e^(-h/4)$. Furthermore
$
 norm(gamma_B^(-1/2) T)<=e^(h/4), quad
 norm((I-C_h)sqrt(e^h gamma_B))_2 <= 1 .
$
For the first bound the multiplier on the change-of-basis unitary is $e^(h/4)/(2 cosh((ell-h/2)/2))$. Its Fourier representation averages left and right diagonal unitaries with total absolute weight at most $e^(h/4)$. For the second, factor the difference of square roots of $xi_B+e^h gamma_B$ and $e^h gamma_B$ times a contraction. The former difference has squared Hilbert–Schmidt norm at most $op("Tr") xi_B$ by operator monotonicity of the square root. Consequently
$ norm((I-C_h)sqrt(xi_B))_2 <= 2 norm(T-sqrt(xi_B))_2 + e^(-h/4). $
Apply $C_h$ to the physical $B$ part of $v$. The same bound on vector error holds since the corresponding reduced matrix is at most $xi_B$. Choose $u$ and $h/R$ sufficiently large, and take the physical marginal of this last subnormalized vector. Its distance from $xi$ is at most twice the total vector error, and the domination in #er(<smoothbound>) follows with $c_k=4u+h/R$. #qed

== Two modular frequencies and a logarithmic commutator

Adjoin the isolated copy $B'$ of $B$ with density $gamma_B$, and use $S,H_2,cal(Y),theta$ from #sec(<swap>). The swap $S$ exchanges $B$ and $B'$ on the physical spins. Let
$
 epsilon &= e^(-d R), quad hat(sigma)=(1-epsilon)sigma+epsilon tau, \
 Q &= hat(sigma) ⊗ gamma_B, quad Q_0=tau ⊗ gamma_B .
$
The mixture keeps the exterior density unchanged. Since $[Q_0,S]=0$, it also gives a comparison state exactly invariant under the swap.

#statement("comm")
For every $b>0$ we can take $d$ sufficiently large and then $D_0$ sufficiently large so that $e_B (Y)<=e^(-D_0 R)$ implies
#eq($ norm([log Q+beta H_2,S]sqrt(Q))_2 <= e^(-b R). $) <logswap>
The thresholds are uniform in the exterior density and the volume.

#pf("comm") *Two approximate mirror relations.* Take the Hermitian approximation $A$ of #th("cutoffs") with accuracies $p,q$ to be chosen. Use the rectangular purification
$ hat(Z)=[ sqrt(1-epsilon)(Y⊗sqrt(gamma_B)) quad sqrt(epsilon) sqrt(Q_0) ] . $
Write $hat(Z)=sqrt(Q) V$ with $V V^dagger=I$ and $F^"r"=V(F ⊕ F)V^dagger$ for the unital adjoint-preserving compression. For $F_0=e^(i t cal(Y)) e^(v cal(Y)) cal(Y)^j A$, $abs(v)<=1/2$ and $j=0,1$, #er(<swapresidual>) implies
$
 norm(F_0 sqrt(Q)-sqrt(Q) theta(F_0)^"r")_2 &<= delta e^(pi abs(t)), \
 delta &=e^(c' R) sqrt(e_B (Y))+e^(-q R)+2 e^(c R) sqrt(epsilon).
$
Indeed the first column block uses the mirror relation, the second uses the operator bounds on both translates, and right multiplication by $V^dagger$ is contractive. Here $c$ depends on the outer accuracy exponent $p$, while $c'$ may also depend on the inner accuracy exponent $q$.

*The order of the two spectral decompositions.* Set $X=[log Q,·]$. Its spectral coordinate on a matrix entry is $x=log(q_i/q_j)$ in a $Q$ eigenbasis. For $F=e^(i t cal(Y)) A$, the two residuals
$
 v_1 (F)&=(e^(cal(Y)/2) F)sqrt(Q) - e^(X/2) (F^"r" sqrt(Q)), \
 v_2 (F)&=e^(X/2) ((e^(-cal(Y)/2) F)sqrt(Q)) - F^"r" sqrt(Q)
$
have Hilbert–Schmidt norm at most $delta e^(pi abs(t))$. Use the estimate on $e^(cal(Y)/2) F$, then take the adjoint of the estimate on $(e^(-cal(Y)/2) F)^dagger$. In $v_1-e^(X/2)v_2$ the right actions cancel identically. To compute what remains, let $Pi_y$ be a spectral projection of $cal(Y)$ and $Pi'_x$ one of $X$. Decompose the matrix $A sqrt(Q)$ as
$ A sqrt(Q) = sum_(x,y) Pi'_x ((Pi_y A) sqrt(Q)). $
The order is important. The two maps act on opposite sides of the step of multiplying by $sqrt(Q)$, and we never require a joint eigenbasis. For each summand the multiplier in the difference of the residuals, apart from $e^(i t y)$, is
$
 e^(y/2)-e^(x-y/2).
$
The desired commutator has multiplier $x-y$. The quotient that converts one to the other is $-e^(-x/2) m(x-y)$, with
$
 m(u)=u/(2 sinh(u/2))=integral_RR e^(i t u) pi/2 op("sech")^2 (pi t) dif t .
$
*The central frequency window.* Write $P_h$ for the spectral projection of $X$ onto $abs(x)<=h R$. The Fourier identity gives
#eq($
 norm(P_h [X(A sqrt(Q))-(cal(Y) A)sqrt(Q)])_2 <= C e^(h R/2) delta .
$) <central>
Indeed, with $F_t=e^(-i t cal(Y)) A$, the matrix inside the norm equals
$
 integral_RR pi/2 op("sech")^2 (pi t)
 P_h e^(i t X) (v_2 (F_t) - e^(-X/2) v_1 (F_t)) dif t .
$
The projection bounds the growing multiplier by $exp(h R/2)$ and the Fourier density absorbs the time weight $exp(pi abs(t))$.

By #er(<swapoperator>), replacing $A$ by $S$ in #er(<central>) costs at most $(1+h R)e^(-p R)$.

*The remaining frequencies.* We first remove a very distant tail using a coarse dimension bound, then return to the mirror estimate in the intermediate range. Observe that
$
 epsilon Q_0 <= Q <= e^(C R^2) Q_0, quad [Q_0,S]=0 .
$
The upper bound follows from $sigma <= dim(cal(H)_B) I_B ⊗ sigma_E$ and the minimum eigenvalue bound for $gamma_B$. The elementary dimension inequality follows by pinching the $B$ index and bounding each diagonal block by $sigma_E$. Hence
$
 norm(Q^(-1/2) S Q^(1/2))^2 <= e^(C_d R^2).
$
The measure of $x$ with weights $abs((S sqrt(Q))_(i j))^2$ has negative exponential moment at most this bound, since that moment is $norm(Q^(-1/2) S Q)_2^2$. Its positive exponential moment is one. Therefore the tail of $X(S sqrt(Q))$ beyond $abs(x)>C'_d R^2$ is exponentially small in $R^2$ for $C'_d$ large.

In the remaining range $x < -h R$ the direct row at $t=v=0$ bounds the projected norm of $A sqrt(Q)$ by $delta+e^(-h R/2)e^(c R)$, since the other term is $e^(X/2) (theta(A)^"r" sqrt(Q))$. Add $e^(-p R)$ to replace $A$ by $S$. For $x>h R$ use the positive exponential moment of $S$. In this intermediate range multiplication by $x$ costs at most $C'_d R^2$. For $(cal(Y) S)sqrt(Q)$ there is no factor $x$. Use the same negative-frequency argument on $cal(Y) A$ and the positive-frequency identity $norm(e^(X/2) (F sqrt(Q)))_2=norm(sqrt(Q) F)_2<=norm(F)$, then replace $cal(Y) A$ by $cal(Y) S$.

*Order of choices.* The central window amplifies the residual by $exp(h R/2)$, while the negative tail includes $exp((c-h/2) R)$. The two independently adjustable accuracies of #th("cutoffs") let us control both. Choose $p>b+2$ first, then $h$ large compared with $b$ and $c(p)$. Next take $q,d$ sufficiently large compared with $b,h,c(p)$, and finally $D_0$ large enough in terms of these constants and $c'(p,q)$. All polynomial factors are absorbed by strict slack in these choices, proving #er(<logswap>). #qed

== From the commutator to free energy

*Conclusion of the proof of #th("variation").* A matrix on the exterior alone commutes with the swap. Such a term also disappears when paired with the difference of two states with the same exterior density. We therefore subtract the interior average and put
$
 L=log hat(sigma)-log tau +beta W, quad M=L-I_B⊗op("Tr")_B (gamma_B L).
$
The commutator just bounded is $[L,S]$, with identity on $B'$ understood. The remaining terms in its first argument commute with $S$. Also $norm(M)<=C_d R^2$ by the two order bounds and monotonicity of the logarithm. Multiplying the commutator on the left by $S$ gives a difference of the two copies of the centered matrix, acting on $B E$ and $B'E$. The crossed terms vanish on averaging over $B'$ because the copied matrix has zero $gamma_B$ average, even though the two matrices share $E$. Squaring thus gives
#eq($ op("Tr") hat(sigma) M^2 + op("Tr") tau M^2 <= e^(-2b R). $) <centersquare>
Using #er(<smoothbound>) in #er(<centersquare>) and applying Cauchy–Schwarz gives
$ abs(op("Tr") xi M) <= e^((c_k/2-b)R) + C_d R^2 e^(-k R), quad abs(op("Tr") hat(sigma) M) <= e^(-b R). $
Since $xi,hat(sigma)$ have the same exterior marginal,
#eq($
 D(hat(sigma) parallel rho)-D(xi parallel rho)
 = op("Tr")(hat(sigma)-xi) M -D(xi parallel hat(sigma)).
$) <varid>
The last term in #er(<varid>) is nonpositive. Choose $k>a+2$, then $b>a+c_k/2+2$ before the preceding cutoff choices. Returning from $hat(sigma)$ to $sigma$ costs at most $O(epsilon R^2)+h_2 (epsilon)$, with $h_2$ the binary entropy. This follows by the entropy of mixing and the conditional entropy bound by $log dim(cal(H)_B)$, since the exterior energy and entropy cancel. This yields #er(<localvar>) when $sigma_E$ is faithful.

For singular $sigma_E$, approximate $Y$ by invertible unit amplitudes in the fixed finite volume, allowing one extra unit of slack in the required energy exponent. The minimum with prescribed exterior density is continuous. Indeed an optimal extension at the limiting density can be purified and nearby exterior states lifted to nearby purifications by Uhlmann’s theorem #citep("uhl"). Compactness gives the other semicontinuity. Pass to the limit in each finite volume. Applying this result to $Y^dagger$ and using the adjoint invariance in #th("rows") gives the second assertion. #qed

= Recovery of the thermal vector in the interior <recover>

#pf("recovery") Recall the hypotheses #er(<interior>). The rectangle $B$ has side lengths at most $R$, the test region $I$ lies at distance at least $delta R$ from the physical complement $B^c$, and the two reference densities are $q_l=rho ⊗ eta_l$ and $q_r=rho ⊗ eta_r$. We must show that the projection $Q_I$ of #er(<test>) has vanishing norm on $Y$. Both $Q_I$ and $K_B$ act trivially on the spectator systems.

It is instructive to consider the special form $Y=G sqrt(q_r)$, with $G$ acting only on the exterior and the spectators. The projection $Q_I$ kills $sqrt(q_r)$ and almost commutes with $G$ by locality. The conclusion follows if $norm(G)$ grows slowly enough. We obtain this form up to vanishing error by a single smooth cutoff of the logarithm of the left to right density ratio. Its Fourier integral has a bound independent of the number of levels on either side.

The entropy assumptions imply support on $cal(H) ⊗ cal(E)_l$ and $cal(H) ⊗ cal(E)_r$ with $cal(E)_j = "supp" eta_j$. Restrict to these spaces throughout. The two $q_j$ are now invertible and may have different sizes. Identities involving $e_B$ sum the energies of the physical amplitude entries in orthonormal spectator matrix units.

== Controlling the density ratio and restoring small dissipation

We make two changes to $Y$. A contraction on each side gives an operator-norm bound relative to $q_l,q_r$. This changes the vector by $o(1)$, which could be much larger than the dissipation we can afford. We then evolve under $K_B$ to reduce that dissipation while preserving the bound. Complete positivity in #th("rows") is used at precisely this step.

Put $epsilon=w(R)^(-4p)$ and $h=epsilon R$, and first work on the left. Write $sigma=Y Y^dagger$, $q=q_l$, $k=exp(h)$, and
$ A_0 = sigma + k q, quad C_l = sqrt(k q) A_0^(-1\/2). $
Then $norm(C_l) <= 1$ and $C_l sigma C_l^dagger <= k q$. We prove that applying $C_l$ costs $o(1)$ in Hilbert–Schmidt norm. Use eigenvectors $|i⟩$ of $sigma$ and $|j⟩$ of $q$, with eigenvalues $lambda_i$ and $p_j$, respectively. Give the pairs with $lambda_i > 0$ probability $lambda_i abs(⟨j|i⟩)^2$. The random variable $ell = log(lambda_i/p_j)$ satisfies
$ bb(E) ell = D(sigma parallel q), quad bb(E) exp(-ell) <= 1, quad bb(E) ell_+ <= D(sigma parallel q)+1. $
Define $T$ in the mixed bases by
$ ⟨j| T |i⟩ = ⟨j|i⟩ sqrt(lambda_i) / (1+exp(ell-h/2)), $
putting zero in the zero-eigenvalue columns. On $ell <= h/4$ the relative change from $sqrt(sigma)$ is bounded by $exp(-h/4)$, and the complement has probability at most $4(D(sigma parallel q)+1)/h=O(w(R)^(4p-gamma_⋆/20))$ by #er(<interior>). Thus $norm(T-sqrt(sigma))_2=o(1)$. Moreover $norm(q^(-1\/2) T) <= exp(h/4)$. Indeed the entry multiplier on the change-of-basis unitary is $exp(h/4) f(ell-h/2)$, with
$ f(x) = 1/(2 cosh(x/2)) = integral_RR exp(i t x) / (2 cosh(pi t)) dif t. $
This represents the normalized multiplier as a positive integral of left and right diagonal unitary multiplications of total mass $1/2$, followed by restriction to the positive columns.

Since $1-C_l = (sqrt(A_0)-sqrt(k q)) A_0^(-1\/2)$,
$ norm((1-C_l) sqrt(k q))_2 <= norm(sqrt(A_0)-sqrt(k q))_2 <= 1. $
The first bound uses $norm(A_0^(-1\/2) sqrt(k q)) <= 1$. For the second expand the squared norm and use $sqrt(A_0) >= sqrt(k q)$ under the trace against $sqrt(k q)$. Therefore
$ norm((1-C_l)Y)_2 = norm((1-C_l)sqrt(sigma))_2
   <= 2 norm(T-sqrt(sigma))_2 + exp(-h/4) = o(1). $
Apply the same construction to $Y^dagger$ with $q_r$ to obtain $C_r$. Then $Z=C_l Y C_r^dagger$ has $norm(Z-Y)_2=o(1)$, $norm(Z)_2 <= 1$, $Z Z^dagger <= k q_l$ and $Z^dagger Z <= k q_r$. The last two bounds control the operator norm on the two boundary lines of the strip $0 <= Re z <= 1$ for $q_l^(-z\/2) Z q_r^(-(1-z)\/2)$. Three-lines interpolation at the midpoint yields
$ norm(q_l^(-1\/4) Z q_r^(-1\/4)) <= exp(h/2). $

The perturbation in Hilbert–Schmidt norm need not preserve a small $e_B$. To restore it use the heat of the restricted parent,
$ t_0 = exp(D_0 R/2), quad W = exp(-t_0 K_B) Z. $
The spectral theorem and $K_B >= 0$ give
#eq($ norm(W-Y)_2 <= norm(Z-Y)_2 + sqrt(t_0 e_B (Y)) = o(1), quad
   e_B (W) <= 1/(2 exp(1) t_0). $) <restore>
Here $(1-exp(-x))^2 <= x$ and $x exp(-2 t_0 x) <= 1/(2 exp(1) t_0)$ for $x >= 0$. The block matrix with diagonal blocks $exp(h) sqrt(q_l), exp(h) sqrt(q_r)$ and off-diagonal blocks $Z,Z^dagger$ is positive by the interpolation bound. Apply the completely positive heat amplified by the identity on $cal(E)_l ⊕ cal(E)_r$. Both diagonal blocks are fixed since the physical heat fixes $psi$. The resulting positive block matrix gives
#eq($ W = q_l^(1\/4) X q_r^(1\/4), quad norm(X) <= exp(h), quad norm(W)_2 <= 1. $) <dominated>
This use of a long heat evolution requires only complete positivity, contractivity and the exact fixed vector. It requires no estimate of its propagation range.

== A single cutoff for the density ratio

Set $T_t (W)=q_l^(-i t\/beta) W q_r^(i t\/beta)$ and $b=16h/beta$. In eigenbases of $q_l,q_r$ with eigenvalues $p_i,p'_j$, the frequency of an entry is $E_(i j)=-beta^(-1) log(p_i/p'_j)$. Use the scalar multiplier $m_b$ with kernel $k_b$ defined in #sec(<swap>), and put
#eq($ W'=integral_RR k_b (t) T_t (W) dif t, quad F=W' q_r^(-1\/2) . $) <packet>
The squared mass of the entries of $W$ with $abs(E_(i j))>=b/2$ is bounded by
$ sum_(i,j) (p_i+p'_j) exp(-beta b/4) abs(X_(i j))^2 <= 2 exp(2h-beta b/4) . $
Indeed $sqrt(p_i p'_j)<=max(p_i,p'_j) exp(-beta b/4)$ there, and every row and column of $X$ has Euclidean norm at most $exp(h)$. On the other entries $1-m_b$ is bounded by a Gaussian tail $C exp(-c b^2)$. Therefore $norm(W'-W)_2=o(1)$ and $norm(W')_2<=1$.

The multiplier mapping $X$ to $F$ is $exp(-beta E/4)m_b (E)$. It has a Fourier kernel $k_b (t-i beta/4)$ with absolute integral at most $exp(C b)$ by the strip estimate of #sec(<swap>). Since each $T_t$ preserves operator norm, we have
$ norm(F)<=exp(h+C b)<=exp(C_1 epsilon R) . $
In contrast, the real kernel in #er(<packet>) has $integral abs(k_b (t)) exp(pi abs(t)/beta) dif t <= C$ independently of $b$. We use this stronger estimate for the mirror error.

== Removing the dependence on the interior

Use #th("swap") with $a_0=1$ and a second physical square. Let $A$ be its approximant to the physical swap $S$ on $B$ and $C_0$ its exponent constant. On both copies the mirror is $theta(A)=(psi ⊗ psi)^(-1) A (psi ⊗ psi)$. Subscripts $l,r$ indicate spectator identities. Put $tilde(F)=F ⊗ 1$, $Psi_r=sqrt(q_r) ⊗ psi$. Then
$
 (A_l tilde(F)-tilde(F) A_r) Psi_r
 = A_l (W' ⊗ psi) - (W' ⊗ psi) theta(A)_r .
$
Substitute #er(<packet>). For the entry at time $t$, undo the two unitary multiplications defining $T_t$ and the ordinary evolution on the new copy, which fixes $psi$. This translates $A$ and $theta(A)$ by $-t$ on the physical copies. All spectator unitaries cancel from the norm. Apply #er(<coarseswap>) to the entries of $W$ in spectator matrix units, sum their squared bounds, and integrate the norm against $abs(k_b (t))$. Thus
#eq($ norm((A_l tilde(F)-tilde(F) A_r) Psi_r)_2
 <= C exp(C_0 R) sqrt(e_B (W)). $) <packetrow>
Choose $D_0>4C_0+4$. By #er(<restore>) the right side tends to zero. Replacing $A$ by $S$ on the left costs at most $exp(-R)(1+norm(F))$, which tends to zero once $C_1 epsilon<1$.

Left multiply by $S_l$ and take the partial Hilbert–Schmidt inner product against $psi$ on the added copy. These are contractions. We obtain
#eq($ norm(W'-G sqrt(q_r))_2=o(1), quad
 G="Tr"_2 ((1 ⊗ rho) S_l tilde(F) S_r) . $) <outside>
Indeed the partial inner product places two factors $psi$ on the traced space, giving its Gibbs average. This average is a convex combination of compressions, so $norm(G)<=norm(F)$ even when the matrix is rectangular. The two swaps move all matrix units of $F$ in $B$ to the added copy. It follows that $G$ acts by the identity throughout $B$.

Approximate $Q_I$ on the doubled $floor(delta R/2)$-neighborhood of $I$ with error $C R^2 exp(-c (delta R/2))$. This approximant intertwines left multiplication by $G$ between the two spectator spaces, because their supports are disjoint. Moreover $Q_I sqrt(q_r)=0$. Consequently
$ norm(Q_I G sqrt(q_r))_2 <= C R^2 exp(-c (delta R/2)) norm(G) = o(1) $
because $epsilon R=o((delta R/2))$. For the rate, the squared errors in the two initial contractions are $O(w(R)^(4p-gamma_⋆/20))$ by the probability bound. Every additional error in #er(<restore>), #er(<packet>) and #er(<outside>) and the last truncation is exponentially small in at least a constant times $h$. The triangle inequality and $4p-gamma_⋆/20 < -gamma_⋆/30$ prove #er(<interior>). #qed

= A thermal estimate on a window <window>

For the entropy argument below we need a local property of the canonical purification. We use the relative modular method of Yang #citep("yang"). It applies to bounded finite-range interactions irrespective of decay of correlations and allows a fixed number of spins per site. In this section and in conditional entropies below, $P_D$ and $R_D$ in subsystem positions denote the physical and reference spins of $D$, respectively. The projection in #er(<test>) occurs only in operator expressions. Denote the vector state of $Y$ by $omega_Y$. For $F subset.eq G subset.eq Lambda$ let $B=G ∖ F$ and let $w$ be the sum of norms of interactions crossing from $F$ to its complement. Write $S(A|B)=S(A B)-S(B)$ for conditional entropy.

#statement("window")
If $F[r] subset.eq G$, then in the thermal vector $psi$,
#eq($
 0<= S(P_F | P_B) + S(P_F | R_G)
 <= C (1+|F|) exp(C w-c r) .
$) <windowbound>

#pf("window") The lower bound is weak monotonicity, a form of strong subadditivity. To prove the upper bound, let $H_0$ delete the crossing terms of $F$, and set $sigma=e^(-beta H_0)/Z_0$, $a=sqrt(sigma)$, $a_G=sqrt(sigma_G)$. Denote the partition function of $H$ by $Z$. The map on matrices
#eq($ V (X a_G)=(X ⊗ 1) a $) <iso>
is an isometry by partial trace. Define the positive relative modular operators by $Delta Y=rho Y sigma^(-1)$ and $Delta_G Y=rho_G Y sigma_G^(-1)$. Directly on vectors $X a_G$, $V^dagger Delta V=Delta_G$.

== Two estimates for the square root

First, for a fixed sufficiently small $0<theta<1$,
#eq($
 ⟨a_G,Delta_G^(1+theta) a_G⟩ <= ⟨a,Delta^(1+theta) a⟩
 = tr(rho^(1+theta) sigma^(-theta)) <= exp(C w) .
$) <moment>
For the first inequality compress the operator convex power. Equivalently, integrate the compression inequality for $x^2/(x+u)=x-u+u^2/(x+u)$ against a positive multiple of $u^(theta-1) dif u$. The last trace is bounded by $norm(rho^(theta/2) sigma^(-theta/2))^2$. Put $W=H-H_0$. For $0<=t<=t_*$ with $t_*$ fixed small, $norm(e^(-t H) W e^(t H))<=C w$. In the term of degree $j$ for each crossing interaction, every new commutator must meet the support accumulated so far. At step $h$ that support contains $O(h)$ sites. Bounded strength gives total norm at most $C^j j!$ times the starting norm before the Taylor factor. Integrating the differential equation for $e^(-t H)e^(t H_0)$ gives norm at most $exp(C t w)$. Take $beta theta/2<=t_*$ and use $abs(log Z-log Z_0)<=beta w$ to obtain #er(<moment>).

Next put $b_u=(Delta+u)^(-1) a$ and $b_(G,u)=(Delta_G+u)^(-1) a_G$ for $u>0$. The weighted orthogonal projection of $b_u$ onto the range of $V$, for the inner product weighted by $Delta+u$, equals $V b_(G,u)$ by the compression identity. Consequently
#eq($
 norm(b_u-V b_(G,u))_2 <= u^(-1/2)
 inf_(X " on " G) norm((Delta+u)^(1/2) (b_u-X a))_2 .
$) <best>
On $a$ the relative modular evolution is a unitary orbit,
$ Delta^(upright(i) t) a=(Z_0/Z)^(upright(i) t) U(t) a, quad
 U(t)=e^(-upright(i) beta t H) e^(upright(i) beta t H_0) . $
Its derivative is right multiplication of $U(t)$ by $-upright(i) beta e^(-upright(i) beta t H_0) W e^(upright(i) beta t H_0)$. Project that generator by normalized partial trace onto $G$. By a real-time Lieb–Robinson bound as in #citep("lr"), summing over the starting crossing terms, and Duhamel integration, the resulting unitary $U_G (t)$ obeys
#eq($ norm(U(t)-U_G (t))<=min{2,C w |t| exp(v |t|-c r)} . $) <orbit>
The fixed interaction range contributes only a constant shift of the distance. The bound applies also when $G$ reaches a physical boundary.

Use the scalar Fourier formula
#eq($
 frac(1,u+e^x)=frac(1,2u)-frac(1,u) integral_0^infinity frac(sin(t(x-log u)),sinh(pi t)) dif t .
$) <resolvent>
It follows by the sine transform of $1/sinh(pi t)$. Apply it at $x=log Delta$ to $a$. Replace both orbits in the sine by the local ones, retaining the scalar phases. This gives an approximant $X a$ to $b_u$ whose multiplier error is at most $C(1+w)e^(-c' r)/u$ in operator norm. For small times use the factor $|t|$ in #er(<orbit>) to cancel the pole. Split at a small positive multiple of $r$ and use exponential time decay above it. Since $norm((Delta+u)^(1/2) D a)_2<=sqrt(1+u) norm(D)$, #er(<best>) bounds the resolvent difference by $C(1+w)e^(-c' r) sqrt(1+u) u^(-3/2)$.

Integrate $x/(x+u)$ against $dif u/(pi sqrt(u))$ to obtain $sqrt(x)$. On $[h^(-1),h]$ with $h>=1$ the identity parts cancel and the last estimate gives a difference at most $C(1+w)e^(-c' r) sqrt(h)$. The two omitted ends cost $C h^(-1/2)$ and $C_theta exp(C w) h^(-theta/2)$, using $x/(x+u)<= (x/u)^((1+theta)/2)$ and #er(<moment>) for the upper tail. Taking $h=exp(c' r)$ yields
#eq($ norm(psi-V sqrt(rho_G))_2<= C exp(C w-c'' r) . $) <vector>

== Conditional entropy

Because $sigma$ factors across the cut of $F$, #er(<iso>) acts as the identity on $P_F R_F$ and intertwines all physical operators on $G$. Thus $omega_psi$ on $P_G R_F$ is close in trace norm to the corresponding marginal of the pure window vector $sqrt(rho_G)$, with error at most twice #er(<vector>). Taking adjoints of all amplitudes is complex conjugation followed by interchange of physical and reference spins. It fixes both positive square roots. Thus the identical comparison holds on $P_F R_G$ with the very same pure window. On $P_G$ the densities agree exactly. In the pure window the two conditional entropies in #er(<windowbound>) sum to zero. Winter’s conditional entropy continuity bound #citep("winter") on $P_F R_G$ gives #er(<windowbound>), decreasing the decay rate to absorb the binary entropy term. #qed

= Entropy change under a doubled swap <entropy>

#pf("seam") Equation #er(<localagree>) describes neighborhoods of a cut. We need the change of the entropy of an entire replica pair, whose volume can be arbitrarily large compared with the cut. Local density matrices alone need not determine this change. Here both sides of a purification are locally controlled. The pure state on a finite thermal window from #th("window") supplies upper and lower bounds that agree to high accuracy even after a gate on the central doubled sites.

== The two-copy operation

Recall the convention of #sec(<amplitudes>). A unit amplitude $Y$ has physical density $Y Y^dagger$ and reference density $(Y^dagger Y)^top$. We compare the reference matrices before transposition.

Let $m$ tend to infinity and let $B$ be an axis-aligned rectangle of side lengths $O(m)$ clipped to the open square. Write $E=partial B$ for the set of bonds crossing from $B$ to its complement. Thus $|E|=O(m)$. Along
$ H_u=H-u sum_(e in E) h_e, quad 0 <= u <= 1, $
use the thermal unitary transport $V_u$ of #th("transport") carrying $psi$ to the normalized purification $psi_u$ of the Gibbs state for $H_u$, with $V_0=I$. We use its generator in the form
$ i partial_u V_u=G_u V_u, quad G_u=sum_(e in E) sum_(r>=0) g_(e,r) (u), quad norm(g_(e,r) (u)) <= C exp(-c r). $
Each self-adjoint shell is supported on the doubled $(r+1)$-neighborhood of $e$. The constants are uniform in the volume and seam. In #er(<doubleswap>), $S_B$ exchanges both physical and reference spins in $B$. Since $psi_1$ factors across the cut, $S_B$ fixes $psi_1 ⊗ psi_1$. The comparison path starting at $psi ⊗ psi$ therefore retraces its steps after the exchange. Its net entropy change is exactly zero.

We compare the entropy *rates* on this path with those on the path starting at $Y ⊗ psi$. A volume-independent approximation by finite differences lets us control the rates using local states.

== A volume-independent estimate for a single gate

Consider any finite pure vector $v$ and self-adjoint $g$ of norm at most one acting on a set $F$ of physical spins and a set of reference spins. Write $A$ for the remaining physical system and $d$ for the Hilbert-space dimension of $F$. Put $v(t)=exp(-i t g)v$ and $f(t)=S(F | A)_(v(t))$. The marginal of $A$ is unchanged, so variation of $f$ equals variation of the full physical entropy. Uniformly for $0<h<=1/4$ we have
$ |f(t+h)+f(t-h)-2 f(t)| <= C h^2 (1+log d+log(1/h)). $
Indeed, the equal mixture of the two endpoint vector densities is within $O(h^2)$ in trace norm of the central density by integrating the double commutator twice. Its conditional entropy differs from $f(t)$ by at most the asserted bound, by Winter’s conditional entropy inequality #citep("winter"), Lemma 2. The difference between the conditional entropy of the mixture and the average of the two endpoint conditional entropies is $I(X:F | A)$ for the binary label $X$. By the chain rule and data processing this is bounded by the mutual information of the label and the entire vector ensemble. Since the endpoints are pure this equals the entropy of their mixture. The mixture has rank at most two. Its smaller eigenvalue, counting zero if the rank is one, is
$ (1 - |⟨v(t+h), v(t-h)⟩|)/2 = O(h^2). $
This gives the second-difference estimate.

Apply the estimate at $t+h/2$ to compare the forward secants of lengths $h$ and $h/2$. Summing over dyadic refinements gives
#eq($ abs((f(t+h)-f(t))/h - f'(t)) <= C h (1+log d+log(1/h)). $) <secant>
In finite dimensions the derivative exists, is linear in the generator and depends continuously on the amplitude, including at zero Schmidt values. Indeed one can use the Hermitian dilation of the amplitude matrix, whose nonzero eigenvalues occur in pairs $plus.minus s$ of singular values. The entropy is half the trace of the function $x mapsto -x^2 log(x^2)$ of this dilation. This scalar function extends to a continuously differentiable function at zero. The trace derivative formula follows by polynomial approximation of its derivative on a bounded interval and integration. The same argument gives absolute continuity and the usual chain rule almost everywhere on paths with bounded measurable generators.

Using $h=1/4$, $|f|<=log d$, and rescaling the generator gives an absolute rate bound $C(1+log d) norm(g)$. Crucially, the secant error and the rate bound use only the dimension of $F$.

== Bounding the rate by two local conditional entropies

#statement("rate")
Suppose $v$ is any pure doubled state and $w$ is the canonical thermal vector of a bounded finite-range Hamiltonian, possibly with a fixed number of replicas. Let $g$ be a self-adjoint contraction on the doubled sites of a fixed $F$, put $G=F[r]$, and write $z$ for the trace norm distance between the doubled marginals of $v,w$ on $G$. For $0<h<=1/4$ their physical entropy rates under $g$ differ by at most
#eq($
 C_F h (1+log(1/h)) + C_F (sqrt(z)+e^(-c r))/h .
$) <ratebound>
Here $C_F$ depends on an upper bound on $abs(F)$ and the interaction parameters, uniformly in all other data.

#pf("rate") In either pure state before and after the gate $exp(-i h g)$, strong subadditivity and purity give
#eq($
 -S(P_F | R_G) <= S(P_F | P_(F^c)) <= S(P_F | P_(G ∖ F)).
$) <sandwich>
The left expression uses only $P_F R_G$, the right only $P_G$. In order to evaluate them *after* the gate, their respective input marginals on $P_F R_G$ and $P_G R_F$ suffice. Each of these contains the entire gate. By #er(<vector>) and the concluding comparison in #sec(<window>), both input marginals of $w$ are within $C_F exp(-c r)$ of the corresponding ones for the same pure vector $sqrt(rho_G)$ of the window. Those of $v$ have at most the additional error $z$.

In that pure window the two outer expressions agree exactly, both before and after the gate. Conditional entropy continuity #citep("winter") with fixed first dimension therefore bounds the difference of the middle expressions between $v$ and $w$ at each endpoint by $C_F (sqrt(z)+exp(-c' r))$. Divide the endpoint errors by $h$ and apply #er(<secant>) twice. This proves #er(<ratebound>). We will also use the explicit size dependence. Write $a=1+abs(F)$. The first coefficient is at most $C a$. In the second term one may use $C a (sqrt(z)+exp(C a-c' r))$ for the numerator. Indeed the window error is $C exp(C a-c r)$ by bounded interaction strength, and the conditional entropy continuity bound for error $x$ is at most $C a sqrt(x)$. #qed

== Summing along the cut and reversing the transport

*Conclusion of the proof of #th("seam").* Write $W=w(m)$ as in #sec(<mainproof>) and take $j=ceil((log W)^2)$. Compare the path starting at $Y⊗psi$ to the one from $psi⊗psi$. The latter is the exact product of the two thermal vectors at the current cut parameter, including on the reverse path. Truncate only the former trajectory if desired. The Duhamel difference of its truncated and full unitaries is at most $C m exp(-c b m/4)$ at every intermediate time, by summing the shell norms. This is used only to compare local states.

Retain generator radii $r<=j$ when estimating rates. Each gate fits in a doubled ball $F$ with $a=1+abs(F)<=C(1+j)^2$, including both replicas. Enlarge it by $u=ceil((log W)^6)$. A unit test on the enlargement, pulled back through any initial portion of the full operation, has error at most $C(1+l)^C exp(-c l/4)$ on truncation to $D_(l-R_0) (e)$. Apply #th("transport") successively with part of the buffer, observing that the doubled swap itself preserves spatial supports when both replicas are included. This error decreases faster than any inverse power of $W$. Thus for the enlarged neighborhoods the sum of their trace norm discrepancies $z_e$, divided by $m$, is $O(W^(-gamma_⋆))$ uniformly over times and retained radii by #er(<localagree>).

Now use #th("rate") with enlargement $u$ and $h=W^(-gamma_⋆/8)$ on each gate rescaled to norm one. The mean of $sqrt(z_e)$ with the same normalization is $O(W^(-gamma_⋆/2))$ by Cauchy–Schwarz. Also $exp(C a-c' u)$ is smaller than every inverse power of $W$. Summing over $r<=j$ costs only a polynomial in $log W$. For $r>j$ the absolute rate per anchor is bounded by $C(1+r)^2 exp(-c r)$ from #er(<secant>) and the shell norms. The tail again beats all powers of $W$. Integrating gives a difference of physical entropy changes $O(m W^(-gamma_⋆/20))$. The doubled swap itself exchanges physical and reference systems separately and costs zero. The thermal trajectory returns to its initial vector. By purity the same entropy estimate holds on the reference side.

For energy put $H_u^((2))$, $G_u^((2))$ for sums over both replicas, using the actual path generator for each trajectory. In the forward direction,
$ dif/(dif u) ⟨H_u^((2))⟩ = ⟨partial_u H_u^((2))+i[G_u^((2)),H_u^((2))]⟩ . $
The signs reverse on return. Each commutator shell costs at most $C(1+r)^2 exp(-c r)$ since only interacting bonds meeting the support enter. For $r<=j$ the discrepancies just proved control its expectation. Larger shells have summable tails, including any omitted generators. The cut Hamiltonian is invariant at the instant of exchange. The estimate also applies to its transpose on the references. The Gibbs formula proves #er(<entropychange>). The truncated operation acts entirely inside the two copies of $C$, as required in #er(<cancellation>). #qed

= Resetting a whole tile <reset>

We have compared dissipation with the expected number of defects. To bound mixing from arbitrary initial states we must also control their entropy. For any unit amplitude define $cal(F)(Y)=D(Y Y^dagger parallel rho)$ and let $n=N+2$, $l=ceil(log n)$. Partition both coordinates into intervals with lengths from $l$ through $2l$, absorbing short remainders. If $L<l$ use a single tile. For the resulting partition $cal(T)$ put $M=sum_(T in cal(T)) Q_T$. In the transported Bell basis $M$ counts tiles with at least one defect. In particular
#eq($ 1-|psi⟩⟨psi| <= M <= cal(N)_U <= 4 l^2 M . $) <order>

== A local reset on a doubled tile

Fix $T in cal(T)$. Choose a product Bell basis $|j⟩$ on $T$ with $|0⟩=Omega_T$. Consider the Kraus operators on doubled sites
#eq($
 A_j=U (|0⟩⟨j| ⊗ 1_(T^c)) U^dagger, quad
 cal(R)_T (omega)=sum_j A_j omega A_j^dagger .
$) <kraus>
Thus $sum_j A_j^dagger A_j=1$ and $A_0=1-Q_T$. For $p_j=norm(A_j Y)_2^2>0$ let $Y_j=A_j Y/sqrt(p_j)$. A reset has the cost
#eq($ Phi_T (Y)=cal(F)(Y)-sum_j p_j cal(F)(Y_j) . $) <cost>
We omit zero probabilities. The map is a proof device on the enlarged Hilbert space. It need not define a physical update on the Gibbs state.

#statement("reset")
There is a constant $b$ such that, for every tile and every unit vector,
#eq($
 Phi_T (Y)<= C l^2 ⟨Y,Q_(T[ceil(b l)]) Y⟩+C n^(-4).
$) <tilebound>

#pf("reset") We make all errors uniform in $T$ and $Y$. Take $eta=n^(-30)$. We first show that there is a Hermitian doubled operator $B_T$ on a window $G=T[O(l)]$ with
#eq($
 Phi_T (Y)<=⟨Y,B_T Y⟩, quad norm(B_T)<= C l^2, quad
 0<=⟨psi,B_T psi⟩<=C n^(-24).
$) <major>
In the proof rounded enlargements may be clipped to the sample. They are rectangles. Constants in the radii can be increased throughout.

== One approximation for the full reset

Attach an auxiliary copy of the doubled tile in its Bell vacuum. Swap the original and auxiliary tile and then trace out the auxiliary copy. Conjugating the swap by $U$ on the system gives the Stinespring unitary for #er(<kraus>). To see directly that its locality estimate is independent of the ancillary dimension, write it as a product of $|T|$ dressed one-site swaps. Each bare swap is a sum of a fixed number of products of system and auxiliary matrix units. Approximate its dressed version within $C e^(-a r)$ on the corresponding doubled ball and the auxiliary site. Taking the polar unitary at most doubles this error when it is small. Multiply these approximations in a fixed order. Their unitary product is within $C |T| e^(-a r)$ of the exact dilation by telescoping. With $r=ceil(c_1 l)$ and $c_1$ sufficiently large the resulting channel $cal(R)'_T$ acts on doubled $F=T[r]$ and satisfies
#eq($
 norm(cal(R)_T (omega)-cal(R)'_T (omega))_1<=eta
$) <channel>
for every input state. This single estimate avoids summing errors over $4^(abs(T))$ labels.

== From conditional entropies to a linear bound

Put $omega=omega_Y$, $omega'=cal(R)'_T (omega)$, $G=F[ceil(c_2 l)]$ and $B=G ∖ F$. Concavity bounds the average of the physical entropies of the $Y_j$ from above by the physical entropy after forgetting the outcome. Substituting $omega'$ for the exact forgotten state introduces at most $C N eta+C h_2 (eta)$ error in energy and entropy together, by #er(<channel>), the global Hamiltonian norm bound and entropy continuity. Here $h_2$ is binary entropy with natural logarithms.

The exterior $P_(F^c)$ is unchanged by $cal(R)'_T$. Since the input is pure, $S(P)_omega=S(P_(F^c))_omega-S(P_F|R_Lambda)_omega$. Expand the output entropy by the chain rule and use strong subadditivity in both terms. With $H$ acting on the physical copy this gives
#eq($
 Phi_T (Y) <= & beta tr omega (H-(cal(R)'_T)^* (H))
 + C N eta+C h_2 (eta) \
 & + S(P_F|P_B)_(omega') + S(P_F|R_G)_omega .
$) <charge>
Only terms meeting $F$ remain in the energy difference. The corresponding operator is supported in $G$ if $c_2$ is large enough, and its norm is $O(l^2)$.

On input $psi$ the exact reset fixes the vector state. Thus #er(<channel>) and entropy continuity allow us to evaluate the right side at $omega'=omega_psi$ up to $C N eta+C h_2 (eta)$. The crossing strength of $F$ is $O(l)$ even if $F$ meets the boundary, because only a fixed-width strip about the boundary of a rectangle contributes. With $c_2$ sufficiently large, #th("window") bounds the entropy sum by $C n^(-26)$. The linear and constant terms in #er(<charge>) are therefore compatible with #er(<major>).

For either conditional entropy $S(D|E)$ in #er(<charge>), let $tau$ denote its joint density at the vacuum input, including the approximate channel in the first term. Set $theta=(1-eta) tau+eta 1/d_(D E)$ with $d_(D E)$ the joint dimension. Data processing under partial trace implies
#eq($
 S(D|E)_xi <= tr xi (1_D ⊗ log theta_E-log theta)
$) <tangent>
for any joint density $xi$. At $tau$ the slack is at most $D(tau parallel theta)<=-log(1-eta)$ by operator monotonicity. The operator norm on the right is at most $2 log(d_(D E)/eta)=O(l^2)$ because $|G|=O(l^2)$. Pull the first linear test through the adjoint channel and include the other terms of #er(<charge>). This constructs $B_T$ in #er(<major>). Its vacuum expectation is nonnegative since $Phi_T (psi)=0$.

== Why the vacuum column is small

For every unit $Y$ the global bound
#eq($
 cal(F)(Y)<= C n (1-abs(⟨psi,Y⟩)^2)
$) <rough>
holds. For instance, with $sigma=Y Y^dagger$ use
$ p log(p/q)-p+q<=C(1+log(1/q))(sqrt(p)-sqrt(q))^2 $
for $0<=p<=1$, $0<q<=1$. After division by $q$, the ratio to the squared difference is bounded for $p/q<=4$ and at most $C(1+log(1/q))$ above it. Sum in eigenbases of $sigma,rho$ weighted by squared overlaps and use $-log lambda_min (rho)<=C n$. This gives $C n norm(sqrt(sigma)-psi)_2^2$. By polar decomposition and Schatten Hölder
$ abs(⟨psi,Y⟩)<=norm(sqrt(sigma) psi)_1<=sqrt(tr(sqrt(sigma) psi)) . $
For the last inequality use the three factors $sigma^(1/4)$, $sigma^(1/4) rho^(1/4)$ and $rho^(1/4)$ with exponents $4,2,4$. This proves #er(<rough>).

Since $A_0 psi=psi$ and $A_0$ is a projection,
$ sum_j p_j abs(⟨psi,Y_j⟩)^2 >= abs(⟨psi,Y⟩)^2 . $
Use #er(<rough>) on the outputs and nonnegativity of the input cost. Then #er(<major>) gives
$ B'_T=B_T+C n (1-|psi⟩⟨psi|)>=0 . $
Consequently
#eq($
 norm(B_T psi)^2=norm(B'_T psi)^2<=norm(B'_T) ⟨psi,B'_T psi⟩<= C n^(-23) .
$) <column>
A small diagonal element alone would not give the needed estimate on this column.

Approximate $U^dagger B_T U$ by a Hermitian $b_T$ supported on $W=T[ceil(b l)]$ to error at most $n^(-10)$ by increasing $b$. Let $Pi_W$ project onto the product Bell vacuum throughout $W$. Local support gives
$ norm(b_T Pi_W)=norm(b_T Omega)<= C n^(-10) $
by #er(<column>). Remove the row and column of $Pi_W$ from $b_T$. This costs at most $3 norm(b_T Pi_W)$ in norm, and the remaining operator is bounded above by $C l^2 (1-Pi_W)$. Conjugating back proves #er(<tilebound>). #qed

== Summing the reset estimates <sum>

#statement("rough")
At a single fixed temperature, exponential locality of the preparation implies, for every unit amplitude,
#eq($ cal(F)(Y)<= C log^2 (n) ⟨Y,cal(N)_U Y⟩+ C n^(-3) . $) <roughentropy>

#pf("rough") Reset successive tiles in any fixed order, retaining a pure branch at each step. The costs #er(<cost>) telescope in expectation. At the end every branch of nonzero probability equals $psi$ up to phase. Thus the total expected cost is exactly $cal(F)(Y)$.

For every set $D$, $cal(R)_T^* (Q_D)=Q_(D ∖ T)<= Q_D$, with the empty-set projection zero. Indeed in the input Bell coordinates the reset puts the vacuum on $T$ and leaves all labels outside untouched. Therefore each expected projection in #th("reset") is at most its initial value. For $W_T=T[ceil(b l)]$,
#eq($ Q_(W_T)<=sum_(S in cal(T): S inter W_T != emptyset) Q_S, quad
 sum_(T in cal(T)) Q_(W_T)<= C_b M . $) <overlap>
The first bound is the union bound in the common eigenbasis. The second uses the bounded number of tiles within $O(l)$ of each tile. There are at most $N$ resets. We conclude
#eq($ cal(F)(Y)<= C l^2 ⟨Y,M Y⟩+ C n^(-3) . $) <add>

This implies #er(<roughentropy>) by #er(<order>). #qed

The additive error is useful here because the first mixing stage only needs to reach constant error. The gap controls the final approach to equilibrium.

= From the comparison to mixing and entropy <mixing>

We first obtain a polylogarithmic mixing estimate directly from #th("rough"). We then verify a general logarithmic Sobolev criterion to remove the extra two powers of the logarithm. A second derivation controls entropy for arbitrary matrix amplitudes. We finish with the tensor-power argument for the modified logarithmic Sobolev inequality and a matching lower bound on mixing time.

== A direct mixing argument

Let $T_t$ be the Heisenberg semigroup, $sigma_t=T_(t,*) sigma_0$ the evolved density for any initial state, $X_t=rho^(-1\/4) sigma_t rho^(-1\/4)$, $m_t=norm(X_t)_2^2$, and $Y_t=X_t/sqrt(m_t)$. Detailed balance gives $X_t=e^(-t K) X_0$, and $⟨psi,X_t⟩=1$. Consequently
#eq($
 log m_t=-2 log tr(Y_t psi) <= D(Y_t^2 parallel rho), quad
 -partial_t log m_t=2 ⟨Y_t,K Y_t⟩ .
$) <diss>
For the inequality use eigenbases of $Y_t^2$ and $rho$ with eigenvalues $p_i,q_j$. Give pairs with $p_i>0$ probability $p_i abs(⟨i|j⟩)^2$ and apply Jensen's inequality for $-2 log$ to $sqrt(q_j/p_i)$.

By #er(<roughentropy>) and the lower comparison in #er(<form>),
#eq($ -partial_t log m_t >= (log m_t-C n^(-3))/(C' log^2 n) . $) <diff>
The initial value satisfies $log m_0<=-log lambda_min (rho)<=C N$. By Hölder,
$ norm(sigma_t-rho)_1<=norm(X_t-psi)_2=sqrt(m_t-1) . $
Integration gives $log m_t<=C n^(-3)+C N exp(-c frac(t,log^2 n))$. For sufficiently large $n$, a time of order $log^3 n$ therefore makes $m_t-1<=1/16$. For bounded $n$ the gap suffices after increasing the constant. The component $X_t-psi$ then decays at the gap rate. In particular
#eq($ t_"mix" (epsilon)<=C(log^3 (2+N)+log(1/epsilon)). $) <direct>
This conclusion needs the preparation and the lower comparison at the selected temperature only. For later use, the time giving error $1/4$ also contracts trace norm on traceless Hermitian inputs by a factor at most $1/4$, by decomposing them into positive and negative parts. This estimate can be iterated.

== Comparing two acceptance functions

For the sharper estimate use the Gaussian sampler of Chen, Ding and Lu #citep("cdl"), equation (3.5). Throughout $0<=s<=beta$ use dimensionless frequency $z=s omega$ and inverse temperature one with Hamiltonian $s H$. At zero this specifies the extension by continuity. Denote by $K_(M,s)$ the onsite parent with $gamma_M (z)=min{1,exp(-z-1/2)}$ and by $K_(G,s)$ its counterpart with $gamma_G (z)=exp(-(z+1)^2/2)$. Their filter is identical. Both weights obey $gamma(-z-1)=e^(z+1/2) gamma(z)$, so #er(<row>) applies to each with the corresponding coherent correction. Put $rho_s=e^(-s H)/Z_s$, $psi_s=sqrt(rho_s)$, and $Q_(s,x)=U_s q_x U_s^dagger$.

We claim, with constants uniform in $s$,
#eq($ c_1 cal(N)_(U_s) <= c_2 K_(M,s) <= K_(G,s) <= K_(M,s) . $) <gauss>
Uniformity follows by applying the entire comparison proof at the fixed inverse temperature $beta$ with couplings $s J_e/beta$ in #er(<model>). In these units the energy filter, acceptance and normalization reduce to the same dimensionless formulas, including at $s=0$. One may use the temperature preparation of #th("transport") restricted to the interval ending at $s$. The first inequality follows from #sec(<absorbsite>), the last from $gamma_G<=gamma_M$. On any fixed $abs(z)<=R$ the ratio $gamma_G/gamma_M$ is bounded below. It suffices to absorb the Metropolis tail $abs(z)>R$ into half its total form.

The discarded positive term at each site has norm $O(R^(-2))$. Indeed the second frequency moment is bounded by Plancherel with one time derivative of the filtered Pauli orbit. The derivative costs at most $s norm([H,P])$ in addition to the Gaussian derivative. For the mirror use the unit shift in #er(<shift>) and $gamma_M (z)e^(z+1/2)<=1$. Each tail annihilates $psi_s$ and has uniform exponential spatial localization by the unweighted truncation argument in #th("rows"). In product coordinates its vacuum compression increments as in #er(<tails>) thus have norm at most $C min{R^(-2),e^(-a r)}$. The sum of the discarded terms is bounded by
$ C sum_(r>=0) (2r+1)^2 min{R^(-2),e^(-a r)} cal(N)_(U_s) . $
The scalar tends to zero. Taking $R$ sufficiently large proves #er(<gauss>).

== Local mixing for the Gaussian dynamics

The direct argument through #er(<direct>) now works uniformly in $s$ for $K_(G,s)$. In the remainder of this section $T_t$ denotes this Gaussian semigroup and $rho=rho_s$.

We need this bound for only one local observable at a time. Enclose the bond $e$ in an open square of side $O(1+R)$ with $R=ceil((1+t)^2)$, at distance at least $R$ from every new cut. Move the square against an existing open boundary when necessary. If the original side is too small, say $L<4R+8R_0$, use the whole system. Cut bonds to the complement and denote the cut dynamics by $T'_t$. Uniformly in the exterior volume,
#eq($ norm(T_t (h_e)-T'_t (h_e))<= C norm(h_e) exp(v t-c R). $) <dynloc>

We recall the locality argument to make volume independence explicit. The CKG terms, ordered by their root $x$, telescope into maps $M_(x,r)$ supported on radius-$r$ balls, killing the identity and of completely bounded norm $<=C e^(-a r)$. The truncation is by restricting the Hamiltonian to that ball. Here are details for this locality assertion. Work with the dimensionless Hamiltonian $D=s H$. For one seed let $L_0=integral J_z^dagger J_z dif z$. For either acceptance, Plancherel on each vector applied to the column $xi mapsto (J_z xi)_z$ gives a uniform bound into the space of square-integrable vectors. The difference from the column defined by the truncated Hamiltonian has norm $C exp(-c r)$ or less. Indeed discard the acceptance weight, bounded by one, and apply Plancherel to the difference of the Gaussian-weighted Pauli orbits. Split at times a small multiple of $r$ and use finite-range propagation for the shorter times. This also works with any spectator. The jump map is compression of $F ⊗ I$ by the column and its adjoint. The same completely bounded error estimate therefore holds for this map and, by evaluation on the identity, for $L_0$.

The coherent correction, up to a scalar, is $i/2 tanh(("ad"_D)/4) L_0$. This follows by requiring $e^(-D/4) (L_0/2-i B_P) e^(D/4)$ to be Hermitian in the energy basis. Use
$ tanh(x/4)=4 integral_0^infinity sin(t x)/sinh(2 pi t) dif t. $
The difference of the two oppositely translated $L_0$ terms is bounded by $C t$ for short times, also in any truncated ball. Indeed $norm([D,L_0])$ is uniformly bounded by the same column estimate with one Pauli differentiated. The error in either translation is bounded by $C exp(v t-c r)$ by first restricting $L_0$ to half the radius. Interpolate the small-time bounds by their geometric mean to control the pole at zero, and use exponential kernel decay after a sufficiently small positive multiple of $r$. This proves the claimed exponential truncation estimate. A cut can change a shell only if its ball meets a changed bond.

For the oscillations $d_y (F)=sup_(V_y) norm([F,V_y])$ over onsite unitaries, Duhamel and unital contractivity give $d(T'_u F)<=e^(u A)d(F)$ entrywise. Here $A_(y z)$ is four times the sum of the cut shell norms over balls containing both $y,z$. Indeed commute the onsite derivation through the evolution, subtract from $F$ its average over the shell’s ball in each commutator and use the sum of oscillations there. Bounded exponentially weighted row sums give $d_y (T'_u h_e)<=C norm(h_e) exp(v u-a' d(y,e))$. Apply Duhamel to the difference in #er(<dynloc>). A contributing radius-$r$ ball containing $y$ has $2r+d(y,e)>=R-2R_0$. Bounding each map on the evolved test by its norm times the sum of the oscillations in the ball, one can extract $exp(-c R)$ while retaining exponential summability in both $r$ and $d(y,e)$. Polynomial ball growth absorbs the counts of possible roots. Integration gives #er(<dynloc>).

On the small square the cut evolution is within $C norm(h_e) exp(-c t/(log(2+t))^3)$ of its stationary scalar by the trace norm estimate. The full equilibrium expectation of $T_t (h_e)$ is $tr(rho h_e)$, so taking this expectation controls the difference of the two stationary scalars by the same total error. We obtain for every fixed $nu$,
#eq($ norm(T_t (h_e)-tr(rho h_e) 1)<= C_nu norm(h_e)(1+t)^(-nu). $) <rapid>

== Applying the general logarithmic Sobolev criterion

We apply Theorem 6.6 of #citep("cdl"). The open square has spatial dimension two, range at most $2R_0$ in graph distance and $sup_x sum_(e ∋ x) norm(h_e)<=3J(2R_0+1)^2$. Thus its hypothesis (3.3) holds with one qubit per site. Equations (3.5)–(3.10) there have the normalization of #er(<gauss>). If balls use lattice graph distance, enlarge the half-ball by a maximum-coordinate radius $floor(r/5)$ for large $r$ to stay within the full ball.

+ Condition 5.4 is #er(<rapid>) with $nu=56$.
+ In Condition 6.4 take $a_(s,z)=Q_(s,z)$. The sum is dominated by $C K_(G,s)$ by #er(<gauss>). The sum over any ball has gap one. After undoing $U_s$, any kernel vector is exactly the Bell vacuum throughout that ball. For a positive contraction in the half-ball, approximate its conjugate by a test in the ball using the preparation estimate. The difference of its expectations in a kernel vector and $psi_s$ is at most $C(1+r)^4 e^(-c r)$. Thus the domination constant can be one and we may take $a=1$, $b=6$.
+ Proposition 6.5 gives Condition 6.3 with $p_0=6$, since $min{p_0,b}>d+a$. Also $56>p_0+9d+12$.

In the vector notation of that work’s Section 4.2 the conclusion is $D(Y^2 parallel rho)<=C ⟨Y,K_(G,beta) Y⟩$ for positive unit amplitudes, extending to singular $Y$ by continuity. Combining #er(<gauss>) with the upper form bound proves the entropy assertion of #er(<form>). With the sharp inequality the Metropolis version of #er(<diff>) has a constant denominator and zero additive error. Integrating from $log m_0<=C N$ until $log m_t<=log(1+epsilon^2)$ proves the upper bound in #er(<mixbound>).

== A stronger entropy estimate along the same path <poq>

We give a second derivation. It keeps the Poisson equation and two-frequency calculation of Chen, Ding and Lu #citep("cdl"), §§5–6 and Appendix C, but compares the resulting transport directly to the Bell projections. In particular it does not require an estimate on the derivative of the energy of the sampler. The calculation will also give a stronger statement. For *every* unit matrix amplitude $Y$,
#eq($
 D(Y Y^dagger parallel rho)+D(Y^dagger Y parallel rho)<=C ⟨Y,K Y⟩ .
$) <strongls>
Both entropies are on the system. We deal with an idle memory separately in #sec(<untouched>).

*The tracial starting point.* Write $d_0=2^N$ and use the normalized trace $tau=tr/d_0$ and its Schatten norms for this paragraph. In product coordinates $cal(N)_0$ counts the nonidentity factors of a Pauli word. The channel $P_t=e^(-t cal(N)_0)$ satisfies $norm(P_(log 3) A)_(4,tau)<=norm(A)_(2,tau)$. To see this expand $A$ in Pauli words indexed by $v in bb(F)_2^(2N)$ with coefficients $a_v$. Multiplication adds indices up to phase. The fourth-power trace retains only quadruples of zero index sum. Bounding each coefficient by its modulus and using $3^(-"wt"(v))<=3^(-|v|/2)$, where $"wt"$ counts nonidentity sites and $|v|$ counts bits, bounds it by the fourth moment of
$ sum_v 3^(-|v|/2) abs(a_v) chi_v $
on independent fair signs, with $chi_v$ their indicated product. That moment is at most $(sum_v abs(a_v)^2)^2$ by induction. Indeed split at the last sign as $g+epsilon h/sqrt(3)$, average the fourth power and use Cauchy–Schwarz to bound the result by $(norm(g)_4^2+norm(h)_4^2)^2$.

For $0<=z<=1$, interpolation gives $norm(P_(z log 3) A)_(p,tau)<=norm(A)_(2,tau)$ with $1/p=1/2-z/4$. For clarity, on the two boundary lines of the strip the additional imaginary evolution is isometric on $L_2$. For a dual test $V abs(B)$ in polar form with conjugate exponent $p'$ and unit norm, pair the analytic family at $w$ with $abs(B)^(p'(1/2+w/4)) V^dagger$. This has dual norm one on each line. Apply the three-lines theorem and take the supremum. Differentiate at zero for $A=sqrt(d_0) X$, $norm(X)_2=1$ in the original Hilbert–Schmidt norm. The derivative in $p$ is $tau(A^dagger A log(A^dagger A))/4$, while the channel derivative is $-(log 3) tau(A^dagger cal(N)_0 A)$. Singular matrices follow by continuity. Thus in the original norms
#eq($
 D(X X^dagger parallel I/d_0)<=4 log(3) ⟨X,cal(N)_0 X⟩ .
$) <tracial>

*The flow.* Keep the dimensionless Gaussian generator $cal(L)_s$ and parent $K_s=K_(G,s)$ for $s H$, $0<=s<=beta$. Put $M=log psi_s$, $cal(I)=cal(I)_(rho_s)$, and denote the commutator map of $M$ by $op("ad")_M$. Then
$
 C_s=partial_s M=-(H-tr(rho_s H)I)/2, quad
 R_s=integral_0^infinity e^(t cal(L)_s) C_s dif t, quad
 f_s=op("sech")(op("ad")_M/2) R_s .
$
By #er(<rapid>) the integral exists bond by bond and $-cal(L)_s R_s=C_s$. Define $N_f (Y)=(f_s Y+Y f_s)/2$ and
#eq($ G_s=[N_f,-K_s], quad partial_s W_s=G_s W_s, quad W_0=1 . $) <poiflow>
The generator is skew-adjoint and preserves adjoints. In the energy basis $N_f psi_s=cal(I)(R_s)$. Hence
$
 G_s psi_s=K_s cal(I)(R_s)=cal(I)(C_s)=partial_s psi_s,
$
using commutation of $H$ and $rho_s$ in the last equality. Thus $W_s$ is a unitary taking $Omega$ to $psi_s$.

In what follows a term has _rapid decay_ about a site if it is a sum of terms on balls of integer radii $r$ there of norms at most $C_p (1+r)^(-p)$ for each $p$. The integral defining $R_s$ has a term with rapid decay per bond, uniformly in $s$. Indeed for its time tail beyond a small multiple of $r$ use #er(<rapid>) with arbitrarily large exponent. For earlier times use the spatial truncation argument of #er(<dynloc>). This also proves continuity by dominated convergence. Each $f_s$ and each $e^(±op("ad")_M/2) f_s$ has the same type of expansion. For the latter use the multipliers $1±tanh(u/2)$, with the sine kernel of #sec(<mixing>) rescaled. For $f_s$ itself use the exponentially decreasing Fourier kernel of the hyperbolic secant. A commutator with $H$ costs at most a polynomial in support radius, which controls the sine kernel at the origin.

The Gaussian parent has the form
$ -K_s (Y)=2 sum_V V Y V-1/2 {A,Y}. $
For a jump $J_z$ in dimensionless units take as Hermitian $V$ the real and imaginary operator parts of $e^(op("ad")_M/2) J_z^dagger$ divided by $sqrt(2)$, summing over all seeds and integrating over $z$. Indeed the jump map is self-adjoint, so we can average it with its adjoint. The drift $A$ is a sum of terms exponentially localized per site by the two unmixed squares of #er(<row>). Each $V$ and each $e^(±op("ad")_M/2) V$ has exponential localization at its seed with prefactor $C exp(-c z^2)$. Multiplication by a fixed exponential in the Bohr frequency shifts a Gaussian center by a constant and costs at most $C exp(C abs(z))$, absorbed by the Gaussian acceptance. Direct expansion gives
#eq($
 G_s (Y)=[[A,f_s]/4,Y]+sum_V (V Y B_V-B_V Y V), quad B_V=[V,f_s].
$) <poipairs>
Thus $G_s$ has rapid decay per site. So do $B_V$ and its two translates by $e^(±op("ad")_M/2)$ at the seed of $V$, with the same Gaussian frequency bound. Indeed after applying either translate expand the commutator in shells. Intersection is necessary for a nonzero term, so the sum over centers costs only a polynomial in the two radii. Terms of the generator may be made skew-adjoint shell by shell.

*Counting excitations.* A bounded-time evolution generated by these shells is local with rapid decay, in either direction. Explicitly a contraction on a radius-$l$ ball can be approximated on its radius-$r$ enlargement to within $C_p (1+l)^C (1+r)^(-p)$ for any $p$. This follows as at the end of #sec(<transport>), now with arbitrarily high polynomial weights #citep("lr"). If $T$ has rapid decay at $x$ and $T psi_s=0$, it follows that
#eq($
 norm(T W_s X)_2^2<=C_q sum_y (1+d(x,y))^(-q) norm(q_y X)_2^2
$) <rowaction>
for any fixed $q>2$. In fact telescope vacuum compressions of $W_s^dagger T W_s$ as in #er(<tails>). Each radius-$r$ increment has right factor $P_(D_r (x))$ and its norm decays rapidly. Its action on $X$ is bounded by this norm times the square root of the sum of $norm(q_y X)_2^2$ on the ball. Pay $(1+r)^(q/2)$ to insert the weights and sum. This proof includes arbitrary spectators, and a common factor on the bounds for $T$ enters squared on the right.

The same argument with $U_s$ in place of $W_s$ and $T=W_s q_x W_s^dagger$ gives, after summing over sites,
#eq($
 W_s cal(N)_0 W_s^dagger<=C cal(N)_(U_s).
$) <flowcmp>
Here $U_s$ is the preparation used in #er(<gauss>).

*Differentiating the entropy.* Let $Y_s=W_s X$ for a unit Hermitian $X$, possibly amplified by an extra system on which the maps act trivially. Suppress $s$ on the amplitude. We bound the derivative of
$ cal(A)_s (Y)=tr Y^2 log Y^2 -2 tr Y^2 M, $
with identity extensions understood. The derivative is continuous even at zero eigenvalues since $v^2 log v^2$ is continuously differentiable there. It is linear in $G_s$ when we use $dot(Y)=G_s (Y)$ and $dot(M)="d" log_(psi_s) (G_s psi_s)$, the differential of the logarithm at $psi_s$. The first term of #er(<poipairs>) implements simultaneous conjugation of $Y$ and $psi_s$, so contributes zero. Consider one pair $V Y B-B Y V$ and its corresponding tangent on $psi_s$. Decompose $V,B$ by the frequencies $a,b$ of $op("ad")_M$. Use a $Y$ eigenbasis with eigenvalues $v,w$ at indices $i,j$. The coefficient on $(V_a)_(i j) (B_b)_(j i)$ is
#eq($
 4 v w log abs(v/w)-2(a-b)v w
 -2 frac(a+b,1-e^(-(a+b))) (e^(-a) v^2-e^(-b) w^2).
$) <pairmult>
The first term follows by cyclicity, the second by commuting through $M$. For the last use $V_a psi_s=e^(-a) psi_s V_a$. The differential on $psi_s V_a B_b$ multiplies $V_a B_b$ by $(a+b)/(1-e^(-(a+b)))$, by the divided difference of $log$. The reverse product works identically.

For $v w!=0$, set $l=log abs(v/w)$ and take $f_+ (u)=u coth(u/2)$ for equal signs, $f_- (u)=u tanh(u/2)$ for opposite signs. The coefficient factors as
$
 (e^(a/2) w-e^(-a/2) v)(e^(b/2) v-e^(-b/2) w) Theta(a,b;v,w), \
 Theta=frac(a+b,sinh((a+b)/2)) integral_0^1 f'_± (l-(1-t)a+t b) dif t .
$
This is the two-frequency identity of #citep("cdl"), Appendix C.2. To check it, the numerator after integrating is $f_± (l+b)-f_± (l-a)$ over $sinh((a+b)/2)$. Expand the hyperbolic functions by exponentials and multiply by the two factors. Use limits at removable singularities. All derivatives of $Theta$ in $a,b$, including order zero, are bounded uniformly in $v,w$, since the positive order derivatives of both $f_±$ are bounded.

Divide $Theta$ by $(1+a^2)(1+b^2)$ and take the inverse Fourier transform in $a,b$. Its kernel is bounded by $C_p (1+abs(t))^(-p) (1+abs(u))^(-p)$ for each $p$, by integration by parts. Thus the two factors act in the $Y$ basis as entries $(i,j),(j,i)$ of the two rows
$
 cal(B)_(V,t) (Y)&=(e^(op("ad")_M/2) V(t))Y-Y(e^(-op("ad")_M/2)V(t)), \
 V(t)&=e^(i t M) (1+op("ad")_M^2)(V) e^(-i t M)
$
and the corresponding row for $B,u$. Both kill $psi_s$. Both have rapid decay at the same seed $x$, with prefactor $C_p e^(-c z^2)$ times a polynomial in the respective time for each fixed decay order. Indeed a fixed number of Hamiltonian commutators costs polynomial volume, and real-time propagation enlarges radii by at most $C(1+abs(t))$ up to an exponential tail. Use #er(<rowaction>) and Cauchy–Schwarz in $i,j$ for the product of the two rows. The kernel bounds are uniform in $v,w$, even though the kernel is entry dependent. Choosing $p$ large and integrating in $t,u,z$ bounds the contribution at $x$ by the right side of #er(<rowaction>). This reasoning for invertible $Y$ extends by continuity in each finite system. Summing over sites and integrating in $s$ proves
#eq($
 abs(cal(A)_beta (W_beta X)-cal(A)_0 (X))<= C ⟨X,cal(N)_0 X⟩ .
$) <pathcost>

*Returning to arbitrary matrices.* For a general unit $X$ use the Hermitian amplitude $2^(-1/2) mat(0,X;X^dagger,0)$ with a two-dimensional flag. The flow respects adjoints, so the evolved amplitude has the same block form with $Y=W_beta X$. Its functional equals the mean of the two entropies in #er(<strongls>) minus $log 2$. The flag contributes the same constant at zero. At zero the two entropies agree, so #er(<tracial>) bounds the mean by $4 log(3) ⟨X,cal(N)_0 X⟩$. The excitation cost of the flagged matrix is the same as that of $X$. Use #er(<pathcost>), #er(<flowcmp>) and #er(<gauss>) to prove #er(<strongls>). This derivation used the preliminary relaxation estimate but did not use the sharp conclusion of Theorem 6.6 of #citep("cdl").

== From copies of the square to the modified logarithmic Sobolev inequality <tensorize>

Let $Phi_t=T_(t,*)$. The preceding proof gives a number $kappa>0$ independent of the layout such that
#eq($
 tilde(D)_2 (Phi_t (sigma) parallel rho) <= e^(-kappa t) tilde(D)_2 (sigma parallel rho),
 quad tilde(D)_2 (sigma parallel rho)= log norm(rho^(-1/4) sigma rho^(-1/4))_2^2 .
$) <renyicontraction>
We now apply the tensor-power principle of #citep("cdl"), Theorem 3.3 and Corollary 7.1. The use of arbitrarily inhomogeneous couplings is convenient here even for a homogeneous target.

Fix a square and a positive integer $m$. Place $m$ identical copies in a square of side $L ceil(sqrt(m))$. Set every bond outside their separate edge sets to zero. For a seed in one copy the Bohr filter is its own filter tensored with identities, since the Hamiltonians of other copies commute with it. The same is true of the correction by the formula above. The stationary state is a product. Fill unused sites with their stationary densities and use any joint initial state on the $m$ copies. We obtain #er(<renyicontraction>) for $Phi_t^(⊗ m)$ and $rho^(⊗ m)$ with the original $kappa$, allowing entanglement across copies.

For completeness, the following smoothing proof makes the conversion explicit. Fix any initial state $sigma$ and write $d=D(sigma parallel rho)$. For $delta>0$ use spectral projectors $P_m,Q_m$ defined by the following thresholds on the eigenvalues,
$
 P_m &: quad 0<lambda(sigma^(⊗ m))<=exp(m(tr sigma log sigma+delta)), \
 Q_m &: quad lambda(rho^(⊗ m))>=exp(m(tr sigma log rho-delta)).
$
Both pass on $sigma^(⊗ m)$ with probability tending to one by the scalar law of large numbers, using each of the two eigenbases in turn. Put
$
 X_m=Q_m P_m sigma^(⊗ m) P_m Q_m, quad omega_m=X_m/(tr X_m).
$
Then $norm(omega_m-sigma^(⊗ m))_1=o(1)$. Indeed compression by a projection with failure probability $u$ changes the state by at most $2 sqrt(u)$ in trace norm, by expanding the difference into two terms and using Schatten Hölder. The triangle inequality and contractivity of the second compression allow the original failure probabilities for both terms. Moreover $X_m<=e^(m(d+2delta)) rho^(⊗ m)$ by the thresholds. Thus
$
 tilde(D)_2 (omega_m parallel rho^(⊗ m)) <= m(d+2 delta) - log tr X_m .
$
In fact $tau<=c xi$ implies $tr(tau xi^(-1/2) tau xi^(-1/2))<=c$ for normalized $tau$ and faithful $xi$, by multiplying the order inequality by a positive matrix and taking the trace.

At the output use $D(tau parallel xi)<=tilde(D)_2 (tau parallel xi)$. To check this in an eigenbasis of $tau$, discard the off-diagonal squares in $tr(tau xi^(-1/2) tau xi^(-1/2))$. Jensen's inequality for $log$ with weights the eigenvalues of $tau$, then scalar Jensen in the spectral measure of $xi^(-1/2)$ on each eigenvector, gives the claim. Contractivity of trace distance and continuity of entropy #citep("winter") show that
$
 D(Phi_t^(⊗ m) (omega_m) parallel rho^(⊗ m))
 =m D(Phi_t (sigma) parallel rho)+o(m).
$
Indeed the log dimension is linear in $m$ and $norm(log rho^(⊗ m))=O(m)$ for this fixed square. Combining, dividing by $m$ and letting $delta$ decrease to zero proves #er(<ordinary>). Differentiation at zero on faithful inputs gives the modified logarithmic Sobolev inequality in entropy production form.

All copies evolve in this argument. A classical label can be retained by conditioning on its value and averaging the estimate. An idle quantum memory requires a different argument.

== Subsets, periodic boundary conditions and layers <transfer>

We explain how to keep the logarithm in #er(<mixbound>) in the number of actual spins.

*Local forms.* The proof of $c cal(N)_U<=K<=C cal(N)_U$ in Sections 8–16 works on a full square torus in its original metric. For $L>=m^2$ partition each coordinate circle into intervals of sizes in $[m,2m]$. Each tile, with its buffers through distance $ceil(m W^(4p))+O(b m)$, is contained in a planar chart for sufficiently large $m$. In particular the residues in #sec(<agree>) are computed in a common chart for each tile. The local estimates need the perimeter count, finite interaction range and the uniform propagation and preparation bounds. In #er(<tails>) larger neighborhoods still have volume at most $(2r+1)^2$. The finitely many smaller sizes use compactness as before.

For missing sites, place the sample in a full square or torus with isolated qubits at the missing sites. Take the preparation of #th("transport") on the active sample tensored with the identity on the added sites. It prepares the full vector with the same locality bounds by extending its generator by zero. The proof in #sec(<mainproof>) uses only these properties of the preparation, and the cut paths can be constructed separately. The parent operator of a disjoint union is the sum of the component parents. Indeed a seed evolves with just its own Hamiltonian under the filter, and the formula for the correction in #sec(<mixing>) also acts on just that component. Compressing the full form inequality against the added Bell vectors proves the same comparison for the sample.

*Physical entropy inequalities.* For these there is a shorter way to handle periodic boundaries. Relabel a cycle of length $L$ by the integers $0,dots,L-1$, listing the even numbers in increasing order followed by the odd numbers in decreasing order. Images of consecutive vertices differ by at most two, including the closing edge. Do this independently in each coordinate. The new interaction range is at most $2 R_0$. All labels $epsilon_x$ are carried along. We need no locality of the inverse relabeling. This includes rectangular tori and cylinders as well.

After this relabeling if needed, pad with isolated sites to an open square. Tensor physical states on the extra sites with their stationary densities and amplitudes with the corresponding Bell vectors. Both sides of the relative entropy, Rényi and $L_2$ logarithmic Sobolev inequalities on the active system are unchanged, using the $K$ form for the last inequality. This proves the entropy conclusions, including the second inequality of #er(<form>) by the upper form comparison in the original metric. In particular the initial relative entropy is at most $-log lambda_min (rho)<=C N$ on the active sample alone. Pinsker’s inequality and #er(<ordinary>) give the upper bound in #er(<mixbound>) in terms of this $N$, independent of the area of the padding.

A fixed number $q$ of layers also fits. Assign each spin at $(x,y)$ a different site in a block of side $ceil(sqrt(q))$ based at the rescaled position. The range increases by at most a fixed factor and additive constant depending on $q$. This applies to any embedding with bounded multiplicity and bounded spatial length of the interacting pairs. The physical inequalities are invariant under the reindexing.

== Why the logarithm is necessary

*Lower bound.* Take any sample in #er(<model>). This lower bound also works with arbitrary signs. For either of the two acceptance functions, uniformly for $0<epsilon<=1/2$,
$ t_"mix" (epsilon)>=c_(beta,J,R_0) (log(2+N)+log(1/epsilon)) . $
This argument uses the spin symmetry of the generator, which holds because all three Pauli inputs occur at equal rates. We choose the signs of the final measurement so its equilibrium variance is at most the number of measured spins.

*A single spin retains a detectable signal.*

Write $T_t$ for the Heisenberg semigroup and $P_x=sigma_x^3$. Global spin symmetry centers $P_x$. Its squared thermal norm $u=tr(sqrt(rho) P_x sqrt(rho) P_x)$ satisfies
$ u>=exp(-beta norm(P_x H P_x-H)/2)>=u_0>0. $
Indeed average $exp(-beta(E_j-E_i)/2)$ over pairs of energy levels with weights $rho_i abs((P_x)_(i j))^2$ and use Jensen. The difference of Hamiltonians involves only bonds at $x$. Locality gives $norm(cal(L)(P_x))<=C$ for the generator $cal(L)$. Thus the mean of $-cal(L)$ in the normalized thermal spectral measure of $P_x$ is at most $C/u_0$, by thermal Cauchy–Schwarz. Another application of Jensen gives
$ norm(T_t (P_x))>=tr(sqrt(rho) P_x sqrt(rho) T_t (P_x))>=u_0 exp(-C' t) . $
The trace bound uses $norm(sqrt(rho)P_x sqrt(rho))_1<=1$. A global spin half-turn pairs the extremal eigenvalues. These estimates hold under any bond deletions too.

*Many separated measurements.*

Take $t=a log N$ with $C'a<1/4$. Take $R=ceil(B log N)$. Greedily choose active sites with pairwise distances larger than $2R+R_0$, stopping when no further site is admissible. The number $n$ chosen is at least $c N/(1+R)^2$ by the volume upper bound on the excluded balls. Isolate the radius-$R$ balls around these sites by deleting all crossing edges. For $B$ sufficiently large the evolved one- and two-center tests differ from the full evolution by at most $N^(-4)$ in operator norm. This follows by the proof of #er(<dynloc>) for either acceptance. Start the oscillation estimate on the one or two sites supporting the test. Every cut is at least $R$ from each of these sites, up to $R_0$ and rounding. The propagation proof uses only the volume upper bound, so holes and periodicity cause no change.

For signs $s_i$ write $M=sum_i s_i P_(x_i)$. At equilibrium its mean is zero. Averaging over independent fair signs gives $bb(E)_s tr(rho M^2)=n$, even with arbitrary correlations. Fix signs with variance at most $n$. In the cut evolution choose a product across the squares of states maximizing each evolved signed spin. On the full graph the evolved state then has
$ ⟨M⟩>=u_0 n exp(-C't)-n N^(-4), quad "Var"(M)<=n+O(n^2 N^(-4)) . $
Indeed on the cut system the centers are independent. The errors follow by expanding the first and second moments. The mean divided by $sqrt(n)$ tends to infinity. A threshold halfway between the two means distinguishes the states with error tending to zero by Chebyshev. Their trace norm distance tends to two. This proves the size term.

Finally the Rayleigh quotient of one spin bounds the gap above uniformly. A centered Hermitian eigenobservable of norm one at the gap, tested in an extremal eigenstate, gives error at least $exp(-C t)$. Combining the two lower bounds proves the claim, including bounded sizes after decreasing the constant. This proves #th("gap"). #qed

#pagebreak(weak:true)

= Discussion and limits of the result <discussion>

== Two ways uniformity can fail <nobound>

Unfrustrated exchange signs alone do not imply the result of #th("gap"). Both a strength bound and a geometric hypothesis have a role. We give two examples with a positive fraction of each sign.

#statement("unbounded")
At fixed positive temperature there are sequences of mixed-sign layouts satisfying the cycle condition for which both acceptance functions obey
#eq($ lambda_"CKG" <= C/N, quad t_"mix" (epsilon)>= c N log(1/epsilon) quad (0<epsilon<=1/2). $) <slow>
The first sequence uses only nearest neighbors with strengths growing with size. The second has bounded total absolute exchange per site and allows arbitrarily long pairs.

#pf("unbounded") In both examples put $bold(M)=sum_x bold(sigma)_x$, $M=sum_x sigma_x^3$. The mean of $M$ is zero and its variance is one third of $⟨bold(M)^2⟩$ by spin symmetry. Also $[M,H]=0$. Apply stationarity to $cal(L)(M^2)$ and expand the dissipative product rule. Since $M$ commutes with $rho$, the KMS form equals the stationary quadratic form. With the jump from each Pauli seed $P$ denoted by $J_(P,omega)$, this gives
#eq($
 ⟨M,-cal(L) M⟩_rho
 &= 1/2 sum_P integral tr rho [J_(P,omega),M]^dagger [J_(P,omega),M] dif omega \
 &<= 1/2 sum_P tr rho [P,M]^dagger [P,M] <= 4 N .
$) <slowform>
Indeed the coherent term is a derivation, and the commutator with $M$ passes inside the energy filter. Discard the acceptance bounded by one and use orthogonality of different Bohr frequencies in the stationary norm and $integral phi^2=1$. Only the first two Pauli directions at each site contribute. It now suffices to show $⟨bold(M)^2⟩>=c N^2$. Use the Rayleigh quotient and the gap lower bound on mixing time from #sec(<mixing>).

*Growing exchange.* On an even open square set $epsilon_x=-1$ at the $N/4$ sites with both coordinates odd and $+1$ elsewhere. Call the two classes $B,A$, respectively. Give every nearest-neighbor bond magnitude one initially. The ground space is one multiplet with total spin $(abs(A)-abs(B))/2=N/4$. For completeness, in the sector of zero magnetic quantum number multiply basis vectors by $(-1)^(n_B)$ where $n_B$ counts down spins on $B$. Every nonzero off-diagonal exchange entry becomes negative, since swaps across classes and only those swaps change this parity. The sector is irreducible since swaps on the connected graph generate all permutations. Perron–Frobenius applied to a scalar minus the matrix gives a unique ground vector in this sector with strictly positive coordinates in the new basis.

The complete bipartite antiferromagnet between $A,B$ has the same positivity and hence a nonzero ground-vector overlap in that sector. Both vectors are total-spin eigenvectors by uniqueness and spin symmetry. For the complete bipartite graph let $a,b$ be the two sublattice spins and $j$ the combined spin. Its energy is
$ 2 (j(j+1)-a(a+1)-b(b+1)) . $
At $j=abs(a-b)$ this equals $-4 min(a,b)(max(a,b)+1)$ and is minimized by maximizing both spins. Thus its ground spin equals $N/4$, forcing the same spin on the square by the overlap. Every multiplet appears in the zero sector since $N$ is even, so uniqueness there proves the claim. This is the bipartite spin comparison of Lieb and Mattis #citep("lm").

Let $Delta_N>0$ be the gap above the multiplet. Increase the common magnitude to
$ J_N=max{N, frac((N+1) log 2,beta Delta_N)} . $
Since the dimension is $2^N$, the Gibbs weight of the multiplet exceeds $1/2$. There $bold(M)^2=4(N/4)(N/4+1)I$, as needed.

*Bounded incident strength with long bonds.* Keep the same labels and take all pairs with $J_(x y)=-J epsilon_x epsilon_y/N$. Write $bold(D)=sum_x epsilon_x bold(sigma)_x$. Then
$ H=-J/(2N) (bold(D)^2-3 N I). $
A product state with the spins polarized in their respective label directions along the third axis has expectation $N^2+2N$ of $bold(D)^2$. Comparing its free energy with that of $rho$ and using $S(rho)<=N log 2$ gives
$ ⟨bold(D)^2⟩_rho >= N^2+2N - 2 N^2 (log 2)/(beta J) . $
The triangle inequality in the Hilbert norm of triples of operators acting on $sqrt(rho)$ gives, with $m=abs(B)=N/4$,
$ sqrt(⟨bold(M)^2⟩_rho) >= sqrt(⟨bold(D)^2⟩_rho)-2 sqrt(m(m+2)). $
Here $m(m+2)$ is the largest eigenvalue of the squared Pauli sum on $B$. For fixed $beta J>(8/3) log 2$ the last lower bound is linear in $N$ for large $N$. This proves #er(<slow>) despite $sum_(y!=x) abs(J_(x y))<J$ at every site. #qed

Both examples have the Lee–Yang property of #er(<halfplanes>). The variance bound forces the sum of absolute transverse correlations over all pairs to grow at least quadratically in $N$. This illustrates why stability in #sec(<lee>) must be combined with spatial control from #sec(<looplaw>).

== Why conditional positive association would give the wrong proof

Consider a chain of three spins with two equal couplings $J>0$, and use the staggered third-axis measurements of #sec(<looplaw>). Rotate the middle spin as in the loop representation and condition its bit to be zero. The unnormalized weights of the endpoint bits are
$ w_(00)=(1+2 x^3)/3, quad w_(01)=w_(10)=(2+3x+x^3)/6, quad w_(11)=1, quad x=e^(2 beta J). $
For example, in the rotated coordinates let $B$ be the outer product of $|00⟩+|11⟩$ with itself and $D=B_(12)+B_(23)$. The two projections $B_(12)/2,B_(23)/2$ sandwich each other to one quarter times the outer projection, by contraction of a Bell pair. Equivalently direct multiplication gives $D(D-I)(D-3I)=0$. Interpolating $e^(2 beta J D)$ at $0,1,3$ gives the stated diagonal entries. In particular
$ w_(00) w_(11)-w_(01) w_(10)
 = - (x-1)^3 (x^3+3 x^2+12 x+8)/36 <0. $
The endpoint covariance under this conditioning is negative. Such a chain can be embedded in the square with all other bonds absent. The argument of #sec(<lee>) uses a signed transverse two-point function which stays nonnegative under the real measurements and bounds the absolute covariance in the measured plane.

== An untouched reference and the GNS gap <untouched>

Consider the stronger inequality in which an arbitrary finite quantum system $R$ does not evolve,
#eq($ D((Phi_t ⊗ "id"_R)(sigma) parallel rho ⊗ sigma_R)
 <= e^(-kappa_c t) D(sigma parallel rho ⊗ sigma_R) . $) <complete>
For context, a constant rate in one dimension for the two CKG samplers is obtained by Gao, Guo and Wang #citep("ggw"). We first give an estimate obtainable from the form comparison alone. The complete rate in the companion article requires an additional argument.

#statement("gns")
For both acceptance functions the Gelfand–Naimark–Segal (GNS) gap
$
 inf_(F != 0, tr(rho F)=0) frac(-op("Re") tr(rho F^dagger cal(L)(F)), tr(rho F^dagger F))
$
is bounded below uniformly in the volume and layout. Consequently #er(<complete>) holds with $kappa_c=c/N$ independently of the memory dimension.

#pf("gns") Stationarity and the dissipative product rule give, for every matrix $F$,
$
 -2 op("Re") tr(rho F^dagger cal(L)(F)) = sum_P integral gamma(omega) norm([hat(P)(omega),F] psi)_2^2 dif omega .
$
Write $Y=F psi$. The right side is exactly the form #er(<row>) without the additional time translation and integration over $t$. We will compare these forms before using the gap.

Fix a seed. A family of errors $A Y-Y theta(A)$ indexed by $(t,omega)$ defines a linear map from amplitudes into their square-integrable functions with measure $g(t)gamma(omega) dif t dif omega$. We use its operator norm. The part of #er(<row>) outside $abs(t),abs(omega)<=R$ has squared norm tending uniformly to zero as $R$ grows. For the time tail use the exponential decay of $g$ and Plancherel in frequency. For the frequency tail use the second moment estimate in #sec(<mixing>). The squared map, meaning the adjoint times the map, has a uniform exponential spatial approximation by the same calculation as in #th("rows"). It annihilates $psi$.

On the fixed compact box, $tau_t (hat(P)(omega))$ can be approximated arbitrarily well by
$
 integral b_(t,omega) (v) hat(P)(v) dif v
$
with bounded measurable coefficients supported in a fixed compact interval of $v$. We require control of both the operator and its mirror in a spatially localized norm. Here is the detail. In the energy-difference variable $x$ the multiplier $e^(i t x) phi(omega-x)$ is a scalar multiple of $phi(omega+2i t/beta^2-x)$. For a complex center $z$, the Gaussian $phi(z-x)$ and its mirror $e^(beta x/2) phi(z-x)$ depend on $z$ as entire functions in the norm
$
 norm(f)_a=integral e^(a abs(u)) abs(tilde(f)(u)) dif u ,
$
where $tilde(f)$ is the inverse Fourier kernel and $a$ exceeds a fixed propagation velocity. Indeed on compact sets of $z$ the time kernels are bounded by $C exp(-c u^2+C abs(u))$, also after the fixed mirror shift. Expand in a Taylor series about a real center, approximate the derivatives by real finite differences, and replace each real translate by its average over a short interval. This works in the joint norm for the multiplier and its mirror. A finite net in $(t,omega)$ and piecewise constant choices give the asserted bounded coefficients. By the finite-range propagation estimate the two operator errors can then be made at most $delta$ in norm and their radius-$r$ truncation errors at most $C delta exp(-c r)$ for arbitrarily small $delta>0$. In particular the squared error map on the fixed box has norm $O_R (delta^2)$ and exponential localization with the same small prefactor. It kills $psi$ exactly.

Apply the compression argument of #er(<tails>) to these two squared error maps. More explicitly, a positive error at each site of norm at most $eta$ and spatial error at most $C e^(-a r)$, annihilating $psi$, has sum bounded above by
$
 C' sum_(r>=0) (1+r)^2 min(eta,C e^(-a' r)) cal(N)_U .
$
This follows by conjugating by $U$, compressing against the exterior vacuum on successive balls, and using the norm and support bounds on each increment. First take $R$ large, then take $delta$ small on this fixed box. By #er(<form>) the resulting combined contribution, even multiplied by two, is at most half the full form. The approximating part is bounded by a constant times the untranslated form by Cauchy–Schwarz, since $gamma$ has a positive minimum on the compact interval of $v$. This proves the comparison. Orthogonality $Y perp psi$ is precisely $tr(rho F)=0$ and $norm(Y)_2^2=tr(rho F^dagger F)$. The GNS bound follows.

Apply Corollary 1.2 of Gao and Guo #citep("gg") to the primitive semigroup. The completely bounded index of its replacement expectation is at most $frac(2^N,lambda_min (rho))$, since pinching the system index gives $sigma<=2^N I ⊗ sigma_R$ for any joint state. The logarithm of this index is $O(N)$. The corollary therefore yields the rate claimed in #er(<complete>). #qed

*Why a direct amplification is insufficient.* Even for one spin at infinite temperature the conditional analogue of the amplitude entropy inequality in #er(<form>) is false. Use a qubit memory, choose $0<r<1/2$, and put
$
 v_±=sqrt(1-r)|0⟩ ± sqrt(r)|1⟩, quad
 Y=1/sqrt(2) op("diag")(|v_+⟩⟨v_+|, |v_-⟩⟨v_-|) .
$
This positive amplitude has unit Hilbert–Schmidt norm and $(Y^2)_R=eta=op("diag")(1-r,r)$. Its joint state has entropy $log 2$. Consequently
$
 D(Y^2 parallel I/2⊗eta)=h_2 (r), quad
 norm(Y-I/sqrt(2)⊗eta)_2^2=2r(1-r) .
$
The latter is the squared norm outside the spin Bell vacuum. Their ratio diverges as $r$ decreases to zero. This example is compatible with a constant rate in #er(<complete>), since entropy production can be much larger than the quadratic energy. For a single depolarizing spin #er(<complete>) actually follows from convexity and the formula for the channel as a mixture of identity and replacement.

*Complete rate.* The companion article _Complete entropy contraction for local quantum Gibbs samplers_ gives a separate argument for #er(<complete>) with $kappa_c>=c_(beta,J,R_0)>0$. The inputs from the present proof are #th("transport"), the finite-tile estimate #er(<operator>) and the preliminary Gaussian mixing bound #er(<direct>) with #er(<gauss>). They are used before the appeal to the sharp logarithmic Sobolev criterion in #sec(<mixing>). The reduction of #sec(<transfer>) preserves #er(<complete>) since isolated sites can be held at stationarity while the original quantum reference is left arbitrary.

== Exact entanglement breaking at logarithmic time <break>

For a channel on states, entanglement breaking means that every input jointly prepared with any idle reference has separable output across the system and the reference. The spins in the output may still be entangled with each other. See Hanson, Rouzé and Stilck França #citep("hrf") for background. Write $t_"EB"$ for the infimum of such times. The following is an upper bound, without a claim of optimality.

#statement("eb")
At fixed $beta,J,R_0$, for either acceptance, $t_"EB"<=C log(2+N)$ uniformly in the exchanges. At the same scale the trace norm mixing bound in #er(<mixbound>) also holds in diamond norm against the channel which replaces the system with $rho$.

#pf("eb") Choose a Hermitian KMS-orthonormal basis $F_j$ with $T_t F_j=e^(-lambda_j t) F_j$, $F_0=I$, $lambda_0=0$. The KMS inner product is real on Hermitian matrices. Put $B_j=T_s (F_j)$. For $j>=1$, $rho^(1/4) F_j rho^(1/4)$ has unit Hilbert–Schmidt norm and is orthogonal to $psi$. Testing its inner product with $rho^(-1/4) Phi_s (sigma) rho^(-1/4)$, whose vacuum component is one, and using #er(<renyicontraction>) gives
$
 norm(B_j)^2 <= exp(C N e^(-kappa s))-1 .
$
Indeed the inner product is $tr(B_j sigma)$ and we may maximize over all states. Also, by #er(<form>) and the min–max principle,
$
 sum_(j>=1) e^(-lambda_j u) <= (1+3e^(-c u))^N-1 .
$
Here a local Bell complement has rank three.

Omit any zero terms. Write $A_j=B_j/norm(B_j)$, $C_j=psi A_j psi$ and $w_j=e^(-lambda_j u) norm(B_j)^2$. The spectral expansion gives
$
 Phi_(2s+u) (X)=tr(X)rho+sum_(j>=1) w_j tr(A_j X) C_j .
$
Each $C_j$ is traceless, $-rho<=C_j<=rho$ and $norm(C_j)_1<=1$. Each rank-one summand without its weight has diamond norm at most one by the trace norm bounds for multiplication and partial trace, including with a spectator. If $sum w_j<=1$, select $j$ with probability $w_j$, measure the two effects $(I±A_j)/2$, and prepare $rho±C_j$ with the matching sign. With the leftover probability prepare $rho$. This realizes the expansion exactly by measurement and preparation.

Take $s=C' log(2+N)$ and $u=C''(log(2+N)+log(1/epsilon))$. The first displayed upper bound can be made at most one and the second at most $epsilon$. Thus the total weight is at most $epsilon$, giving the diamond upper bound. Its lower bound follows from the trace lower bound. A fixed $epsilon<=1/2$ yields the asserted entanglement breaking time. #qed

The independent case exhibits a difference between the two times. If the one-spin Bloch contraction is $q=e^(-a t)$, then at $q=1/3$ a uniform choice of a Pauli axis followed by measurement and preparation has that contraction. For $q>1/3$ the partially transposed normalized Choi matrix has a negative eigenvalue $(1-3q)/4$. The tensor product therefore has $t_"EB"=(log 3)/a$ for every size. It remains to decide whether an upper bound independent of size holds on the interacting square.

== Joint measurements and arbitrary exterior systems <screening>

We record two spatial consequences. In the first the test may act jointly on the two regions. The second allows a quantum exterior whose internal Hamiltonian can be completely unrelated to the Heisenberg model.

#statement("joint")
Let $A,D$ be nonempty disjoint sets of sites and $r=d(A,D)$. In the canonical purification $omega$ on the doubled sample,
#eq($
 norm(omega_(A D)-omega_A⊗omega_D)_1<= C min(abs(A),abs(D)) exp(-c r).
$) <jointcluster>
The same bound holds in the physical Gibbs state.

#pf("joint") Suppose $abs(A)<=abs(D)$. In the proof of #er(<decouple>) cut the bonds leaving $A[floor(r/2)]$. Each lies at distance at least $r/2-R_0-1$ from the two sets. The number of cut edges is at most $C abs(A)(1+r)^2$ by the degree and volume bounds. The estimate for each changed edge uses a contraction on the whole of $A union D$ and is independent of its dimension. The polynomial is absorbed by decreasing the exponent. The cut vector factors, giving #er(<jointcluster>) by the same triangle inequality. Trace out the reference spins for the last assertion. #qed

#statement("shield")
Let $Q$ be a finite sample in #er(<model>) with physical Hamiltonian $H_Q$. Adjoin a finite system $E$ and let
$
 xi=frac(exp(-beta (H_Q+H_E+W)),tr exp(-beta (H_Q+H_E+W))), quad
 W=sum_(z in S) W_z .
$
Here $H_E$ is arbitrary, $S subset.eq Q$ is the set of contact sites, and $W_z$ is any Hermitian operator on $D_b (z) union E$ for a fixed $b$. Different terms may act on the same exterior degrees of freedom. If $A subset.eq Q$ is nonempty and $d(A,S)>=r$, then
#eq($
 norm(xi_A-(rho_Q^"free")_A)_1<=C abs(A) exp(-c r),
 quad rho_Q^"free"=frac(e^(-beta H_Q),tr e^(-beta H_Q)).
$) <boundary>
Constants may depend on $b$ and the parameters of #er(<model>) and are independent of $H_E$, $W$ and the exterior dimension. In fact $W$ can be any operator on $S[b] union E$ making the full Hamiltonian Hermitian.

#pf("shield") Assume $r$ large and set $B=A[floor(r/2)]$ inside $Q$. Compare both states to the free Gibbs state on $B$. In either case the full Hamiltonian is $H_B+H_"out"+V$, with all of $W$ absorbed in $H_"out"$. The only terms of $V$ are the original bonds leaving $B$. Thus a seed within distance $r/4$ of $A$ has a buffer of length $r/4-O(R_0)$ to $V$. Write $cal(L)_x^B$ for the isolated CKG terms rooted at such a site and $cal(L)_x^"full"$ for those obtained with the full Hamiltonian. We claim
$
 norm(cal(L)_x^B-cal(L)_x^"full")_("cb")<=C exp(-c r)
$
after extension by the identity on all spectators.

Indeed compare the real-time orbits of the seed by Duhamel, propagating first with $H_B+H_"out"$. Before integration the commutator with each term of $V$ is bounded by $C exp(v abs(t)-c d(x,e))$ by propagation *inside* $B$. The remaining full evolution is an isometry. Summing gives $C exp(v' abs(t)-c' r)$ for the difference by polynomial ball growth. The column argument of #er(<dynloc>) now applies. For the coherent correction compare the two translations of the integrated jump square by first replacing the square by its isolated approximation on radius $r/16$ about $x$. This costs exponentially little by the column bound and the isolation estimate inside $B$. Apply the same Duhamel argument to that approximation, absorbing the polynomial volume factor. Near time zero the commutator of the full Hamiltonian with the original seed has uniformly bounded norm because only its internal bonds enter. Thus the small-time estimate for the sine kernel also holds, proving the claim.

Let $T_t^B$ be the isolated Heisenberg semigroup, and $F$ a Hermitian contraction supported in $A$. For the full state each $cal(L)_x^"full"$ has expectation zero on every observable by detailed balance for the single seed. Hence each root within distance $r/4$ costs at most $C exp(-c r)$ in the derivative of $tr xi T_t^B (F)$. For the remaining roots bound $cal(L)_x^B T_t^B(F)$ by the oscillation estimate in #sec(<mixing>). Summing its exponentially weighted tails over those roots gives $C abs(A) exp(v t-c r)$, since the initial oscillations are at most two on $A$ and zero elsewhere. This also follows by summing the shell bounds and using $d(x,A)<=l+d(y,A)$ on each radius-$l$ shell containing $y$.

Integrate to $t=c_0 r$ with $c_0>0$ small. There are at most $C abs(A)(1+r)^2$ sites in $B$. We obtain a change of at most $C abs(A) exp(-c' r)$. At that time #er(<ordinary>) and Pinsker’s inequality on $B$ put the evolved expectation within $C sqrt(abs(B)) exp(-kappa t/2)$ of its free thermal value. Apply the same proof starting from the free state on $Q$, take the triangle inequality and optimize over $F$. This proves #er(<boundary>). #qed

== Scope and open questions

The proof uses three distinct properties of the model. The spatial rotation estimate uses two dimensions. The loop and stability arguments use a global assignment of labels consistent with every nonzero bond. The conversion to mixing uses the specified reversible bath at every spin. A bath conserving total spin would have additional stationary sectors.

*Changes of spin frame and bath strengths.* For any $R_x in op("SO")(3)$ we may replace each exchange by $bold(sigma)_x^top R_x^top R_y bold(sigma)_y$. The model is then an onsite unitary conjugate. The three Pauli inputs mix by a real orthogonal matrix at each site, leaving their summed jump map and correction covariant. Thus the dynamical conclusions are unchanged. Also the entropy estimates remain valid, with rates multiplied by $c_0$, upon adding any generator preserving $rho$ to $c_0 cal(L)$, $c_0>0$. The additional contribution to entropy production is nonnegative by data processing, also with a reference. This includes fixed lower bounds on the proposal rates and optional additional local seeds with their own exact correction.

The argument gives no useful numerical estimate of the temperature dependence of the constants. Improving this dependence and extending the measurement estimate to other classes of spin systems are natural questions. By #th("detector"), a real stable pure tensor has a covariance bound for arbitrary observables on two disjoint regions, with the sharp constant for Hermitian contractions. A trace norm bound for tests jointly acting across the two regions follows directly for a bipartition. When additional unobserved legs are present, the same two-region sum need not follow from the covariance estimate alone. For the thermal states here the cutting argument gives #er(<jointcluster>). The high-temperature expansion after #th("rayleighpair") shows that the cycle rule is necessary for stability on the full temperature path in these bases. The separate note _A local sign condition for Heisenberg thermalization_ uses the comparison established here to treat sample families admitting consistent assignments on large balls after omission of sufficiently weak bonds in the sign test. For example this covers an odd periodic square with nearest-neighbor antiferromagnetic exchange. The note does not enter this proof. Strong frustration on short cycles remains outside these arguments.

*Status and reproducibility.* This manuscript is a proposed proof for independent mathematical review. The finite checks supplied with it test the fourth derivative, the sorting identity with exact rational coefficients, marked occurrences, the conditional measurement bound, derivative of the purification, short-time pulses, modular filters and reset estimates. No numerical extrapolation enters the proof. The most useful independent checks are the sorting of the fourth-order terms in #sec(<rotation>), the uniformity in the number of centers in #sec(<words>), and the order of cutoff choices in #sec(<localenergy>).

#set text(size:10.75pt)
#set par(leading:0.655em)

= References <references>
#references()
