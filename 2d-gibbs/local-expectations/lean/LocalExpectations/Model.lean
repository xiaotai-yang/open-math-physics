import GibbsDepth.Model
import GibbsDepth.Twirl
import Gibbs.CKG.Positive

/-!
# Qubits on the torus and the Gibbs dynamics of Chen, Kastoryano and Gilyén

These definitions are needed to read the main statements of *Classical estimation of local observables in
two-dimensional quantum Gibbs states*. The spins, the torus and the local Hamiltonians are those of
`GibbsDepth.Model`, with `q = 2`. An open square is the case in which no term crosses the seams.

* `thermal K` is the Gibbs state `e^{-K} / Tr e^{-K}`, with the inverse temperature included in `K = β H`.
* `pauliAt (x, a)` are the three Pauli matrices at the site `x`.
* `ckg K` is the generator `-𝒢` of Eqs. (8) and (9) on observables, with unit rate for each of the Pauli
  matrices at each site. It is the exact sampler `Gibbs.CKG.generator` of the Gibbs library.
* `heis K t` is the semigroup `𝒬_t = e^{-t𝒢}` on observables.
* `relaxTime K O a` is the time `τ_O(a)` of Eq. (4). It is `⊤` if the observable never gets that close.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder NNReal ENNReal

namespace LocalExpectations

/-- The Pauli matrices `X`, `Y`, `Z`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

section Spins
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Pauli matrix with the label `p.2` at the site `p.1`. -/
def pauliAt (p : V × Fin 3) : Op V 2 := productOp fun y => if y = p.1 then pauli p.2 else 1

/-- The Gibbs state `e^{-K} / Tr e^{-K}`. -/
def thermal (K : Op V 2) : Op V 2 := (trace (NormedSpace.exp (-K)))⁻¹ • NormedSpace.exp (-K)

/-- The generator `-𝒢` of Eq. (9) on observables. -/
def ckg (K : Op V 2) (hK : K.IsHermitian) : Gibbs.Generator (Word V 2) :=
  Gibbs.CKG.generator (Gibbs.Energy.ofHermitian K hK) pauliAt

/-- The semigroup `𝒬_t = e^{-t𝒢}` on observables. -/
def heis (K : Op V 2) (hK : K.IsHermitian) (t : ℝ) : Gibbs.Generator (Word V 2) :=
  Gibbs.flow (ckg K hK) t

/-- The thermal mean `μ = Tr (ρ O)`. -/
def thermalMean (K O : Op V 2) : ℝ := (trace (thermal K * O)).re

/-- **Eq. (4).** The first time at which `𝒬_t O` is within `a` of its thermal mean in operator norm. -/
def relaxTime (K : Op V 2) (hK : K.IsHermitian) (O : Op V 2) (a : ℝ) : ℝ≥0∞ :=
  ⨅ t : ℝ≥0, ⨅ _ : ‖heis K hK t O - (thermalMean K O : ℂ) • 1‖ ≤ a, (t : ℝ≥0∞)

end Spins

end LocalExpectations
