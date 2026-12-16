import Gibbs.Pulse.Average

/-! # The entropy of a qubit register with arbitrary quantum memory -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pulse
open Alignment CkgGap Double Loewner Shift
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {α : Type} [DecidableEq α] {Λ : Finset α}
  {ρ σ : State (Bits Λ × μ)} {η : State μ} {π₀ : State (Bits Λ)} {x : Λ}

variable {Y : Matrix (Bits Λ × μ) (Bits Λ × κ) ℂ}

theorem product (v : ρ.mat = Y*Yᴴ) (p : ρ.mat.PosDef) (m : ρ.Marginal η)
    (t : ∀ X, Commute X π₀.mat)
    (D : Λ → Op (Bits Λ × μ)) (N : Λ → Op (Bits Λ × κ))
    (e : ∀ i, ρ.mat ≤ D i) (h : ∀ i, Yᴴ*Y ≤ N i) :
    ρ.entropy (π₀.prod η) ≤
      ∑ i, Ensemble.price (D i) (N i) Y uniform (row μ i) (row κ i) := by
  refine Ensemble.all v p (fun i => qubit_reset (κ:=μ) (Λ:=Λ) i)
    (fun i j => qubit_commute i j) D N e h (fun _ => uniform)
    (fun _ _ => by norm_num [uniform]) (fun _ => normalized) (row μ) (row κ)
    (unit μ) (unit κ) (uniform_reset t η) ?_ (fun _ _ => readout)
  exact fun _ a => mean_memory (π₀.prod_marginal η) m (memory_only a)

end Gibbs.Pulse
