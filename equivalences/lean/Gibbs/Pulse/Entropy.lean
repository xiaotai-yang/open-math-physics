import Gibbs.Pulse.Cost

/-! # A direct product entropy inequality with arbitrary corrected logarithmic levels -/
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

open Information
variable {Y : Matrix (Bits Λ × μ) (Bits Λ × κ) ℂ}

theorem entropy (v : ρ.mat = Y*Yᴴ) (p : ρ.mat.PosDef) (m : ρ.Marginal η)
    (t : ∀ X, Commute X π₀.mat)
    (D : Λ → Op (Bits Λ × μ)) (N : Λ → Op (Bits Λ × κ))
    (e : ∀ i, ρ.mat ≤ D i) (h : ∀ i, Yᴴ*Y ≤ N i) :
    ρ.entropy (π₀.prod η) ≤
      3*∑ i, Envelope.mass (D i-ρ.mat) +
      6*∑ i, ∑ j, matHsNorm (act (root (D i) (N i)) (diff i j Y))^2 := by
  refine (product v p m t D N e h).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,v]
  exact sum_le_sum fun i _ => cost (Trial.enlarge p (e i))
    (Matrix.nonneg_iff_posSemidef.mp
      ((posSemidef_conjTranspose_mul_self Y).nonneg.trans (h i))) Y i

end Gibbs.Pulse
