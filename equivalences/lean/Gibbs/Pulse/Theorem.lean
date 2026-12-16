import Gibbs.Pulse.Site

/-! # A single bound in terms of site factors on the doubled lattice -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pulse
open Alignment CkgGap Double Loewner Shift
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {α : Type} [DecidableEq α] {Λ : Finset α}


open Information
variable {ρ : State (Bits Λ × μ)} {η : State μ}
  {Y : Matrix (Bits Λ × μ) (Bits Λ × κ) ℂ}

def amplified (μ κ : Type) [Fintype μ] [Fintype κ] [DecidableEq μ] [DecidableEq κ]
    (x : Λ) (j : Option Axis) :=
  tensorOp (leftOp (Bits Λ) μ) (leftOp (Bits Λ) κ) (displace (site x j))

lemma amplitude (x : Λ) (j : Option Axis) (Y : Matrix (Bits Λ × μ) (Bits Λ × κ) ℂ) :
    act (amplified μ κ x j) Y = diff x j Y := by
  apply Shift.vec_inj
  rw [vec_act,amplified,on_spin]

theorem bound (v : ρ.mat = Y*Yᴴ) (p : ρ.mat.PosDef) (m : ρ.Marginal η)
    (D : Λ → Op (Bits Λ × μ)) (N : Λ → Op (Bits Λ × κ))
    (e : ∀ i, ρ.mat ≤ D i) (h : ∀ i, Yᴴ*Y ≤ N i) :
    ρ.entropy ((CKG.flat (Bits Λ)).gibbs.prod η) ≤
      3*∑ i, Envelope.mass (D i-ρ.mat) +
      6*∑ i, ∑ j, matHsNorm (act (root (D i) (N i) * amplified μ κ i j) Y)^2 := by
  simp only [Shift.act_mul,amplitude]
  exact entropy v p m tracial D N e h

end Gibbs.Pulse
