import Gibbs.PairGain.Charge

/-! # A direct finite bound for the excess logarithmic term of any normalized jump list -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.PairGain
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}
open Production KernelFlow TraceDual
variable {L T₀ : Generator μ}
open CommonFlow Synthesis
variable {V₀ : ι → Op μ} {B₀ : ι → Op κ}
  {D₀ : Energy μ} {P : Op μ} {ρ : State μ}
variable {R M₀ : Op μ} {T₁ : ι → Matrix μ κ ℂ}

def dissipation (L : Generator μ) (S R : Op μ) :=
  -change (S+R) S (dual L (S+R)) (dual L S)

omit [DecidableEq ι] in
theorem surplus (j : Jumps L B V₀) (u : L 1 = 0)
    (m : (∑ i, (V₀ i)ᴴ*V₀ i) ≤ 1) (b : (∑ i, B₀ i*(B₀ i)ᴴ) ≤ 1)
    (g : 0 ≤ R) (p : (Y*Yᴴ).PosDef) (w : error V₀ B₀ Y ≤ R) :
    pair (error V₀ B₀ Y) (lg (Y*Yᴴ+R)-lg (Y*Yᴴ)) ≤
      2 * dissipation L (Y*Yᴴ) R + 12 * Envelope.mass R := by
  have a := compare b Y V₀
  have z := p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)
  have d := CommonFlow.entropy (CommonFlow.alone j u) z p
  apply (costs m g p (pos _) w a.1 a.2).trans
  rw [dissipation,dual_eq j,dual_eq j,change_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (neg_le_neg (add_le_of_nonpos_right d))
    (by norm_num)) le_rfl

lemma dissipation_nn (l : Good L) (p : S.PosDef) (g : 0 ≤ R) :
    0 ≤ dissipation L S R :=
  neg_nonneg.mpr (CommonFlow.entropy l
    (p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)) p)

end Gibbs.PairGain
