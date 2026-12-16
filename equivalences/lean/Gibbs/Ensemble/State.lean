import Gibbs.Ensemble.Information
import Gibbs.Entropy.Unitary

/-! # Identification of the matrix entropy with the state entropy -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Ensemble
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

variable {ρ σ : State μ}

lemma log_eq (p : ρ.mat.PosDef) : lg ρ.mat = ρ.eval log := by
  let L : Energy μ := ⟨ρ.U,ρ.unit,ρ.p⟩
  have e : L.mat = ρ.mat := rfl
  apply L.toBasis_injective
  rw [←e,Levels.logarithm (show L.mat.PosDef from p),Energy.toBasis,State.eval]
  change _ = ρ.Uᴴ * (ρ.U * _ * ρ.Uᴴ) * ρ.U
  simp only [←Matrix.mul_assoc,State.star_mul_U,Matrix.one_mul]
  rw [Matrix.mul_assoc,State.star_mul_U,Matrix.mul_one]

lemma state (p : ρ.mat.PosDef) : negEntropy ρ.mat = ρ.negEntropy := by
  rw [negEntropy,pair,log_eq p,ρ.psd.isHermitian.eq]
  exact ρ.log_self

lemma reference (p : ρ.mat.PosDef) (q : σ.mat.PosDef) :
    Information.divergence ρ.mat σ.mat = ρ.entropy σ := by
  rw [Information.divergence,pair,log_eq p,log_eq q,ρ.psd.isHermitian.eq,
    Envelope.mass,trace_sub,ρ.trace_mat,σ.trace_mat,sub_self,Complex.zero_re,sub_zero]
  rfl

end Gibbs.Ensemble
