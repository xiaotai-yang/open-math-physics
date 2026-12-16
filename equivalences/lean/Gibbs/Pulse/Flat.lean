import Gibbs.Pulse.Entropy

/-! # The tracial purification is fixed under simultaneous conjugation -/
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

lemma flat (μ : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] (f : ℝ → ℝ) :
    (CKG.flat μ).gibbs.eval f = (f (1/(CKG.flat μ).Z):ℂ) • (1:Op μ) := by
  simp only [State.eval,Energy.gibbs,CKG.flat,Pi.zero_apply,neg_zero,exp_zero,
    Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
  ext i j : 1
  by_cases h : i=j <;> simp [h]

lemma tracial [Nonempty μ] (A : Op μ) : Commute A (CKG.flat μ).gibbs.mat := by
  rw [State.mat,flat]
  exact (Commute.one_right _).smul_right _

def displace (A : Op μ) := A ⊗ₖ Aᴴᵀ - 1

lemma fixed {A : Op μ} [Nonempty μ] (h : A ∈ unitary (Op μ)) :
    displace A * (purification (CKG.flat μ).gibbs).mat = 0 := by
  have a : A * Aᴴ = 1 := h.2
  have u : vec ((CKG.flat μ).gibbs.eval sqrt) * (vec ((CKG.flat μ).gibbs.eval sqrt))ᴴ =
      (purification (CKG.flat μ).gibbs).mat := vec_density _
  rw [←u,←Matrix.mul_assoc,displace,Matrix.sub_mul,Matrix.one_mul,vec_action,
    transpose_transpose,flat,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,a,
    sub_self,Matrix.zero_mul]

end Gibbs.Pulse
