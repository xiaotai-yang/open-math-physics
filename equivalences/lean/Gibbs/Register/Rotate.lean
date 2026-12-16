import Gibbs.Register.Tensor

/-! # Preparing an arbitrary pure state locally -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
variable {μ κ ι ν γ ω : Type} [Fintype μ] [DecidableEq μ]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype ν] [DecidableEq ν] [Fintype γ] [DecidableEq γ] [Fintype ω] [DecidableEq ω]

lemma rotate_to {ρ σ : State μ} (h : Alignment.Pure ρ) (k : Alignment.Pure σ) :
    ∃ (U : Op μ) (u : U ∈ unitary (Op μ)), Within (ρ.conjBy u) σ 0 := by
  let f : Op Unit →⋆ₐ[ℂ] Op μ := onFactor (Equiv.uniqueProd μ Unit).symm
  have a : Within (ρ.onAlgebra f) (σ.onAlgebra f) 0 := by
    apply within_of
    intro A
    have b : A = A () () • (1 : Op Unit) := by
      ext i j : 1
      cases i; cases j
      simp
    rw [b,State.mean_smul,State.mean_smul,State.mean_one,State.mean_one]
  obtain ⟨U,u,_,l⟩ := local_unitary f h k a
  exact ⟨U,u,l.relax (by simp)⟩

def back (U X : Op μ) := Uᴴ * X * U

lemma back_one (X : Op μ) : back 1 X = X := by simp [back]

omit [DecidableEq μ] in
lemma back_mul (U V X : Op μ) : back (U*V) X = back V (back U X) := by
  simp only [back,conjTranspose_mul,Matrix.mul_assoc]

lemma back_map (f : Op ι →⋆ₐ[ℂ] Op μ) (U X : Op ι) :
    back (f U) (f X) = f (back U X) := by
  rw [back,back,map_mul,map_mul,embed_star]

lemma back_fixed {U X : Op μ} (u : U ∈ unitary (Op μ)) (k : Commute U X) :
    back U X = X := by
  rw [back,Matrix.mul_assoc,← k.eq,← Matrix.mul_assoc,show Uᴴ * U = 1 from u.1,one_mul]

omit [DecidableEq μ] in
lemma back_right {U X : Op μ} (Z : Op μ) (k : Commute U X) :
    back U (Z*X) = back U Z * X := by
  simp only [back,Matrix.mul_assoc,← k.eq]

end Register
end Gibbs
