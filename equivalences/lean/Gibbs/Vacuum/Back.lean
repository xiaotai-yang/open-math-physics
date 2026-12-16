import Gibbs.Vacuum.Projector

/-! # Conjugating a test and recovering it exactly -/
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
namespace Vacuum
variable {μ κ ι ν γ ω : Type} [Fintype μ] [DecidableEq μ]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype ν] [DecidableEq ν] [Fintype γ] [DecidableEq γ] [Fintype ω] [DecidableEq ω]

variable {U A : Op μ} {f : Op ι →⋆ₐ[ℂ] Op μ} {B : Op ι}

omit [DecidableEq μ] in
lemma back_herm (U : Op μ) (h : A.IsHermitian) :
    (back U A).IsHermitian := by
  rw [back,IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    h.eq,Matrix.mul_assoc]

lemma back_proj (u : U ∈ unitary _) (a : Projection A) : Projection (back U A) := by
  refine ⟨back_herm U a.herm,?_⟩
  rw [back,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ U,
    show U*Uᴴ = 1 from u.2,mul_one,Matrix.mul_assoc _ A A,a.sq]

lemma from_map [Nonempty μ] (p : Projection (f B)) : Projection B := by
  constructor
  · apply Remote.injective f
    rw [embed_star,p.herm.eq]
  · apply Remote.injective f
    rw [map_mul,p.sq]

lemma back_bound (u : U ∈ unitary _) (f : Op ι →⋆ₐ[ℂ] Op μ) (X : Op ι) :
    ‖back U (f X)‖ ≤ ‖X‖ := by
  rw [back,CStarRing.norm_mul_mem_unitary _ u,CStarRing.norm_mem_unitary_mul _
    (show Uᴴ ∈ unitary _ from Unitary.star_mem u)]
  exact embed_norm _ _

lemma invert (u : U ∈ unitary _) (ρ : State μ) (A : Op μ) :
    (ρ.conjBy u).mean (back Uᴴ A) = ρ.mean A := by
  have e : Uᴴ * U = 1 := u.1
  have a : (ρ.conjBy u).mean (back Uᴴ A) = ρ.mean (back U (back Uᴴ A)) := state_mean _ _ _
  rw [a,← back_mul,e,back_one]

lemma returned (u : U ∈ unitary _) (ρ : State μ) (A : Op μ) :
    (ρ.conjBy (show Uᴴ ∈ unitary _ from Unitary.star_mem u)).mean (back U A) = ρ.mean A := by
  have e : U * Uᴴ = 1 := u.2
  have a := state_mean (show Uᴴ ∈ unitary _ from Unitary.star_mem u) ρ (back U A)
  change _ = ρ.mean (back Uᴴ (back U A)) at a
  rw [a,← back_mul,e,back_one]

end Vacuum
end Register
end Gibbs
