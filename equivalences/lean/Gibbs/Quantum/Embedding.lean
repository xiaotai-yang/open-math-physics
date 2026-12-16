import Gibbs.Quantum.Dual
import Gibbs.Quantum.Tensor
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Unital embeddings of local observables

All operator norms here act on Euclidean Hilbert space. Relabelling and
adjoining an identity factor are unital star homomorphisms.
-/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace Gibbs

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

def renameOp (e : κ ≃ ι) : Op ι →⋆ₐ[ℂ] Op κ :=
  { AlgHom.mk'
      { toFun := fun A => A.submatrix e e
        map_zero' := rfl
        map_one' := submatrix_one_equiv e
        map_add' := fun _ _ => rfl
        map_mul' := fun A B => (submatrix_mul_equiv A B e e e).symm }
      (fun _ _ => rfl) with
    map_star' := fun _ => (conjTranspose_submatrix _ _ _).symm }

def leftOp (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    Op ι →⋆ₐ[ℂ] Op (ι × κ) :=
  { AlgHom.mk'
      { toFun := fun A => A ⊗ₖ (1 : Op κ)
        map_zero' := by ext i j : 1; simp
        map_one' := one_kronecker_one
        map_add' := fun _ _ => add_kronecker _ _ _
        map_mul' := fun A B => by rw [← mul_kronecker_mul, one_mul] }
      (fun z A => smul_kronecker z A (1 : Op κ)) with
    map_star' := fun A => by
      change Aᴴ ⊗ₖ (1 : Op κ) = (A ⊗ₖ (1 : Op κ))ᴴ
      rw [conjTranspose_kronecker, conjTranspose_one] }

def onFactor (e : μ ≃ ι × κ) : Op ι →⋆ₐ[ℂ] Op μ :=
  (renameOp e).comp (leftOp ι κ)

lemma onFactor_apply (e : μ ≃ ι × κ) (A : Op ι) :
    onFactor e A = (A ⊗ₖ (1 : Op κ)).submatrix e e := rfl

lemma embed_star (f : Op ι →⋆ₐ[ℂ] Op κ) (A : Op ι) : f Aᴴ = (f A)ᴴ :=
  map_star f A

lemma embed_hermitian (f : Op ι →⋆ₐ[ℂ] Op κ) {A : Op ι} (h : A.IsHermitian) :
    (f A).IsHermitian := by
  rw [IsHermitian, ← embed_star, h.eq]

local instance : CStarAlgebra (Op ι) where

lemma embed_norm (f : Op ι →⋆ₐ[ℂ] Op κ) (A : Op ι) : ‖f A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le f A

lemma onFactor_psd (e : μ ≃ ι × κ) {A : Op ι} (h : A.PosSemidef) :
    (onFactor e A).PosSemidef :=
  (h.kronecker PosSemidef.one).submatrix e

theorem State.factor (ρ : State μ) (e : μ ≃ ι × κ) :
    ∃ σ : State ι, ∀ A : Op ι, σ.mean A = ρ.mean (onFactor e A) := by
  let f := LinearMap.toContinuousLinearMap (onFactor e).toLinearMap
  have h : f 1 = 1 := map_one (onFactor e)
  apply state_of_positive (ρ.meanMap.comp f)
  · simp [h]
  · exact fun A hA => ρ.mean_nonneg (onFactor_psd e hA)

end Gibbs
