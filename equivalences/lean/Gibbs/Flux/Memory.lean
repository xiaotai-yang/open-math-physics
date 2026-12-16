import Gibbs.Flux.Finite

/-! # The test in an arbitrary representation of the doubled spins and memory -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Flux
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
open Synthesis
variable {F : Energy ι} {P : Op ι}

lemma in_memory (F : Energy ι) (P : Op ι)
    (f : Op ((ι × ι) × κ) →⋆ₐ[ℂ] Op μ) (X : Op ((ι × ι) × κ)) :
    change (jump F P (f.comp (leftOp _ κ))) (f (leftOp _ κ (driftOp F P))) (f X) =
      f (amplify (lifted F P) κ X) := by
  let g := f.comp (leftOp (ι × ι) κ)
  change change (jump F P g) (g (driftOp F P)) (f X) = _
  induction X using Remote.tensor_induction with
  | zero => simp [finite_sum]
  | add X Y h k => rw [map_add,additive,h,k,map_add,map_add]
  | tensor X Y =>
    have u (A B : Op (ι × ι)) : (A-B) ⊗ₖ Y = A ⊗ₖ Y - B ⊗ₖ Y := by
      ext i j : 1
      simp [sub_mul]
    have v (A : ι × ι → Op (ι × ι)) : (∑ i, A i) ⊗ₖ Y = ∑ i, A i ⊗ₖ Y := by
      ext i j : 1
      simp [Matrix.sum_apply,Finset.sum_mul]
    rw [finite_sum,amplify_tensor,lifted,Lift.formula,u,u,v,map_sub,map_sub,map_sum]
    simp only [g,StarAlgHom.comp_apply,←embed_star,←map_mul,left_test,conjTranspose_kronecker,
      conjTranspose_one,←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,finitePart]


end Gibbs.Flux
