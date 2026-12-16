import Gibbs.Direct.Frame

/-! # Compression on the retained vacuum sites -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Sandwich
open Register Purity Alignment Double Remote Refinement Register.Vacuum
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {A B K R : Op μ} {P Q : Op κ} {ω : State κ}
  {X Y : Op (μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d} {v : Vacuum G}
  {L M : Op (D.V Λ × G.V Λ)} {O : Op (D.V Λ)}


lemma collapse (v : Vacuum G) (i : I ⊆ Λ) (A : Op (G.V I)) :
    v.successOn i * G.incl i A * v.successOn i =
      (v.state Λ).mean (G.incl i A) • v.successOn i := by
  have h := same_tests (v.read i) A
  rw [State.onAlgebra_mean] at h
  rw [successOn,←map_mul,←map_mul,(v.pure I).collapse,map_smul,h]

def Corner (P : Op κ) (X : Op (μ × κ)) (A : Op μ) : Prop :=
  rightOp μ κ P * X * rightOp μ κ P = A ⊗ₖ P

lemma in_tensor {B : Op κ} (j : P*B*P = ω.mean B • P) (A : Op μ) :
    Corner P (A ⊗ₖ B) (ω.mean B • A) := by
  rw [Corner,right_test,←mul_kronecker_mul,←mul_kronecker_mul,one_mul,mul_one,j,
    kronecker_smul,smul_kronecker]

lemma summed (h : Corner P X A) (k : Corner P Y B) :
    Corner P (X+Y) (A+B) := by
  rw [Corner,Matrix.mul_add,Matrix.add_mul,h,k,add_kronecker]

end Gibbs.Sandwich
