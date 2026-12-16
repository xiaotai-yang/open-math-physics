import Gibbs.Sandwich.Bound

/-! # Exact action on data with a fresh ancillary register -/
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
open Interchange CompactChange
variable {w : Vacuum (D.pair G)} {ψ : State (D.V Λ)} {τ : State (G.V Λ)}


open Resolvent
lemma split_gram (k : K.PosSemidef) (q : 0 ≤ b) {Z : Op (μ × κ)}
    (h : rightOp μ κ P * Z = Z) (X : Op (μ × κ)) :
    X * Z = X * (low K b ⊗ₖ P) * Z +
      ((b:ℂ) • (X * leftOp μ κ (low K b))) * leftOp μ κ K * Z := by
  rw [←left_right,Matrix.mul_assoc X,Matrix.mul_assoc,h,
    Matrix.smul_mul,Matrix.smul_mul,←Matrix.mul_assoc X]
  have l := congrArg (leftOp μ κ) (filter_eq k q)
  rw [map_add,map_smul,map_mul,map_one] at l
  have y := congrArg (fun A => X*A*Z) l
  simpa only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,
    mul_one,one_mul] using y.symm

lemma keeps (v : Vacuum G) (i : I ⊆ Λ) :
    v.successOn i * (v.state Λ).mat = (v.state Λ).mat := by
  have y := Direct.kills (v.failure i).pos (v.pure Λ)
    (show wt (v.state Λ) (v.failOn i) = 0 by rw [wt,v.no_loss];rfl)
  rwa [failOn,Matrix.sub_mul,one_mul,sub_eq_zero,eq_comm] at y

lemma support (v : Vacuum G) (i : I ⊆ Λ) (A : Op μ) :
    rightOp μ (G.V Λ) (v.successOn i) * (A ⊗ₖ (v.state Λ).mat) =
    A ⊗ₖ (v.state Λ).mat := by
  rw [right_test,←mul_kronecker_mul,one_mul,keeps]

end Gibbs.Sandwich
