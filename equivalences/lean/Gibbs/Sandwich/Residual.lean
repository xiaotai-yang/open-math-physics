import Gibbs.Sandwich.Near
import Gibbs.Resolvent.Representation

/-! # Bounding the whole remainder by a compressed quadratic form -/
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


lemma upper [Nonempty μ] (k : A.PosSemidef) (p : 0 ≤ a) (g : Direct.Cap A a) :
    ‖A‖ ≤ a := by
  apply (psd_norm_mono k g).trans
  rw [norm_smul,Complex.norm_real,norm_one,norm_of_nonneg p,mul_one]

lemma expand {K : Op μ} (k : K.IsHermitian) (p : Projection P) (x : Projection X) :
    (X*(K ⊗ₖ P))ᴴ * (X*(K ⊗ₖ P)) =
    leftOp μ κ K * (rightOp μ κ P * X * rightOp μ κ P) * leftOp μ κ K := by
  rw [conjTranspose_mul,x.herm.eq,conjTranspose_kronecker,k.eq,p.herm.eq,
    Matrix.mul_assoc,←Matrix.mul_assoc X,x.sq]
  have c : rightOp μ κ P * leftOp μ κ K = K ⊗ₖ P := by
    rw [←(lr _ _ K P).eq,left_right]
  simp only [←Matrix.mul_assoc]
  rw [left_right,Matrix.mul_assoc _ (rightOp μ κ P),c]

lemma reduction (K A : Op μ) (P : Op κ) :
    leftOp μ κ K * (A ⊗ₖ P) * leftOp μ κ K = (K*A*K) ⊗ₖ P := by
  rw [left_test,←mul_kronecker_mul,←mul_kronecker_mul,one_mul,mul_one]

lemma residual (k : K.IsHermitian) (l : ‖K‖ ≤ 1) (p : Projection P) (x : Projection X)
    (u : ‖K*A*K‖ ≤ a)
    (y : ‖rightOp μ κ P * X * rightOp μ κ P - A ⊗ₖ P‖ ≤ δ) :
    ‖X*(K ⊗ₖ P)‖^2 ≤ δ+a := by
  rw [sq,←l2_opNorm_conjTranspose_mul_self,expand k p x]
  let Z := leftOp μ κ K
  apply (norm_le_norm_sub_add _ (Z * (A ⊗ₖ P) * Z)).trans
  unfold Z
  rw [←Matrix.sub_mul,←Matrix.mul_sub,reduction]
  exact add_le_add ((squeeze ((embed_norm _ _).trans l) _).trans y)
    ((cut_norm _ p).trans u)

end Gibbs.Sandwich
