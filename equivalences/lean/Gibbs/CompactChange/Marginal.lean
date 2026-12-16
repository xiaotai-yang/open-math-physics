import Gibbs.CompactChange.Certify

/-! # Two physical representations of one sample in the same system -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace CompactChange
open Contraction
variable {d R r s a k : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
open Purity
variable {μ : Type*} [Fintype μ] [DecidableEq μ] [Nonempty μ]
  {f g : Op H.Space →⋆ₐ[ℂ] Op μ} {D : Energy μ}

def joined (D : Energy μ) (h : Together f g) : State (Two H) :=
  (purification D.gibbs).onAlgebra (Both.commutes h).joint

def Single (H : Sample d) (I : Region d) (D : Energy μ) (f : Op H.Space →⋆ₐ[ℂ] Op μ) :=
  Register f ∧ RealForm f ∧
    Agrees (sdiff_subset : H.sites \ I ⊆ H.sites) (total H.sites H.D) f D.mat

omit [Nonempty μ] in
lemma second_side (h : Together f g) (X : Op (Block H)) :
    (Both.commutes h).joint (rightOp _ _ X) = both g X := by
  rw [right_test,Together.right]

lemma one_side {ω : State (Two H)} {j : Op (Block H) →⋆ₐ[ℂ] Op (Two H)}
    (v : Single H I D f) (w : change H I s δ)
    (x : ∀ A, ω.mean (j A) = (purification D.gibbs).mean (both f A)) :
    Side H ω j (sdiff_subset : H.sites \ hood H.sites I (3*s) ⊆ H.sites) δ := by
  let i : H.sites \ hood H.sites I (3*s) ⊆ H.sites := sdiff_subset
  have t := w.apply v.1 v.2.2
  refine carry ?_ ?_ t
  · apply within_of
    intro A
    rw [State.onAlgebra_mean,State.onAlgebra_mean,x,← StarAlgHom.comp_apply,
      show (both f).comp (sites i) = both (f.comp (localOp i)) from (both_comp _ _).symm,
      (v.2.1.comp (RealForm.localOp i)).both_mean]
  · apply within_of
    intro A
    rw [State.onAlgebra_mean,reference,sites,(RealForm.localOp i).both_mean]

lemma side_left (h : Together f g) (v : Single H I D f) (w : change H I s δ) :
    Side H (joined D h) (leftOp _ _)
      (sdiff_subset : H.sites \ hood H.sites I (3*s) ⊆ H.sites) δ := by
  apply one_side v w
  intro A
  rw [joined,State.onAlgebra_mean,Together.left]

lemma side_right (h : Together f g) (v : Single H I D g) (w : change H I s δ) :
    Side H (joined D h) (rightOp _ _)
      (sdiff_subset : H.sites \ hood H.sites I (3*s) ⊆ H.sites) δ := by
  apply one_side v w
  intro A
  rw [joined,State.onAlgebra_mean,second_side h]

end CompactChange
end Gibbs
