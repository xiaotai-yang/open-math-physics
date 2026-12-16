import Gibbs.Vacuum.Reduction
import Gibbs.Register.Preparation

/-! # View the perturbed Gibbs vector on just the doubled physical sites -/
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
open Register Grid
namespace Scale
variable {d R a k r s n M z : ℕ} {Λ I S Q T X Y : Region d}
variable {H : Sample d} {F : Family d} {δ ε ζ J : ℝ} {i : I ⊆ H.sites}

def changed (H : Sample d) {S : Region d} (E : Exterior H.sites S) : State (Block H) :=
  (purification (E.energy H.energy).gibbs).onAlgebra (both (leftOp H.Space (Bath E.m)))

lemma near_changed (m : insensitive H i r δ) (E : Exterior H.sites S)
    (w : hood H.sites I r ⊆ S) (u : S ⊆ H.sites) :
    Accurate (changed H E) (reference H) i δ := by
  have h : Within (doubled (E.energy H.energy).gibbs (Contraction.view E.m i))
      (doubled H.target (localOp i)) δ := m (E.shrink w u)
  refine carry ?_ ?_ h
  · apply within_of
    intro A
    rw [State.onAlgebra_mean,changed,State.onAlgebra_mean,sites,
      ← StarAlgHom.comp_apply,← both_comp,(RealForm.left.comp (RealForm.localOp i)).both_mean]
  · apply within_of
    intro A
    rw [State.onAlgebra_mean,reference,sites,(RealForm.localOp i).both_mean]

lemma physical (E : Exterior H.sites S) (A : Op H.Space) :
    (changed H E).mean (leftOp _ _ A) = E.value H.energy A := by
  rw [changed,State.onAlgebra_mean,left_test,both,tensor_test,map_one,← left_test,
    purification_left]
  rfl

lemma return_physical (E : Exterior H.sites S)
    (h : Accurate (changed H E) (reference H) i δ) (A : Op (Bits I)) :
    ‖E.value H.energy (localOp i A) - H.target.mean (localOp i A)‖ ≤ δ*‖A‖ := by
  have v := (Within.tests h (leftOp (Bits I) (Bits I) A)).trans
    (mul_le_mul_of_nonneg_left (embed_norm _ _) (Within.nonneg h))
  rw [State.onAlgebra_mean,State.onAlgebra_mean,left_test,sites,both,tensor_test,
    map_one,← left_test,physical,reference,purification_left] at v
  exact v

end Scale
end Gibbs
