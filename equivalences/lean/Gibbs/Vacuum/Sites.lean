import Gibbs.Vacuum.Pure
import Gibbs.Register.Bell

/-! # Vacuum tests on a finite set of sites -/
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
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}
variable {D : Layout d} {v : Vacuum D} {i : I ⊆ Λ} {t : T ⊆ Λ} {ω : State (D.V Λ)} {δ ε : ℝ}

def successOn (v : Vacuum D) (i : I ⊆ Λ) := D.incl i (v.state I).mat
def failOn (v : Vacuum D) (i : I ⊆ Λ) := 1-v.successOn i
def loss (v : Vacuum D) (ω : State (D.V Λ)) (i : I ⊆ Λ) :=
  (ω.mean (v.failOn i)).re

lemma passes (v : Vacuum D) (i : I ⊆ Λ) :
    Projection (v.successOn i) := (proj (v.pure _)).embed _

lemma failure (v : Vacuum D) (i : I ⊆ Λ) : Projection (v.failOn i) :=
  (v.passes i).other

lemma no_loss (v : Vacuum D) (i : I ⊆ Λ) :
    (v.state Λ).mean (v.failOn i) = 0 := by
  have h := same_tests (v.read i) (v.state I).mat
  rw [State.onAlgebra_mean,hit (v.pure _)] at h
  rw [failOn,successOn,State.mean_diff,State.mean_one,h,sub_self]

lemma distance (h : v.loss ω i ≤ δ) :
    Within (ω.onAlgebra (D.incl i)) (v.state I) (4*sqrt δ) := by
  apply pure_distance (v.pure _)
  rw [State.onAlgebra_mean,map_sub,map_one]
  exact h

lemma empty_size (D : Layout d) : Fintype.card (D.V ∅) = 1 := by
  have a := Fintype.card_congr (D.factor (Subset.refl (∅ : Region d)))
  rw [Fintype.card_prod,sdiff_self] at a
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos (a.symm.trans (mul_one _).symm)

lemma loss_empty (v : Vacuum D) (ω : State (D.V Λ)) :
    v.loss ω (empty_subset Λ) = 0 := by
  obtain ⟨e⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (empty_size D)
  letI := e
  have a : (v.state ∅).mat = 1 := by
    ext i j : 1
    rw [Subsingleton.elim i (default : D.V ∅),Subsingleton.elim j (default : D.V ∅),
      one_apply,if_pos rfl]
    simpa only [Matrix.trace,diag_apply,Fintype.sum_unique] using (v.state ∅).trace_mat
  rw [loss,failOn,successOn,a,map_one,sub_self,State.mean_zero,Complex.zero_re]

end Vacuum
end Register
end Gibbs
