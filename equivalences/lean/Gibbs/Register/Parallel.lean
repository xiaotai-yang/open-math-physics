import Gibbs.Register.Propagation
import Gibbs.Grid.Zone

/-! # Disjoint gates commute with all untouched observables -/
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
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}
open Grid
variable {D : Layout d} {U V : Op (D.V Λ)} {z : ℕ} {p : Site d} {P : Region d}

inductive Parallel (D : Layout d) (Λ : Region d) (z : ℕ) :
    Region d → Op (D.V Λ) → Prop where
  | start : Parallel D Λ z ∅ 1
  | step {p : Site d} {P : Region d} {U V : Op (D.V Λ)}
      (i : p ∉ P) (b : Parallel D Λ z P U) (v : V ∈ unitary _)
      (l : Local D (wide_sub : wide Λ z p ⊆ Λ) V) :
      Parallel D Λ z (insert p P) (V*U)

lemma Parallel.unit (b : Parallel D Λ z P U) : U ∈ unitary _ := by
  induction b with
  | start => exact one_mem _
  | step _ _ v _ ih => exact (unitary _).mul_mem v ih

lemma Parallel.commutes (b : Parallel D Λ z P U)
    (a : ∀ p ∈ P, Disjoint (wide Λ z p) I) {i : I ⊆ Λ} (h : Local D i V) :
    Commute U V := by
  induction b with
  | start => exact Commute.one_left _
  | step _ _ _ l k =>
    exact (l.commutes h (a _ (mem_insert_self _ _))).mul_left
      (k (fun _ t => a _ (mem_insert_of_mem t)))

lemma fresh_disjoint (j : Separate Λ z (insert p P)) (g : p ∉ P) :
    ∀ q ∈ P, Disjoint (wide Λ z q) (wide Λ z p) := by
  intro q i
  exact j _ (mem_insert_of_mem i) _ (mem_insert_self _ _) (by rintro rfl;exact g i)

lemma Parallel.adjoint (b : Parallel D Λ z P U) (j : Separate Λ z P) :
    Parallel D Λ z P Uᴴ := by
  induction b with
  | start => rw [conjTranspose_one]; exact .start
  | @step p P U V i _ v l k =>
    have z := k (j.sub (subset_insert p P))
    rw [conjTranspose_mul,(z.commutes (fresh_disjoint j i) l.adjoint).eq]
    exact .step i z (Unitary.star_mem v) l.adjoint

end Register
end Gibbs
