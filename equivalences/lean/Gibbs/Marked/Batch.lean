import Gibbs.Marked.Split
import Gibbs.Geometry.Interactions

/-! # Grouping local terms according to assigned boxes -/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
namespace Gibbs.Marked
variable {d r R k b : ℕ} {Λ X Y U T : Region d} {D V : Interaction d}
  {A B : Op (Bits Λ)} {J δ t : ℝ} {I : Finset (Region d)} {box : Region d → Region d}

def batch (Λ : Region d) (D : Interaction d) (I : Finset (Region d)) (box : Region d → Region d)
    (U : Region d) := ∑ X ∈ eligible I box U, term Λ D X

def Active (Λ : Region d) (D : Interaction d) :=
  (supports Λ).filter (fun X => D X ≠ 0)

lemma active_sub : Active Λ D ⊆ supports Λ := filter_subset _ _

lemma batch_full (h : ∀ X ∈ Active Λ D, box X ⊆ Λ) :
    batch Λ D (Active Λ D) box Λ = total Λ D := by
  have k : eligible (Active Λ D) box Λ = Active Λ D := filter_true_of_mem h
  rw [batch,k,total]
  exact sum_subset active_sub (fun X j e => by
    have g : D X = 0 := Classical.byContradiction fun n => e (mem_filter.mpr ⟨j,n⟩)
    rw [term_eq (mem_supports.mp j).2,g,map_zero])

lemma box_terms (i : I ⊆ supports Λ) (g : ∀ X ∈ I, X ⊆ box X)
    (v : X ∈ eligible I box U) : X ∈ supports Λ ∧ X ⊆ U ∧ X.Nonempty := by
  obtain ⟨j,u⟩ := mem_filter.mp v
  exact ⟨i j,(g _ j).trans u,(mem_supports.mp (i j)).1⟩

lemma batch_local (i : I ⊆ supports Λ) (g : ∀ X ∈ I, X ⊆ box X) (U : Region d) :
    Supported U (batch Λ D I box U) := by
  refine Supported.sum fun X j => ?_
  obtain ⟨a,s,_⟩ := box_terms i g j
  rw [term_eq (mem_supports.mp a).2]
  exact (Supported.of_local _ _).weaken s

lemma batch_herm (i : I ⊆ supports Λ) (h : HermitianOn Λ D) (box : Region d → Region d)
    (U : Region d) : (batch Λ D I box U).IsHermitian := by
  rw [IsHermitian,batch,conjTranspose_sum]
  apply sum_congr rfl
  intro X j
  have u := i (mem_filter.mp j).1
  rw [term_eq (mem_supports.mp u).2]
  exact (embed_hermitian _ (h X u)).eq

lemma batch_norm (i : I ⊆ supports Λ) (g : ∀ X ∈ I, X ⊆ box X)
    (a : Incident Λ D J) (u : U ⊆ Λ) : ‖batch Λ D I box U‖ ≤ J * U.card := by
  apply a.norm_sum u _ ((filter_subset _ _).trans i)
  intro X j
  obtain ⟨_,s,x,p⟩ := box_terms i g j
  exact not_disjoint_iff.mpr ⟨x,p,s p⟩

lemma batch_empty (Λ : Region d) (D : Interaction d) (i : I ⊆ supports Λ)
    (g : ∀ X ∈ I, X ⊆ box X) : batch Λ D I box ∅ = 0 := by
  refine sum_eq_zero fun X j => ?_
  obtain ⟨_,s,x,p⟩ := box_terms i g j
  exact (notMem_empty _ (s p)).elim


end Gibbs.Marked
