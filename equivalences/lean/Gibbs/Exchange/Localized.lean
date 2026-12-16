import Gibbs.Exchange.Toggle

/-! # Swaps confined to one block and distant changes of the background -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {d R r s m n : ℕ} {Λ I Q T U W S A : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}
variable {g b : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} (v : Together g b)
variable {L : Interaction d} {B C : Finset (Region d)} {X : Region d}
variable {D : Energy μ} {a : S ⊆ Λ}

lemma bounded_patch (t : HermitianOn Λ L) (k : C ⊆ seam Λ L W)
    (i : I ⊆ Λ) (c : ∀ X ∈ C, X ⊆ I) :
    ∃ A : Op (Twin I), A.IsHermitian ∧ ∑ X ∈ C, delta v L W X = see v i A := by
  classical
  let P (X : Region d) := if p : X ⊆ I then
    inclusion p (Patch.flip X W (tandem (L X)) - tandem (L X)) else 0
  refine ⟨∑ X ∈ C, P X,?_,?_⟩
  · rw [Matrix.IsHermitian,conjTranspose_sum]
    refine sum_congr rfl fun X u => ?_
    dsimp [P]
    rw [dif_pos (c X u)]
    exact (embed_hermitian _ (local_herm t (seam_sub (k u)) W)).eq
  rw [map_sum]
  refine sum_congr rfl fun X u => ?_
  dsimp [P]
  rw [dif_pos (c X u),← StarAlgHom.comp_apply, see_sub]
  exact delta_eq v L _ W

lemma untouched (q : Q ⊆ Λ) (k : B ⊆ seam Λ L W) (x : ∀ X ∈ B, Disjoint X Q) (Y) :
    Commute (∑ X ∈ B, delta v L W X) (see v q Y) := by
  apply Commute.sum_left
  intro X u
  rw [delta_eq v L (mem_supports.mp (seam_sub (k u))).2]
  exact see_disjoint v _ _ (x X u) _ _

def Identical (Λ Q : Region d) (L M : Interaction d) :=
  ∀ X ∈ supports Λ, L X ≠ M X → Disjoint X Q

lemma base_off {M : Interaction d} (q : Q ⊆ Λ) (m : Identical Λ Q L M) (Y) :
    Commute (baseline g b L - baseline g b M) (see v q Y) := by
  rw [baseline_sum,baseline_sum,←sum_sub_distrib]
  apply Commute.sum_left
  intro X u
  have r := (mem_supports.mp u).2
  rw [coupled_eq v L r,coupled_eq v M r,←map_sub]
  by_cases y : L X = M X
  · rw [y,sub_self,map_zero]
    exact Commute.zero_left _
  exact see_disjoint v _ _ (m X u y) _ _

end Gibbs.Exchange
