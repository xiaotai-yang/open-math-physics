import Gibbs.Exchange.Seam

/-! # Intermediate Gibbs states for any subset of exchanged pairs -/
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

lemma local_herm (t : HermitianOn Λ L) (k : X ∈ supports Λ) (W : Region d) :
    (Patch.flip X W (tandem (L X)) - tandem (L X)).IsHermitian :=
  (embed_hermitian _ (tandem_herm (t X k))).sub (tandem_herm (t X k))

lemma sum_herm (t : HermitianOn Λ L) (h : B ⊆ seam Λ L W) :
    (∑ X ∈ B, delta v L W X).IsHermitian := by
  rw [Matrix.IsHermitian,conjTranspose_sum]
  apply sum_congr rfl
  intro X m
  have k := seam_sub (h m)
  rw [delta_eq v L (mem_supports.mp k).2]
  exact (embed_hermitian _ (local_herm t k W)).eq

variable (D : Energy μ)

def stage (t : HermitianOn Λ L) (h : B ⊆ seam Λ L W) :=
  Energy.ofHermitian (D.mat + ∑ X ∈ B, delta v L W X) (D.hermitian.add (sum_herm v t h))

lemma stage_mat (t : HermitianOn Λ L) (h : B ⊆ seam Λ L W) :
    (stage v D t h).mat = D.mat + ∑ X ∈ B, delta v L W X := Energy.ofHermitian_mat _ _

lemma stage_add (t : HermitianOn Λ L) (h : B ⊆ seam Λ L W)
    (l : C ⊆ seam Λ L W) (u : B ⊆ C) :
    (stage v D t l).mat = (stage v D t h).mat + ∑ X ∈ C\B, delta v L W X := by
  rw [stage_mat,stage_mat,add_assoc,add_comm (∑ X ∈ B, _),sum_sdiff u]

def Background (L : Interaction d) (s : S ⊆ Λ) :=
  ∃ V : Op μ, V.IsHermitian ∧ (∀ Y, Commute V (see v s Y)) ∧
    D.mat = (g (total Λ L) + b (total Λ L)) + V

end Gibbs.Exchange
