import Gibbs.Exchange.Localized

/-! # One move with all previously exchanged pairs beyond the clean band -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {d R r s m n : ℕ} {Λ I Q T U W S A : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}
variable {g b : Op H.Space →⋆ₐ[ℂ] Op μ} (v : Together g b)
  {D : Energy μ} {a : S ⊆ H.sites} {L : Interaction d} {B C : Finset (Region d)}

lemma two_herm {Λ : Region d} {g b : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}
    (t : HermitianOn Λ L) : (baseline g b L).IsHermitian :=
  (embed_hermitian _ t.total).add (embed_hermitian _ t.total)

lemma move (h : Background v D L a) (t : HermitianOn H.sites L)
    (k : B ⊆ seam H.sites L W) (l : C ⊆ seam H.sites L W) (u : B ⊆ C)
    (i : I ⊆ H.sites) (q : Q ⊆ S) (m : Identical H.sites Q L H.D)
    (x : ∀ X ∈ B, Disjoint X Q) (y : ∀ X ∈ C\B, X ⊆ I) :
    Change H v i (q.trans a) (stage v D t k) (stage v D t l) := by
  obtain ⟨V,z,o,w⟩ := h
  obtain ⟨A,r,s⟩ := bounded_patch v t (sdiff_subset.trans l) i y
  let U := baseline g b L - baseline g b H.D + V + ∑ X ∈ B, delta v L W X
  have e : (stage v D t k).mat = baseline g b H.D + U := by
    rw [stage_mat,w]
    unfold U baseline
    abel
  refine ⟨0,A,U,isHermitian_zero,r,
    (((two_herm t).sub (two_herm H.herm)).add z).add (sum_herm v t k),
    fun Y => ((base_off v (q.trans a) m Y).add_left
      (see_smaller q o Y)).add_left (untouched v (q.trans a) k x Y),?_,?_⟩
  · rw [map_zero,add_zero,H.energy_mat]
    exact e
  rw [stage_add v D t k l u,e,s,H.energy_mat,add_right_comm]
  rfl

end Gibbs.Exchange
