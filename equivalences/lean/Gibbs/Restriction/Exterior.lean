import Gibbs.Contraction.Inclusion

/-! # An exterior on an open part extends with its bath unchanged -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Restriction
open Contraction Recovery

variable {d m r R : ℕ} {Λ Q I : Region d} {H T : Sample d} {F G : Family d} {J δ : ℝ}


lemma disjoint (r : ℕ) (Λ Q I : Region d) :
    Disjoint (hood Λ I r) (Q \ hood Q I r) := by
  apply disjoint_left.mpr
  intro x h v
  obtain ⟨t,w⟩ := mem_sdiff.mp v
  exact w (mem_hood.mpr ⟨t,(mem_hood.mp h).2⟩)

lemma outside (h : Q ⊆ Λ) (E : Exterior Q (hood Q I r)) :
    Outside (hood Λ I r) (keep E.m h E.V) := by
  obtain ⟨Y,_,t⟩ := exterior_inside hood_sub E.off E.herm
  intro i A
  change keep E.m (sdiff_subset : Q \ hood Q I r ⊆ Q) Y = E.V at t
  rw [←t,←StarAlgHom.comp_apply,keep_trans]
  exact (across i _ (disjoint r Λ Q I) A Y).symm

def extend (h : Q ⊆ Λ) (E : Exterior Q (hood Q I r)) : Exterior Λ (hood Λ I r) :=
  ⟨E.m,keep E.m h E.V,embed_hermitian _ E.herm,outside h E⟩

end Gibbs.Restriction
