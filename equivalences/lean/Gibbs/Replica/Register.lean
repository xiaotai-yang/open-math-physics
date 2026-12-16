import Gibbs.CompactChange.Register
import Gibbs.Remote.Trace

/-! # View a single replica as a Gibbs state with arbitrary exterior -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

open Double Remote
variable {d R r s m n : ℕ} {Λ I Q T U : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}
open CompactChange Contraction
variable {g : Op H.Space →⋆ₐ[ℂ] Op μ} [Nonempty μ] {D : Energy μ} {i : I ⊆ H.sites}

lemma exterior {u : U ⊆ H.sites} (r : CompactChange.Register g)
    (h : Agrees u (total H.sites H.D) g D.mat) :
    ∃ (E : Exterior H.sites U) (f : Op μ →⋆ₐ[ℂ] Op (H.Space × Bath E.m)),
      (∀ A, leftOp H.Space (Bath E.m) A = f (g A)) ∧
      ∀ A, (E.energy H.energy).gibbs.mean (f A) = D.gibbs.mean A := by
  obtain ⟨m,x,q⟩ := r
  have e : Agrees u (total H.sites H.D) (leftOp H.Space (Bath m)) (D.relabel x).mat := by
    intro A
    rw [q,q,Energy.relabel_mat]
    have k := (h A).map (renameOp x)
    rw [map_sub] at k
    exact k
  refine ⟨Flag.place u e,renameOp x,q,fun A => ?_⟩
  apply ((D.relabel x).mean_eq_of_mat_eq (Flag.place_mat e) _).trans
  rw [Energy.relabel_gibbs]
  exact D.gibbs.relabel_mean x A

lemma marginal (a : InsensitiveAt H I i s δ)
    (r : CompactChange.Register g) (h : Agrees (hood_sub : hood H.sites I s ⊆ H.sites)
      (total H.sites H.D) g D.mat) :
    Within (D.gibbs.onAlgebra (g.comp (localOp i))) (reduce i H.target) δ := by
  obtain ⟨E,f,q,w⟩ := exterior r h
  rw [Within,← State.tests_iff]
  intro X
  rw [State.onAlgebra_mean,StarAlgHom.comp_apply,←w,←q]
  have t := a E X
  rw [reduce_mean]
  exact t

end Gibbs.Replica
