import Gibbs.Replica.Register
import Gibbs.Replica.Frames

/-! # Independence of the observed part of one replica from the entire other copy -/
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

variable {b : Op H.Space →⋆ₐ[ℂ] Op μ}

def Detached (H : Sample d) (i : I ⊆ H.sites) (s : ℕ) (ε : ℝ) :=
  ∀ E : Exterior H.sites (hood H.sites I (6*s)),
    DistantProduct H E i (hood H.sites I (4*s)) ε

lemma detached_test (a : Detached H i s ε) (p : 0 ≤ ε)
    (r : CompactChange.Register g)
    (h : Agrees (hood_sub : hood H.sites I (6*s) ⊆ H.sites)
      (total H.sites H.D) g D.mat) {Y : Op μ} (k : Y.IsHermitian)
    (c : ∀ u : hood H.sites I (4*s) \ I ⊆ H.sites, ∀ X, Commute Y (g (localOp u X))) :
    ProductTest D.gibbs (g.comp (localOp i)) (reduce i H.target) ε Y := by
  obtain ⟨E,f,q,w⟩ := exterior r h
  have l : view E.m i = f.comp (g.comp (localOp i)) := by
    ext X : 1
    exact q _
  have v : FarTest H E i (hood H.sites I (4*s)) (f Y) := by
    intro u A
    rw [view,StarAlgHom.comp_apply,q]
    exact (c u A).map f
  have z := a E (f Y) (embed_hermitian f k) v
  rw [ProductTest,l,reset_embed,w,w] at z
  exact z.trans (mul_le_mul_of_nonneg_left (embed_norm f Y) p)

lemma independent (a : Detached H i s ε) (p : 0 ≤ ε)
    (r : CompactChange.Register g) (v : Together g b)
    (h : Agrees (hood_sub : hood H.sites I (6*s) ⊆ H.sites)
      (total H.sites H.D) g D.mat) :
    Within (D.gibbs.onAlgebra (see v i))
      ((reduce i H.target).prod (D.gibbs.onAlgebra (b.comp (localOp i)))) ε := by
  apply Together.joint_distance (f:=g.comp (localOp i)) (g:=b.comp (localOp i))
    (fun _ _ => v _ _) p
  intro Y k
  apply detached_test a p r h (embed_hermitian _ k)
  intro u X
  exact ((see_first v i).out u (Supported.of_local u X) sdiff_disjoint Y).symm

end Gibbs.Replica
