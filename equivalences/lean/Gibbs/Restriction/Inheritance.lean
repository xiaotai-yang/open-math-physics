import Gibbs.Restriction.WithBath
import Gibbs.Tables.Spatial

/-! # Transfer boundary insensitivity to a family of isolated components -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Restriction
open Contraction Recovery

variable {d m r R : ℕ} {Λ Q I : Region d} {H T : Sample d} {F G : Family d} {J δ : ℝ}


lemma Isolated.insensitive {h : T.sites ⊆ H.sites} (l : Isolated (H:=H) (T:=T) h)
    (i : I ⊆ T.sites) (v : InsensitiveAt H I (i.trans h) r δ) :
    InsensitiveAt T I i r δ := by
  intro E A
  rw [← value l E,← ground l,localOp_trans]
  exact v _ _

theorem inherit_boundary (b : Boundary F)
    (l : ∀ T ∈ G, ∃ H ∈ F, ∃ h : T.sites ⊆ H.sites, Isolated (H:=H) (T:=T) h) :
    Boundary G := by
  intro a
  obtain ⟨C,c,p,q,w⟩ := b a
  refine ⟨C,c,p,q,?_⟩
  intro r T t I i e m
  obtain ⟨H,f,h,k⟩ := l _ t
  exact k.insensitive i (w r H f I (i.trans h) e m)

lemma separated (h : T.sites ⊆ H.sites)
    (e : ∀ X ∈ supports T.sites, H.D X = T.D X)
    (f : ∀ X ∈ crossing H.sites T.sites, H.D X = 0) :
    Isolated (T:=T) (H:=H) h := by
  have t : total T.sites H.D = total T.sites T.D := by
    refine sum_congr rfl fun X b => ?_
    rw [term_eq (mem_supports.mp b).2,term_eq (mem_supports.mp b).2,e _ b]
  have s : ∑ X ∈ crossing H.sites T.sites, term H.sites H.D X = 0 := by
    refine sum_eq_zero fun X b => ?_
    rw [term_eq (mem_supports.mp (mem_sdiff.mp b).1).2,f _ b,map_zero]
  unfold Isolated
  rw [Sample.energy_mat,Sample.energy_mat,Sample.piece_mat,crossing_decomp h,s,zero_add,t]

end Gibbs.Restriction
