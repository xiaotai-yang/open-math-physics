import Gibbs.Cascade.Adjoint

/-! # Truncating the placed unitary with no spectator dimension factor -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cascade
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Sandwich Direct
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {A : Op μ} {F : Family d}
variable {W Y Z : Op (D.V Λ)} {N : ℕ}
  {f g : Op (D.V Λ) →⋆ₐ[ℂ] Op (D.V Λ)}

lemma accuracy (l : Placement D Λ Q s r) (g : r ≤ N)
    (u : W ∈ unitary _) (q : QuasiLocal D W C c) (v : Cutoff d N p C c) :
    Accurate (Layout.data (d+1)) (Λ:=Q) (Triple.pull (map_unitary l.map u)) N p := by
  intro x m A k t
  obtain ⟨V,b,h⟩ := q m
  have j := l.reach b (g.trans k) le_rfl
  have a := h l.map (l.placed t) (down_small (each_small Q x (2*m)))
  refine ⟨back (l.map V) A,(j.pull _ t).up (double_hood (by omega)) _,?_⟩
  have z := a.2
  rw [dist_comm,dist_eq_norm] at z
  erw [Triple.pull_apply]
  exact v.price k (norm_nonneg _) z

theorem embedded (l : Placement D Λ Q s r) (g : r ≤ N)
    (u : W ∈ unitary _) (q : QuasiLocal D W C c) (v : Cutoff d N p C c) :
    Both (Layout.data (d+1)) (Λ:=Q) (l.map W) p (gain N p) := by
  refine ⟨map_unitary l.map u,Accurate.controls (accuracy l g u q v) v.one,?_⟩
  apply forward
  intro x n a A k t
  have j := Accurate.controls (accuracy l g (Unitary.star_mem u) (opposite q) v) v.one k t
  rw [Triple.pull_apply] at j ⊢
  erw [embed_star l.map W] at j
  exact j

end Gibbs.Cascade
