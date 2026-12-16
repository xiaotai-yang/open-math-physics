import Gibbs.Stack.Placement

/-! # Concatenating adjacent layers preserves both directions of support -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Stack
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {N : Op (Patch.Rep Λ)} {W : Op (D.V Λ)}

lemma combine (l : Placement D Λ Q s m) (g : Placement G Λ Q (s+m) k)
    (i : I ⊆ Λ) (A : Op ((D.pair G).V I))
    (b : slab I s (m+k) ⊆ Q) :
    Here b ((compatible l g).joint ((D.pair G).incl i A)) := by
  have a : slab I s m ⊆ slab I s (m+k) := by rw [add];exact subset_union_left
  have t : slab I (s+m) k ⊆ slab I s (m+k) := by rw [add];exact subset_union_right
  change Here b ((compatible l g).joint (tensorOp (D.incl i) (G.incl i) A))
  change Op (D.V I × G.V I) at A
  induction A using tensor_induction with
  | zero => rw [map_zero,map_zero];exact Local.zero _ _
  | add X Y x y => rw [map_add,map_add];exact x.add y
  | tensor X Y =>
    rw [tensor_test,Together.test]
    exact ((l.direct (Local.at _ _ _)).up a b).mul ((g.direct (Local.at _ _ _)).up t b)

def join (l : Placement D Λ Q s m) (g : Placement G Λ Q (s+m) k) :
    Placement (D.pair G) Λ Q s (m+k) where
  inside := by rw [add];exact union_subset l.inside g.inside
  map := (compatible l g).joint
  direct := by
    rintro I i A ⟨X,rfl⟩
    exact combine l g i X _
  cover := by
    intro z t Y a
    have u := t
    rw [add,mem_union] at u
    rcases u with h|h
    · obtain ⟨X,b,e⟩ := l.cover h a
      exact ⟨_,b.left G,((compatible l g).left X).trans e⟩
    obtain ⟨X,b,e⟩ := g.cover h a
    refine ⟨_,b.right D,?_⟩
    rw [right_test]
    exact ((compatible l g).right X).trans e


end Gibbs.Stack
