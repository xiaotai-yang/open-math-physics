import Gibbs.Stack.Generate

/-! # A one-site criterion for the doubled register -/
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

abbrev Here (i : I ⊆ Λ) (N : Op (Patch.Rep Λ)) := Local (Layout.data d) i N

lemma Closed.doubled {P : Op (Patch.Rep Λ) → Prop} (h : Closed P)
    (l : ∀ x (t : x ∈ I), ∀ {B}, Here (singleton_subset_iff.mpr (i t)) B → P B)
    (m : Here i N) : P N := by
  obtain ⟨A,g⟩ := m
  have t : tensorOp (localOp i) (localOp i) A = N := g
  rw [←t]
  clear t g
  change Op (Bits I × Bits I) at A
  induction A using tensor_induction with
  | zero => rw [map_zero];exact h.zero
  | add A B a b => rw [map_add];exact h.plus _ _ a b
  | tensor A B =>
    rw [tensor_test,←Register.left_right]
    refine h.times _ _ (h.physical _ i ?_ A) (h.physical _ i ?_ B)
    · intro x t X
      apply l x t
      refine ⟨X ⊗ₖ 1,?_⟩
      change tensorOp (localOp _) (localOp _) _ = _
      rw [tensor_test,map_one,left_test]
    intro x t X
    apply l x t
    refine ⟨1 ⊗ₖ X,?_⟩
    change tensorOp (localOp _) (localOp _) _ = _
    rw [tensor_test,map_one,right_test]

lemma identity (D : Layout d) (i : I ⊆ Λ) : Local D i 1 := ⟨1,map_one _⟩

lemma Closed.direct (D : Layout d) (i : I ⊆ Λ) (f : Op μ →⋆ₐ[ℂ] Op (D.V Λ)) :
    Closed (fun X => Local D i (f X)) where
  scalar z := by rw [map_smul,map_one]; exact Shell.scale (identity _ _) _
  plus _ _ a b := by rw [map_add];exact a.add b
  times _ _ a b := by rw [map_mul];exact a.mul b


end Gibbs.Stack
