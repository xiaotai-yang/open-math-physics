import Gibbs.Idle.Criterion
import Gibbs.LocalTest.Support

/-! # Generation of every local observable algebra by its single sites -/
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

structure Closed (P : Op μ → Prop) : Prop where
  scalar : ∀ z : ℂ, P (z • 1)
  plus : ∀ A B, P A → P B → P (A+B)
  times : ∀ A B, P A → P B → P (A*B)

lemma Closed.zero (h : Closed P) : P 0 := by simpa using h.scalar 0

lemma Closed.physical (h : Closed P) (f : Op (Bits Λ) →⋆ₐ[ℂ] Op μ)
    (i : I ⊆ Λ)
    (l : ∀ x (t : x ∈ I) (A : Op (Bits ({x} : Region d))),
      P (f (localOp (singleton_subset_iff.mpr (i t)) A))) (A : Op (Bits I)) :
    P (f (localOp i A)) := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨z,g⟩ := (Supported.full A).scalar
    rw [g,map_smul,map_one,map_smul,map_one]
    exact h.scalar _
  | @insert x I w ih =>
    have e := (singleton_subset_iff.mpr (mem_insert_self x I) : ({x} : Region d) ⊆ insert x I)
    have c : I = insert x I \ ({x} : Region d) := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_singleton]
      grind
    have t := (subset_insert x I).trans i
    have j := singleton_subset_iff.mpr (i (mem_insert_self x I))
    obtain ⟨p,g⟩ := split_joint j t (disjoint_singleton_left.mpr w) i e c
    rw [←Layer.return_op p A,←g]
    generalize renameOp p.symm A = B
    induction B using tensor_induction with
    | zero => rw [map_zero,map_zero];exact h.zero
    | add A B a b => rw [map_add,map_add];exact h.plus _ _ a b
    | tensor A B =>
      rw [Together.test,map_mul]
      exact h.times _ _ (l _ (mem_insert_self x I) A)
        (ih t (fun y m => l y (mem_insert_of_mem m)) B)


end Gibbs.Stack
