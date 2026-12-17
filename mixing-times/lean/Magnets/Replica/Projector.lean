import Magnets.Replica.Adjoint

/-! # Stability of the vectorized square root

The second copy carries the opposite signs since its insertions are transposed.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Replica
open scoped Kronecker
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}

open Alignment (vec vec_action vec_inner)

def projector (A : Op (Bits Λ)) := renameOp (split Λ) (Alignment.vec A * (Alignment.vec A)ᴴ)

lemma projector_entry (A : Op (Bits Λ)) (i j : Bits (twice Λ)) :
    projector A i j = A (split Λ i).1 (split Λ i).2 * conj (A (split Λ j).1 (split Λ j).2) := by
  change (Alignment.vec A * (Alignment.vec A)ᴴ) (split Λ i) (split Λ j) = _
  simp [Matrix.mul_apply,Alignment.vec]

lemma projector_cont : Continuous (projector (Λ:=Λ)) := by
  apply continuous_matrix
  intro i j
  simp only [projector_entry]
  fun_prop

lemma projector_plain (a : Plain A) : Plain (projector A) := by
  intro i j
  simp only [projector_entry,map_mul,a _ _]

lemma moment (A B C : Op (Bits Λ)) :
    trace (projector A * renameOp (split Λ) (B ⊗ₖ C)) = trace (Aᴴ * B * A * Cᵀ) := by
  rw [projector,← map_mul]
  have k (X : Op (Bits Λ × Bits Λ)) : trace (renameOp (split Λ) X) = trace X :=
    trace_relabel _ _
  rw [k]
  rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,vec_action,vec_inner]
  simp only [Matrix.mul_assoc]

lemma stable (a : Stable s A) : Stable (polar s) (projector A) := by
  intro F h
  have v : Interior s (F ∘ first) := fun i => h (first i)
  have w : Interior s (fun x => (F (second x))ᵀ) :=
    fun x => Pure.turn (h (second x))
  rw [test_apply,unweave,moment]
  have e := cross_test a.adj a v w
  exact e

theorem network (a : Network s A) : Network (polar s) (projector A) := by
  refine ⟨signs a.signs,?_,projector_plain a.real⟩
  exact a.closed.induct (P:=fun B => Closed (polar s) (projector B))
    ((Closed.isClosed _).preimage projector_cont) fun _ p => (stable p).closed

end Magnets.Lee.Replica
