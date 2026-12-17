import Magnets.Release.Theorem
import Gibbs.Alignment.Vector

/-! # Two copies as one system of spins -/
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

abbrev twice (Λ : Finset ι) := Λ.disjSum Λ

def first (i : Λ) : twice Λ := ⟨Sum.inl i.val,inl_mem_disjSum.mpr i.property⟩
def second (i : Λ) : twice Λ := ⟨Sum.inr i.val,inr_mem_disjSum.mpr i.property⟩

omit [DecidableEq ι] in
lemma cases (x : twice Λ) : (∃ i : Λ, x = first i) ∨ (∃ i : Λ, x = second i) := by
  rcases x with ⟨x|x,h⟩
  · exact Or.inl ⟨⟨x,inl_mem_disjSum.mp h⟩,rfl⟩
  · exact Or.inr ⟨⟨x,inr_mem_disjSum.mp h⟩,rfl⟩

def legs (Λ : Finset ι) : Λ ⊕ Λ ≃ twice Λ :=
  Equiv.ofBijective (Sum.elim first second) (by
    constructor
    · rintro (i|i) (j|j) e <;> have z := congrArg Subtype.val e
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj z))
      · exact False.elim (Sum.inl_ne_inr z)
      · exact False.elim (Sum.inr_ne_inl z)
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj z))
    · intro x
      rcases cases x with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩)

def split (Λ : Finset ι) : Bits (twice Λ) ≃ Bits Λ × Bits Λ :=
  (Equiv.arrowCongr (legs Λ).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def polar (s : ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim s (-s)

omit [DecidableEq ι] in
lemma signs (h : Signs s) : Signs (polar s) := by
  rintro (i|i)
  · exact h i
  · exact (h i).flip

lemma unweave (F : twice Λ → Op Bool) : weave F = renameOp (split Λ)
    (weave (F ∘ first) ⊗ₖ weave (F ∘ second)) := by
  ext i j : 1
  let f := fun x => F x (i x) (j x)
  have e := Fintype.prod_equiv (legs Λ) (f ∘ legs Λ) f (fun _ => rfl)
  rw [Fintype.prod_sum_type] at e
  exact e.symm

end Magnets.Lee.Replica
