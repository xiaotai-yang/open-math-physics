import Magnets.Replica.Purify

/-! # Lifting observables to the physical copy preserves their support -/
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

omit [DecidableEq ι] in
lemma first_eq : first i = first j ↔ i = j :=
  ⟨fun h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)),congrArg first⟩

omit [DecidableEq ι] in
lemma second_eq : second i = second j ↔ i = j :=
  ⟨fun h => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)),congrArg second⟩

omit [DecidableEq ι] in
lemma separate : first i ≠ second j := fun h => Sum.inl_ne_inr (congrArg Subtype.val h)

lemma physical (i : Λ) (M : Op Bool) :
    atSite (first i) M = onFactor (split Λ) (atSite i M) := by
  rw [← weave_site (first i),unweave]
  simp only [Function.comp_def,first_eq,Ne.symm separate,if_false,weave_one,weave_site]
  rfl

lemma other (i : Λ) (M : Op Bool) :
    atSite (second i) M = renameOp (split Λ) (1 ⊗ₖ atSite i M) := by
  rw [← weave_site (second i),unweave]
  simp only [Function.comp_def,second_eq,separate,if_false,weave_one,weave_site]

lemma commutes (A : Op (Bits Λ)) (i : Λ) (M : Op Bool) :
    Commute (onFactor (split Λ) A) (atSite (second i) M) := by
  rw [other]
  have e : Commute (A ⊗ₖ (1:Op (Bits Λ))) ((1:Op (Bits Λ)) ⊗ₖ atSite i M) := by
    rw [Commute,SemiconjBy,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul,
      mul_one,mul_one]
  exact e.map (renameOp (split Λ))

def copy (S : Finset ι) : Finset (ι ⊕ ι) := S.image Sum.inl

lemma support (h : Supported S A) : Supported (copy S) (onFactor (split Λ) A) := by
  intro x e
  rcases cases x with ⟨i,rfl⟩|⟨i,rfl⟩
  · have z : i.val ∉ S :=
      fun w => (mem_sdiff.mp e).2 (mem_image_of_mem Sum.inl w)
    obtain ⟨p,q⟩ := h.off i z
    rw [CentralAt,onsite,onsite,physical,physical]
    exact ⟨p.map _,q.map _⟩
  · exact ⟨commutes _ _ _,commutes _ _ _⟩

end Magnets.Lee.Replica
