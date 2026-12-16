import Gibbs.Register.Tensor

/-! # Finite site registers with nested local algebras -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Register
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}

structure Layout (d : ℕ) where
  V : Region d → Type
  fin : ∀ Λ, Fintype (V Λ)
  dec : ∀ Λ, DecidableEq (V Λ)
  live : ∀ Λ, Nonempty (V Λ)
  incl : ∀ {I Λ}, I ⊆ Λ → Op (V I) →⋆ₐ[ℂ] Op (V Λ)
  chain : ∀ {I T Λ} (i : I ⊆ T) (t : T ⊆ Λ), (incl t).comp (incl i) = incl (i.trans t)
  apart : ∀ {I T Λ} (i : I ⊆ Λ) (t : T ⊆ Λ), Disjoint I T → Together (incl i) (incl t)
  factor : ∀ {I Λ}, I ⊆ Λ → V Λ ≃ V I × V (Λ \ I)

attribute [instance] Layout.fin Layout.dec Layout.live

namespace Layout

def pair (D G : Layout d) : Layout d where
  V Λ := D.V Λ × G.V Λ
  fin _ := inferInstance
  dec _ := inferInstance
  live _ := inferInstance
  incl i := tensorOp (D.incl i) (G.incl i)
  chain i j := by rw [tensor_comp,D.chain,G.chain]
  apart i j b := tensor_commute (D.apart i j b) (G.apart i j b)
  factor i := ((D.factor i).prodCongr (G.factor i)).trans (Equiv.prodProdProdComm _ _ _ _)

def data (d : ℕ) : Layout d where
  V Λ := Patch.Rep Λ
  fin _ := inferInstance
  dec _ := inferInstance
  live _ := inferInstance
  incl i := sites i
  chain i t := sites_trans i t
  apart i j b := separate i j b
  factor i := paired_split (Gibbs.split i)

variable (D G : Layout d)

lemma pair_test (i : I ⊆ Λ) (A : Op (D.V I)) (B : Op (G.V I)) :
    (D.pair G).incl i (A ⊗ₖ B) = D.incl i A ⊗ₖ G.incl i B :=
  tensor_test _ _ _ _

lemma nest (i : I ⊆ T) (t : T ⊆ Λ) (A : Op (D.V I)) :
    D.incl t (D.incl i A) = D.incl (i.trans t) A := by
  rw [← StarAlgHom.comp_apply,D.chain]

lemma from_outside (i : I ⊆ Λ) {A : Op (D.V Λ)}
    (q : Fixed (D.incl (sdiff_subset : Λ \ I ⊆ Λ)) A) :
    ∃ X, D.incl i X = A :=
  place (D.apart i _ sdiff_disjoint.symm) (D.factor i) q

end Layout

end Register
end Gibbs
