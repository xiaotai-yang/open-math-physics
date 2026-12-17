import Magnets.Decode.Normal
import Gibbs.Double.Tensor

/-! # Products of disjoint physical registers -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Remote Double
open scoped Kronecker
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

abbrev Embed (Λ : Region d) (α : Type) [Fintype α] [DecidableEq α] :=
  Op α →⋆ₐ[ℂ] Op (Bits Λ)

structure Register (I : Region d) (e : Embed Λ α) : Prop where
  localize : ∀ A, Supported I (e A)
  real : ∀ {A}, Lee.Plain A → Lee.Plain (e A)

namespace Register
variable {e : Embed Λ α} {w : Embed Λ β}

lemma grow (p : Register I e) (i : I ⊆ J) : Register J e :=
  ⟨fun _ => (p.localize _).weaken i,p.real⟩

lemma single (i : Λ) (t : i.val ∈ X) : Register X (atSite i) := by
  refine ⟨fun A => ?_,fun h => Lee.Plain.site h _⟩
  exact (Supported.of_local (singleton_subset_iff.mpr i.property)
    (renameOp (readBit i.val) A)).weaken (singleton_subset_iff.mpr t)

lemma same (p : Register I e) (q : Register J w) (h : Disjoint I J) : Together e w :=
  fun _ _ => local_commute (p.localize _) (q.localize _) h

lemma joint (p : Register I e) (q : Register J w) (t : Together e w) :
    Register (I ∪ J) t.joint := by
  constructor
  · intro A
    induction A using tensor_induction with
    | zero => rw [map_zero];exact local_zero _
    | add _ _ h k => rw [map_add];exact h.add k
    | tensor A B => rw [t.test];exact (p.localize A).product (q.localize B)
  intro A h
  change Lee.Plain (coupled e w A)
  apply Lee.Plain.sum
  intro i _
  apply Lee.Plain.sum
  intro k _
  refine (p.real (A:=blockMap i k A) ?_).mul (q.real ?_)
  · intro a b
    rw [blockMap_apply];exact h _ _
  intro a b
  simp [Matrix.single_apply]

lemma together (p : Register I e) (q : Register I w) (t : Together e w) :
    Register I t.joint := (p.joint q t).grow (union_subset (Subset.refl _) (Subset.refl _))

end Register

lemma _root_.Gibbs.Remote.Together.rgt {μ : Type} [Fintype μ] [DecidableEq μ]
    {e : Op α →⋆ₐ[ℂ] Op μ} {w : Op β →⋆ₐ[ℂ] Op μ}
    (t : Together e w) (A : Op β) : t.joint (rightOp _ _ A) = w A := by
  rw [right_test,t.right]

lemma _root_.Gibbs.Remote.Together.product {μ : Type} [Fintype μ] [DecidableEq μ]
    {e : Op α →⋆ₐ[ℂ] Op μ} {w : Op β →⋆ₐ[ℂ] Op μ}
    (t : Together e w) (A : Op α) (B : Op β) : t.joint (A ⊗ₖ B) = e A * w B :=
  t.test _ _

end Chiral
end Magnets
