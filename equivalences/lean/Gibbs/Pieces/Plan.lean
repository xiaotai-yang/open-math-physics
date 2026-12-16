import Gibbs.Pieces.Cleared

/-! # Ordered pieces and the decoupling estimate needed on each piece -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pieces
open Feedback Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {β : State ι} {X Y Z : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ} {n k d : ℕ}
  {e : Op ι →⋆ₐ[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
variable {Λ I J R U F W : Region d} {l : List (Region d)} {i : I ⊆ Λ} {r : R ⊆ Λ}
  {η ζ ω ξ θ ψ : State (Bits Λ)} {G H : Op (Bits Λ)} {c₀ c₁ : Region d → ℝ}
  {D E K N : Generator (Bits Λ)}
open CkgGap

def cover : List (Region d) → Region d
  | [] => ∅
  | I :: l => I ∪ cover l

lemma subset_cover (h : I ∈ l) : I ⊆ cover l := by
  induction l with
  | nil => simp at h
  | cons J l ih =>
    rw [cover]
    rcases List.mem_cons.mp h with e | v
    · exact e.symm ▸ subset_union_left
    · exact (ih v).trans subset_union_right

/-- The product test only needs access to the present piece and all later pieces. -/
def Isolated (η ζ : State (Bits Λ)) (i : I ⊆ Λ) (U : Region d) (a : ℝ) :=
  0 ≤ a ∧ ∀ G, G.IsHermitian → Supported (I ∪ U) G →
    ProductTest η (localOp i) (ζ.onAlgebra (localOp i)) a G

inductive Plan (η ζ : State (Bits Λ)) (c : Region d → ℝ) : List (Region d) → Prop
  | nil : Plan η ζ c []
  | cons {I l} (i : I ⊆ Λ) (v : Disjoint I (cover l))
      (g : Isolated η ζ i (cover l) (c I)) (p : Plan η ζ c l) : Plan η ζ c (I::l)

lemma Plan.subset (p : Plan η ζ c₀ l) : cover l ⊆ Λ := by
  induction p with
  | nil => exact empty_subset _
  | cons i _ _ _ ih => exact union_subset i ih

lemma Isolated.pays (h : Isolated η ζ i U a) (g : Cleared (I ∪ U) D) (s : Push D η ω)
    (t : Push (clear ζ i) ω θ) : trNorm (ω.mat-θ.mat) ≤ a := by
  apply comparison s g.ucp t (g.commute i subset_union_left ζ) h.1
  intro Y y
  exact h.2 _ (by rw [IsHermitian,←g.ucp.schwarz.star,y.eq]) (g.small Y)

/-- After stripping earlier factors, the same product test bounds the change
on the full register. -/
theorem advance (h : Isolated η ζ i U a) (g : Cleared (I ∪ U) D) (s : Push D η ω)
    (p : ω.Faithful) (q : ζ.Faithful) :
    ∃ θ, θ.Faithful ∧ Push (D * clear ζ i) η θ ∧
      Feedback.Reset ω.mat θ.mat (clear ζ i) ∧ trNorm (ω.mat-θ.mat) ≤ a := by
  obtain ⟨θ,t⟩ := (clear_ucp ζ i).process.output ω
  exact ⟨θ,keeps_positive p (State.onAlgebra_faithful q _) t,s.comp t,
    replacement t,h.pays g s t⟩

end Gibbs.Pieces
