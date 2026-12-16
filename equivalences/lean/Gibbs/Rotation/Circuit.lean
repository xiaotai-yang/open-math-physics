import Gibbs.Rotation.Law
import Gibbs.Register.Cone
import Gibbs.Grid.Error

/-! # Local rotations in arbitrary order, with a bounded-depth implementation -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

inductive Run (D : Layout d) (Λ : Region d) (z : ℕ) (b : Site d → Op (D.V Λ)) (δ : ℝ) :
    Region d → Op (D.V Λ) → Prop where
  | start : Run D Λ z b δ ∅ 1
  | step {p : Site d} {P : Region d} {U V : Op (D.V Λ)}
      (i : p ∉ P) (m : Run D Λ z b δ P U) (v : Turn (b p) V δ)
      (a : Local D (wide_sub : wide Λ z p ⊆ Λ) (b p))
      (l : Local D (wide_sub : wide Λ z p ⊆ Λ) V) :
      Run D Λ z b δ (insert p P) (U*V)

lemma Run.unit (h : Run D Λ z b δ P U) : U ∈ unitary _ := by
  induction h with
  | start => exact one_mem _
  | step _ _ v _ _ ih => exact (unitary _).mul_mem ih v.unit

lemma Run.parallel (h : Run D Λ z b δ P U) (j : Separate Λ z P) :
    Parallel D Λ z P U := by
  induction h with
  | start => exact .start
  | @step p P U V i _ v _ l m =>
    have e := m (j.sub (subset_insert p P))
    rw [(e.commutes (fresh_disjoint j i) l).eq]
    exact .step i e v.unit l

lemma Run.append (h : Run D Λ z b δ P U) (a : Run D Λ z b δ Q V)
    (j : Disjoint P Q) : Run D Λ z b δ (P ∪ Q) (U*V) := by
  induction a with
  | start => rwa [union_empty,mul_one]
  | @step p Q V X i _ v l g m =>
    rw [union_insert,← Matrix.mul_assoc]
    obtain ⟨e,f⟩ := disjoint_insert_right.mp j
    exact .step (by simp [i,e]) (m f) v l g

def Available (D : Layout d) (Λ : Region d) (z : ℕ) (b : Site d → Op (D.V Λ))
    (δ : ℝ) : Prop :=
  ∀ p ∈ Λ.image (index z), ∃ X : Op (D.V (wide Λ z p)),
    D.incl wide_sub X = b p ∧ Xᴴ = -X ∧ ‖X‖ ≤ δ

lemma per_color (a : Available D Λ z b δ) (k : P ⊆ Λ.image (index z)) :
    ∃ U, Run D Λ z b δ P U := by
  induction P using Finset.induction_on with
  | empty => exact ⟨_,.start⟩
  | @insert p P j ih =>
    obtain ⟨U,h⟩ := ih ((subset_insert _ _).trans k)
    obtain ⟨X,q,r,t⟩ := a p (k (mem_insert_self _ _))
    obtain ⟨V,v⟩ := make_turn r t
    have m := v.embed (D.incl (wide_sub : wide Λ z p ⊆ Λ))
    rw [q] at m
    exact ⟨_,.step j h m ⟨X,q⟩ (Local.at _ _ V)⟩

end Rotation
end Gibbs
