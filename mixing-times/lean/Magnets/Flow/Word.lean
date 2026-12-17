import Magnets.Flow.Cost

/-! # Products of pulses at distinct sites -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)

inductive Word (s : Site 2 → ℝ) (δ : ℝ) :
    Region 2 → Op (Bits Λ) → Prop where
  | nil : Word s δ ∅ 1
  | atom {i : Λ} {P : Op (Bits Λ)} {t : ℝ} :
      Point s i P → |t| ≤ δ → Word s δ {i.val} (tilt P t)
  | pair {S T : Region 2} {A G : Op (Bits Λ)} :
      Word s δ S A → Word s δ T G → Disjoint S T → Word s δ (S ∪ T) (A*G)

lemma Word.support (w : Word s δ S A) : Supported S A := by
  induction w with
  | nil => exact Supported.one _
  | atom p _ => exact supp_add (Supported.one _) (supp_mul p.support _)
  | pair _ _ _ a b => exact a.product b

lemma Word.real (w : Word s δ S A) : Plain A := by
  induction w with
  | nil => exact Plain.one
  | atom p t =>
    obtain ⟨q,rfl⟩ := p.dir
    exact Plain.one.add ((plain_insert s _ q).scale _)
  | pair _ _ _ a b => exact a.mul b

def unused (L : Finset Λ) (S : Region 2) := L \ indices Λ S
def Free (L : Finset Λ) (S : Region 2) := ∀ i : Λ, i.val ∈ S → i ∈ L

lemma mem_unused : i ∈ unused L S ↔ i ∈ L ∧ i.val ∉ S := by
  simp [unused,mem_indices]
lemma unused_empty (L : Finset Λ) : unused L ∅ = L := by
  ext i; simp [mem_unused]
lemma unused_single (L : Finset Λ) (i : Λ) : unused L {i.val} = L.erase i := by
  ext j; simp only [mem_unused,mem_singleton,mem_erase,ne_eq,Subtype.ext_iff,and_comm]
lemma unused_union (L : Finset Λ) (S T : Region 2) :
    unused L (S ∪ T) = unused (unused L S) T := by
  ext i; simp only [mem_unused,mem_union,not_or,and_assoc]
lemma Free.part (p : Free L (S ∪ T)) : Free L S :=
  fun _ i => p _ (mem_union_left _ i)
lemma Free.rest (p : Free L (S ∪ T)) (d : Disjoint S T) : Free (unused L S) T :=
  fun _ i => mem_unused.mpr ⟨p _ (mem_union_right _ i),disjoint_left.mp d.symm i⟩

end Magnets.Lee.Flow
