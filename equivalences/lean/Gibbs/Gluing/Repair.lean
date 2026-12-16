import Gibbs.Bicolor.Criterion

/-! # Local repair assumptions for a binary constraint -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Polymer Gibbs.Bicolor
open scoped Classical symmDiff
namespace Gibbs.Gluing
variable {d k a c R L r j : ℕ} {Λ A B C D X Y F G : Region d}
  {P Q U V : Finset (Region d)} {x y : Site d} {Z : Code Λ} {s t u : Bits Λ}
local infixl:64 " ⊻ " => combine

/-- A distance large enough to fit a box around C, and still leave an exterior point. -/
def Room (Λ C : Region d) (r : ℕ) := ∃ x ∈ Λ, ∀ y ∈ C, ¬Near r y x

structure Sizes (k a R c L : ℕ) : Prop where
  reach : k ≤ a
  margin : 8*a ≤ R
  room : R ≤ c
  far : 4*c ≤ L

/-- For a small cluster, remove its defects locally. In a defect-free
neighborhood copy the field there by a flat field with a fixed collar. -/
structure Repair (Z : Code Λ) (k a R c : ℕ) : Prop where
  remove : ∀ C ⊆ Λ, C.Nonempty → Small C (R*C.card) → Room Λ C (c*C.card) →
    ∀ s, Z.read s ∩ hood Λ C R ⊆ C →
    ∃ t, Z.read t = Z.read s ∩ C ∧ Lives (hood Λ C (c*C.card)) t
  copy : ∀ C ⊆ Λ, C.Nonempty → Small C (R*C.card) → Room Λ C (c*C.card) →
    ∀ s, Disjoint (Z.read s) (hood Λ C (c*C.card)) →
    ∃ t, Z.read t = ∅ ∧ Match (hood Λ C k) t s ∧ Lives (hood Λ C a) t

/-- The extra hypothesis used only when there are two external observables. -/
def Ground (Z : Code Λ) (a : ℕ) :=
  ∀ X ⊆ Λ, ∀ Y ⊆ Λ, Apart a X Y → CanSplit Z ∅ ∅ X Y

lemma peel_empty (Z : Code Λ) : CanSplit Z ∅ ∅ ∅ ∅ := by
  intro s _
  exact ⟨zeros _,Z.zero,fun _ _ => rfl,fun _ h => (notMem_empty _ h).elim⟩

lemma disjoint (g : Apart r A B) (v : j ≤ r) : Disjoint (hood Λ A j) B := by
  apply disjoint_left.mpr
  intro x h i
  obtain ⟨_,y,o,n⟩ := mem_hood.mp h
  exact g _ o _ i (n.mono v)

lemma dismiss (p : Apart r A B) (v : j+k ≤ r) : Disjoint (hood Λ A j) (hood Λ B k) := by
  apply disjoint_left.mpr
  intro x h i
  obtain ⟨_,y,o,n⟩ := mem_hood.mp h
  obtain ⟨_,z,b,m⟩ := mem_hood.mp i
  exact p _ o _ b ((n.trans m.symm).mono v)


end Gibbs.Gluing
