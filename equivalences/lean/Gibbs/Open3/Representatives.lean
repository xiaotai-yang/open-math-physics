import Gibbs.Open3.Pieces
import Mathlib.Data.Finset.Fold

/-! # Compact representatives for lists of defects -/
noncomputable section
open Finset Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d c n : ℕ} {Λ A B C F G X : Region d}
  {P Q : Finset (Region d)} {Z : Code Λ} {s t : Bits Λ} {H : Graph (Site d)}

local instance : Std.Commutative (combine (Λ := Λ)) := ⟨Parity.swap⟩
local instance : Std.Associative (combine (Λ := Λ)) := ⟨Parity.assoc⟩

/-- As in Decode.Correction, but with a free constant in the support radius. -/
def Realized (Z : Code Λ) (c : ℕ) (C : Region d) :=
  ∃ s, Z.read s = C ∧ Lives (hood Λ C (c*C.card)) s

def rep (Z : Code Λ) (c : ℕ) (C : Region d) :=
  if e : Realized Z c C then Classical.choose e else zeros Λ

def shift (Z : Code Λ) (c : ℕ) (P : Finset (Region d)) :=
  P.fold combine (zeros Λ) (rep Z c)

lemma Realized.props (u : Realized Z c C) :
    Z.read (rep Z c C) = C ∧ Lives (hood Λ C (c*C.card)) (rep Z c C) := by
  rw [rep,dif_pos u]
  exact Classical.choose_spec u

@[simp] lemma shift_empty (Z : Code Λ) (c : ℕ) : shift Z c ∅ = zeros Λ := fold_empty

lemma shift_insert (Z : Code Λ) (c : ℕ) (i : C ∉ P) :
    shift Z c (insert C P) = rep Z c C ⊻ shift Z c P := fold_insert i

lemma shift_join (Z : Code Λ) (c : ℕ) (i : Disjoint P Q) :
    shift Z c (P ∪ Q) = shift Z c P ⊻ shift Z c Q := by
  have k : shift Z c (P ∪ Q) ⊻ shift Z c (P ∩ Q) = shift Z c P ⊻ shift Z c Q :=
    fold_union_inter
  rwa [disjoint_iff_inter_eq_empty.mp i,shift_empty,Parity.add_zero] at k

lemma shift_read (u : ∀ C ∈ P, Realized Z c C) (p : Packed H P) :
    Z.read (shift Z c P) = flat P := by
  induction P using Finset.induction_on with
  | empty => simp [flat]
  | @insert C P i ih =>
    have j := subset_insert C P
    rw [shift_insert _ _ i,Z.plus,(u _ (mem_insert_self _ _)).props.1,
      ih (fun _ t => u _ (j t)) (p.shrink j),add_parts (packed_insert p i).disjoint,
      flat,flat,biUnion_insert]
    rfl

lemma shift_lives (u : ∀ C ∈ P, Realized Z c C)
    (i : ∀ C ∈ P, hood Λ C (c*C.card) ⊆ X) : Lives X (shift Z c P) := by
  induction P using Finset.induction_on with
  | empty => intro x _;simp
  | @insert C P j ih =>
    intro x a
    have k := subset_insert C P
    have b := mem_insert_self C P
    rw [shift_insert _ _ j,at_add,(u C b).props.2 x (fun t => a (i C b t)),
      ih (fun _ t => u _ (k t)) (fun _ t => i _ (k t)) x a,Bool.false_xor]

def Light (Z : Code Λ) (H : Graph (Site d)) (c n : ℕ) (F : Region d) :=
  Every H (fun C => C.card ≤ n ∧ Realized Z c C) F

lemma Light.rep (h : Light Z H c n F) :
    ∃ s, Z.read s = F ∧ Lives (hood Λ F (c*n)) s := by
  have u : ∀ C ∈ parts H F, Realized Z c C := fun _ i => (h _ i).2
  refine ⟨shift Z c (parts H F),(shift_read u (packed H F)).trans (flat_parts _ _),
    shift_lives u ?_⟩
  intro C i x j
  obtain ⟨t,y,l,k⟩ := mem_hood.mp j
  exact mem_hood.mpr ⟨t,y,(mem_parts.mp i).1 l,k.mono (Nat.mul_le_mul_left _ (h _ i).1)⟩

lemma Light.rest (h : Light Z H c n F) (j : Closed H F A) :
    Light Z H c n (F \ A) := Every.rest h j

lemma light_union (r : Remote H F G) :
    Light Z H c n (F ∪ G) ↔ Light Z H c n F ∧ Light Z H c n G :=
  every_union r

/-- A disjoint pair of representatives reduces the split to the empty fiber. -/
lemma split_by_reps (h : CanSplit Z ∅ ∅ A B)
    (f : Z.read s = F) (g : Z.read t = G)
    (u : Match B s (zeros Λ)) (v : Match A t (zeros Λ)) (i : Disjoint F G) :
    CanSplit Z F G A B := by
  intro w e
  have q : Z.read (w ⊻ (s ⊻ t)) = ∅ ∪ ∅ := by
    rw [Z.plus,Z.plus,e,f,g,add_parts i,symmDiff_self,union_empty]; rfl
  obtain ⟨r,a,b,k⟩ := h _ q
  refine ⟨r ⊻ t,?_,?_,?_⟩
  · rw [Z.plus,a,g,add_parts (disjoint_empty_left _),empty_union]
  · intro x j
    simp [b x j,v x j]
  intro x j
  simp [k x j,u x j]

end Gibbs.Open3
