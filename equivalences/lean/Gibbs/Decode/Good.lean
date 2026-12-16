import Gibbs.Decode.Correction

/-! # Outside a rare event the corrected spin string is flat -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Decode
local infixl:64 " ⊻ " => combine
variable {d R L n a : ℕ} {Λ A B C S T X Y : Region d}
  {x y z : Site d} {Z : Code Λ} {p : ℝ} {s t u : Bits Λ}

def Wide (Λ : Region d) (n : ℕ) :=
  ∃ x ∈ Λ, ∃ y ∈ Λ, ¬Near (290*n) x y
def Repairs (Z : Code Λ) := Gluing.Repair Z 2 6 50 120
def blocks (A : Region d) := parts (grid id 50) A
def adjustment (Z : Code Λ) (s : Bits Λ) := collect Z (blocks (Z.read s))
def corrected (Z : Code Λ) (s : Bits Λ) := s ⊻ adjustment Z s

lemma space (p : Wide Λ n) (v : Small C (50*C.card)) (j : C.card < n) :
    Gluing.Room Λ C (120*C.card) := by
  obtain ⟨x,i,y,h,u⟩ := p
  by_contra g
  unfold Gluing.Room at g
  push Not at g
  obtain ⟨w,b,o⟩ := g _ i
  obtain ⟨z,l,k⟩ := g _ h
  exact u (((o.symm.trans (v w b z l)).trans k).mono (by omega))

lemma possible (p : Wide Λ n) (r : Repairs Z) (o : Good Z 50 n s)
    (i : C ∈ blocks (Z.read s)) : CanFix Z C (fix Z C) := by
  have j := mem_parts.mp i
  have v : Small C (50*C.card) := fun _ u _ t => Polymer.width j.2.2 u t
  have f : C ⊆ Λ := j.1.trans ((Z.sub s).trans Z.inside)
  have z : Z.read s ∩ hood Λ C 50 ⊆ C := by
    intro y m
    obtain ⟨_,x,h,n⟩ := mem_hood.mp (mem_inter.mp m).2
    exact j.2.1 _ h _ (mem_inter.mp m).1 n
  obtain ⟨u,h,l⟩ := r.remove C f j.2.2.1 v (space p v (o _ i)) s z
  rw [inter_eq_right.mpr j.1] at h
  exact fixed ⟨u,h,l⟩

lemma flat_corrected (p : Wide Λ n) (r : Repairs Z) (o : Good Z 50 n s) :
    Z.read (corrected Z s) = ∅ := by
  rw [corrected,Z.plus,adjustment,collect_read (fun _ i => possible p r o i)
    (packed (grid id 50) _),blocks,flat_parts,symmDiff_self]
  rfl

lemma translate (v : Z.read t = ∅) (s : Bits Λ) :
    corrected Z (s ⊻ t) = corrected Z s ⊻ t := by
  have h : Z.read (s ⊻ t) = Z.read s := (Z.plus s t).trans (by rw [v];exact symmDiff_bot _)
  rw [corrected,corrected,adjustment,adjustment,h,Parity.assoc,Parity.assoc,Parity.swap t]


end Gibbs.Decode
