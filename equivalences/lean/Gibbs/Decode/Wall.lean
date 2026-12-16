import Gibbs.Decode.Local
import Gibbs.Gauge.Family

/-! # Local decoding also works when an exterior column has been flipped -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Decode
local infixl:64 " ⊻ " => combine
variable {d R L n a : ℕ} {Λ A B C S T X Y : Region d}
  {x y z : Site d} {Z : Code Λ} {p : ℝ} {s t u : Bits Λ}
open Gibbs.Gauge Gibbs.Gluing
variable {W : Forms.Box d} {I : Finset (Fin d)}

def tube (Λ X : Region d) (n : ℕ) := hood Λ X (221*n)

lemma nearby (g : Holds W Λ) (l : 0 < n)
    (k : Match (tube Λ X n) s t) :
    Same ((code W I Λ).read s) ((code W I Λ).read t) X n := by
  intro x a y o
  apply read_near g
  intro i j
  obtain ⟨_,z,v,q⟩ := mem_hood.mp j
  rw [mem_singleton.mp v] at q
  exact k i (mem_hood.mpr ⟨i.property,x,a,(o.trans q).mono (by omega)⟩)

def Distant (Z : Code Λ) (u : Bits Λ) (X : Region d) (n : ℕ) :=
  Apart (220*n) X (Z.read u)

lemma Distant.unchanged (s : Bits Λ) (g : Distant Z u X n) :
    Same (Z.read (s ⊻ u)) (Z.read s) X n := by
  intro x i y v
  have h : y ∉ Z.read u := fun j => g _ i _ j v
  rw [Z.plus]
  simp [mem_symmDiff,h]

theorem decoding (g : Holds W Λ) (l : 0 < n) (p : Wide Λ n)
    (r : Repairs (code W I Λ)) (o : Good (code W I Λ) 50 n s)
    (v : Good (code W I Λ) 50 n t)
    (k : Match (tube Λ X n) s (t ⊻ u))
    (w : Distant (code W I Λ) u X n) :
    Match X (corrected (code W I Λ) s) (corrected (code W I Λ) t ⊻ u) := by
  have e : Same ((code W I Λ).read s) ((code W I Λ).read t) X n :=
    fun x a y h => (nearby (I := I) g l k x a y h).trans (w.unchanged t x a y h)
  have f := local_adjust p r o v e
  intro x i
  have m := k x (mem_hood.mpr ⟨x.property,_,i,near_self _ _⟩)
  simp only [corrected,at_add,m,f x i,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]


end Gibbs.Decode
