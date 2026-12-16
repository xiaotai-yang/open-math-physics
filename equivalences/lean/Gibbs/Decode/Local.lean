import Gibbs.Decode.Good

/-! # A correction near a test can be read from the nearby defects -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Decode
local infixl:64 " ⊻ " => combine
variable {d R L n a : ℕ} {Λ A B C S T X Y : Region d}
  {x y z : Site d} {Z : Code Λ} {p : ℝ} {s t u : Bits Λ}

def Same (A B X : Region d) (n : ℕ) :=
  ∀ x ∈ X, ∀ y, Near (220*n) x y → (y ∈ A ↔ y ∈ B)

lemma Same.symm (q : Same A B X n) : Same B A X n :=
  fun _ h _ u => (q _ h _ u).symm

lemma shared (q : Same A B X n) (x' : x ∈ X) (j : C ∈ blocks A)
    (z : C.card < n) (k : x ∈ hood Λ C (120*C.card)) : C ∈ blocks B := by
  obtain ⟨_,w,i,m⟩ := mem_hood.mp k
  obtain ⟨u,h,l⟩ := mem_parts.mp j
  have e (y) (v : y ∈ C) (a) (f : Near 50 y a) : a ∈ A ↔ a ∈ B := by
    have t : Near (50*C.card) w y := Polymer.width l i v
    exact q _ x' _ (((m.symm.trans t).trans f).mono (by omega))
  exact mem_parts.mpr ⟨fun _ v => (e _ v _ (near_self _ _)).mp (u v),
    fun _ g _ b o => h _ g _ ((e _ g _ o).mpr b) o,l⟩

lemma internal (p : Wide Λ n) (r : Repairs Z) (o : Good Z 50 n s)
    (q : Same (Z.read s) B X n) {i : Λ} (a : i.val ∈ X) :
    adjustment Z s i = collect Z (blocks (Z.read s) ∩ blocks B) i := by
  apply restrict_collect
  intro C j m
  exact (possible p r o j).2 i (fun k => m (shared q a j (o _ j) k))

theorem local_adjust (p : Wide Λ n) (r : Repairs Z) (o : Good Z 50 n s)
    (v : Good Z 50 n t) (q : Same (Z.read s) (Z.read t) X n) :
    Match X (adjustment Z s) (adjustment Z t) := by
  intro i h
  rw [internal p r o q h,internal p r v q.symm h,inter_comm]


end Gibbs.Decode
