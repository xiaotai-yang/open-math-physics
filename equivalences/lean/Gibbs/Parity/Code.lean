import Gibbs.Geometry.Split
import Gibbs.Geometry.Cubes
import Mathlib.Data.Finset.SymmDiff

/-! # Local binary checks and the symmetry of their fibers -/
noncomputable section
open Finset
open scoped Classical symmDiff
namespace Gibbs.Parity
variable {d : ℕ} {Λ X Y U V A B C : Region d} {s t v w : Bits Λ}

def zeros (Λ : Region d) : Bits Λ := fun _ => false
def combine (s t : Bits Λ) : Bits Λ := fun i => s i ^^ t i
local infixl:64 " ⊻ " => combine

@[simp] lemma at_zero (i : Λ) : zeros Λ i = false := rfl
@[simp] lemma at_add (s t : Bits Λ) (i : Λ) : (s ⊻ t) i = (s i ^^ t i) := rfl
@[simp] lemma zero_add (s : Bits Λ) : zeros Λ ⊻ s = s := by funext; simp
@[simp] lemma add_zero (s : Bits Λ) : s ⊻ zeros Λ = s := by funext; simp
@[simp] lemma add_self (s : Bits Λ) : s ⊻ s = zeros Λ := by funext; simp
lemma swap (s t : Bits Λ) : s ⊻ t = t ⊻ s := by funext; simp [Bool.xor_comm]
lemma assoc (s t v : Bits Λ) : s ⊻ t ⊻ v = s ⊻ (t ⊻ v) := by funext; simp
@[simp] lemma invol (s t : Bits Λ) : s ⊻ t ⊻ t = s := by rw [assoc,add_self,add_zero]
@[simp] lemma unchanged (s t v : Bits Λ) : (s ⊻ v) ⊻ (t ⊻ v) = s ⊻ t := by
  rw [assoc,swap v (t ⊻ v),invol]

def Match (X : Region d) (s t : Bits Λ) := ∀ i : Λ, i.val ∈ X → s i = t i
def Lives (X : Region d) (s : Bits Λ) := ∀ i : Λ, i.val ∉ X → s i = false

lemma Match.shrink (h : Match X s t) (n : Y ⊆ X) : Match Y s t := fun _ i => h _ (n i)
lemma Match.symm (h : Match X s t) : Match X t s := fun _ i => (h _ i).symm
lemma Match.trans (h : Match X s t) (k : Match X t v) : Match X s v :=
  fun _ i => (h _ i).trans (k _ i)
lemma Match.pair (h : Match X s t) (k : Match X v w) : Match X (s ⊻ v) (t ⊻ w) :=
  fun i j => congrArg₂ (· ^^ ·) (h i j) (k i j)
lemma Match.diff (h : Match X s t) : Match X (s ⊻ t) (zeros Λ) :=
  fun i j => by simp [h i j]

lemma Match.union (h : Match X s t) (k : Match Y s t) : Match (X ∪ Y) s t :=
  fun i j => (mem_union.mp j).elim (h i) (k i)
lemma Lives.avoid (h : Lives X s) (i : Disjoint X Y) : Match Y s (zeros Λ) :=
  fun j a => h j (fun u => disjoint_left.mp i u a)

structure Code (Λ : Region d) where
  cells : Region d
  inside : cells ⊆ Λ
  read : Bits Λ → Region d
  sub : ∀ s, read s ⊆ cells
  plus : ∀ s t, read (s ⊻ t) = read s ∆ read t

@[simp] lemma Code.zero (L : Code Λ) : L.read (zeros Λ) = ∅ := by
  simpa only [add_self,symmDiff_self] using L.plus (zeros Λ) (zeros Λ)

def fiber (L : Code Λ) (A : Region d) := univ.filter fun s => L.read s = A

variable {L : Code Λ}
lemma in_fiber : s ∈ fiber L A ↔ L.read s = A := by simp [fiber]
lemma populated (L : Code Λ) : (fiber L ∅).Nonempty :=
  ⟨_,in_fiber.mpr L.zero⟩

lemma fiber_bound (L : Code Λ) (A : Region d) : (fiber L A).card ≤ (fiber L ∅).card := by
  rcases (fiber L A).eq_empty_or_nonempty with h|⟨v,h⟩
  · simp [h]
  refine card_le_card_of_injOn (fun s => s ⊻ v) ?_ ?_
  · intro t i
    change t ⊻ v ∈ fiber L ∅
    rw [in_fiber,L.plus,in_fiber.mp i,in_fiber.mp h]
    exact symmDiff_self _
  · intro s i t j e
    exact (invol s v).symm.trans ((congrArg (· ⊻ v) e).trans (invol t v))


end Gibbs.Parity
