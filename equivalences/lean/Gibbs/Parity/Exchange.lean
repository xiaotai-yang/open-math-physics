import Gibbs.Parity.Split
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-! # Factorization over equal-weight fibers by a reversible exchange -/
noncomputable section
open Finset
open scoped Classical symmDiff
namespace Gibbs.Parity
variable {d : ℕ} {Λ X Y U V A B C : Region d} {L : Code Λ} {s t v w : Bits Λ}
local infixl:64 " ⊻ " => combine

variable {f : Bits Λ → Bits Λ}

lemma Choice.forward (k : Choice L A B X Y f) (i : Disjoint A B)
    {p : Bits Λ × Bits Λ} (u : p ∈ fiber L A ×ˢ fiber L B) :
    adjust f p ∈ fiber L (A ∪ B) ×ˢ fiber L ∅ ∧
      Match X (adjust f p).1 p.1 ∧ Match Y (adjust f p).1 p.2 := by
  obtain ⟨a,b⟩ := mem_product.mp u
  have v := in_fiber.mp a
  have w := in_fiber.mp b
  have e : L.read (p.1 ⊻ p.2) = A ∪ B := by rw [L.plus,v,w,add_parts i]
  obtain ⟨r,g,h⟩ := k.cut _ e
  refine ⟨mem_product.mpr ⟨in_fiber.mpr ?_,in_fiber.mpr ?_⟩,?_,?_⟩
  · dsimp only [adjust]
    rw [L.plus,r,v,add_parts i]
  · dsimp only [adjust]
    rw [L.plus,r,w]; exact symmDiff_self _
  · intro j l; simp [adjust,g _ l]
  · intro j l
    dsimp only [adjust]
    rw [at_add,h _ l,at_add]
    cases (p.1 j) <;> cases (p.2 j) <;> decide

lemma Choice.backward (k : Choice L A B X Y f) (i : Disjoint A B)
    {p : Bits Λ × Bits Λ} (u : p ∈ fiber L (A ∪ B) ×ˢ fiber L ∅) :
    adjust f p ∈ fiber L A ×ˢ fiber L B := by
  obtain ⟨a,b⟩ := mem_product.mp u
  have v := in_fiber.mp a
  have w := in_fiber.mp b
  have e : L.read (p.1 ⊻ p.2) = A ∪ B := by rw [L.plus,v,w]; exact symmDiff_bot _
  have r := (k.cut _ e).1
  refine mem_product.mpr ⟨in_fiber.mpr ?_,in_fiber.mpr ?_⟩
  · dsimp only [adjust]
    rw [L.plus,v,r,peel_right i]
  · dsimp only [adjust]
    rw [L.plus,w,r]; exact bot_symmDiff _

def Reads (X : Region d) (a : Bits Λ → ℂ) := ∀ s t, Match X s t → a s = a t
def tally (L : Code Λ) (A : Region d) (a : Bits Λ → ℂ) := ∑ s ∈ fiber L A, a s
def multiplicity (L : Code Λ) : ℝ := (fiber L ∅).card

def avg (L : Code Λ) (A : Region d) (a : Bits Λ → ℂ) := tally L A a / multiplicity L

lemma multiplicity_pos (L : Code Λ) : 0 < multiplicity L := Nat.cast_pos.mpr (card_pos.mpr (populated L))

theorem CanSplit.product (h : CanSplit L A B X Y) (i : Disjoint A B)
    {a b : Bits Λ → ℂ} (l : Reads X a) (r : Reads Y b) :
    tally L A a * tally L B b = tally L (A ∪ B) (fun s => a s * b s) * multiplicity L := by
  obtain ⟨f,k⟩ := h.choice
  have n : (multiplicity L : ℂ) = ∑ _s ∈ fiber L ∅, (1:ℂ) := by simp [multiplicity]
  rw [n,tally,tally,tally,sum_mul_sum,sum_mul_sum,← sum_product',← sum_product']
  refine sum_bij' (fun p _ => adjust f p) (fun p _ => adjust f p)
    (fun _ t => (k.forward i t).1) (fun _ t => k.backward i t)
    (fun _ _ => undo _ _) (fun _ _ => undo _ _) ?_
  intro p t
  obtain ⟨_,u,v⟩ := k.forward i t
  rw [l _ _ u,r _ _ v,mul_one]

lemma CanSplit.factor (h : CanSplit L A B X Y) (i : Disjoint A B)
    {a b : Bits Λ → ℂ} (l : Reads X a) (r : Reads Y b) :
    Parity.avg L (A ∪ B) (fun s => a s * b s) = Parity.avg L A a * Parity.avg L B b := by
  have n : (multiplicity L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (multiplicity_pos L).ne'
  rw [avg,avg,avg,div_mul_div_comm,h.product i l r]
  field_simp


end Gibbs.Parity
