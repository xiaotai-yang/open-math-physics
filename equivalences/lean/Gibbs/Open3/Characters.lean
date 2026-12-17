import Gibbs.Open3.Orientation
import Gibbs.Open3.SheetCancellation
import Gibbs.Parity.Exchange

/-! # Path characters and the linear parity code -/
noncomputable section
open Finset Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d r : ℕ} {Λ E F G U P Y X : Region d} {s t v b : Bits Λ} {Z : Code Λ}
  {x y z : Site d} {w : Bits Λ → ℂ} {μ : ℂ}

def sign (t : LineValue) : ℂ := if t = 0 then 1 else -1
def phase (s : Bits Λ) (x : Site d) := sign (spins s x)

@[simp] lemma sign_zero : sign 0 = 1 := if_pos rfl
@[simp] lemma sign_one : sign 1 = -1 := if_neg one_ne_zero

lemma sign_add (x y : LineValue) : sign (x+y) = sign x * sign y := by
  rcases zero_or_one x with rfl|rfl <;> rcases zero_or_one y with rfl|rfl <;>
    simp [cancel]

lemma sign_sum {α : Type} (A : Finset α) (f : α → LineValue) :
    sign (∑ x ∈ A, f x) = ∏ x ∈ A, sign (f x) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A h ih => rw [sum_insert h,prod_insert h,sign_add,ih]

lemma phase_add (s t : Bits Λ) (x : Site d) :
    phase (s ⊻ t) x = phase s x * phase t x := by
  by_cases i : x ∈ Λ
  · simp only [phase,spin_at _ i,at_add,val_add,sign_add]
  simp [phase,spins,i]

lemma phase_local (i : x ∈ Λ) : phase s x = if s ⟨x,i⟩ then -1 else 1 := by
  rw [phase,spin_at _ i]
  cases s ⟨x,i⟩ <;> simp [Gauge.val]

lemma phase_sq (s : Bits Λ) (x : Site d) : phase s x ^ 2 = 1 := by
  unfold phase sign
  split <;> simp

lemma phase_reads (i : x ∈ X) (m : Match X s t) : phase s x = phase t x := by
  by_cases v : x ∈ Λ
  · rw [phase_local v,phase_local v,m _ i]
  simp [phase,spins,v]

def character (P : Region d) (s : Bits Λ) := Tube.word P (phase s)

lemma char_add (P : Region d) (s t : Bits Λ) :
    character P (s ⊻ t) = character P s * character P t := by
  simp only [character,Tube.word,phase_add,prod_mul_distrib]

lemma char_sq (P : Region d) (s : Bits Λ) : character P s ^ 2 = 1 := by
  rw [character,Tube.word,← prod_pow]
  exact prod_eq_one fun _ _ => phase_sq _ _

lemma char_zero (P Λ : Region d) : character P (Parity.zeros Λ) = 1 :=
  prod_eq_one fun _ _ => by rw [phase,spins_zero,sign_zero]

lemma char_reads (m : Match P s t) : character P s = character P t :=
  prod_congr rfl fun _ i => phase_reads i m

lemma char_code (h : ∀ v, Z.read v = ∅ → character P v = 1)
    (e : Z.read s = Z.read t) : character P s = character P t := by
  have k := h (s ⊻ t) (by rw [Z.plus,e,symmDiff_self];rfl)
  rw [char_add] at k
  calc
    _ = character P s * (character P t * character P t) := by rw [← sq,char_sq,mul_one]
    _ = _ := by rw [← mul_assoc,k,one_mul]

namespace Slab
variable (S : Slab d)

lemma char_path (x : Site d) (s : Bits S.sites) :
    character (S.path x) s = sign (S.parity x s) := by
  rw [parity,period_sum,sign_sum]
  rfl

lemma char_ground (p : Pins S.grid S.rel S.dirs (S.pins E) S.sites)
    (h : S.vertical x) {s : Bits S.sites} (e : (S.checks E).read s = ∅) :
    character (S.path x) s = 1 := by rw [S.char_path,S.parity_zero p h e,sign_zero]

lemma char_sheet (h : S.vertical x) {a : ℤ} (e : (S.rel S.F.k).edge a) :
    character (S.path x) (S.sheet a) = -1 := by rw [S.char_path,S.parity_sheet h e,sign_one]

end Slab
end Gibbs.Open3
