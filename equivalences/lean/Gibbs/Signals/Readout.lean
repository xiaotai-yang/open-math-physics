import Gibbs.Signals.Accuracy

/-! # Construct a local sign test from a decoder -/
noncomputable section
open Finset
open Gibbs.Parity hiding add_zero zero_add add_self
open Gibbs.Decode hiding total
open scoped Classical symmDiff
namespace Gibbs.Signals
local infixl:64 " ⊻ " => combine
variable {d n R r : ℕ} {Λ A B C S X Y : Region d} {Z : Code Λ}
  {p K : ℝ} {s t u : Bits Λ} {f g : Bits Λ → ℝ}

def sign (b : Prop) : ℝ := if b then 1 else -1

lemma sign_abs (b : Prop) : |sign b| = 1 := by unfold sign;split <;> norm_num
lemma sign_square (b : Prop) : sign b * sign b = 1 := by unfold sign;split <;> norm_num

def observe (i : X ⊆ Λ) (f : Bits X → ℝ) := fun s => f (selectBits i s)

lemma test.observe {f : Bits X → ℝ} (u : test f) (i : X ⊆ Λ) :
    test (Signals.observe i f) := fun _ => u _

lemma agrees (i : X ⊆ Λ) (h : selectBits i s = selectBits i t) : Match X s t :=
  fun x j => congrFun h ⟨x,j⟩

lemma readout (i : X ⊆ Λ) (P : Bits Λ → Prop)
    (j : ∀ s t, Good Z 50 n s → Good Z 50 n t → Match X s t → (P s ↔ P t)) :
    ∃ f : Bits X → ℝ, test f ∧ ∀ s, Good Z 50 n s → observe i f s = sign (P s) := by
  let p (x : Bits X) := ∃ s, Good Z 50 n s ∧ selectBits i s = x ∧ P s
  refine ⟨fun x => sign (p x),fun _ => (sign_abs _).le,?_⟩
  intro s o
  have e : p (selectBits i s) ↔ P s := by
    refine ⟨?_,fun h => ⟨s,o,rfl,h⟩⟩
    rintro ⟨t,k,w,v⟩
    exact (j t s k o (agrees i w)).mp v
  exact congrArg sign (propext e)

lemma detector (i : X ⊆ Λ)
    (j : ∀ s t, Good Z 50 n s → Good Z 50 n t → ¬Match X s (t ⊻ u)) :
    ∃ f : Bits X → ℝ, test f ∧ ∀ s, Good Z 50 n s →
      observe i f s = 1 ∧ observe i f (s ⊻ u) = -1 := by
  let p (x : Bits X) := ∃ s, Good Z 50 n s ∧ selectBits i s = x
  refine ⟨fun x => sign (p x),fun _ => (sign_abs _).le,?_⟩
  intro s o
  refine ⟨if_pos (show p (selectBits i s) from ⟨s,o,rfl⟩),if_neg ?_⟩
  rintro ⟨t,k,w⟩
  exact j t s k o (agrees i w)


end Gibbs.Signals
