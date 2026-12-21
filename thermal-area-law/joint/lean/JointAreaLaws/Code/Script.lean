import JointAreaLaws.Machine
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fin.VecNotation

/-! Four binary stacks and a finite set of instruction addresses. The final instruction may write its last bit on the transition to halt. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev Bank (α : Type) := Fin 4 → α
abbrev Store := Bank Word
abbrev Top := Bank (Option Bool)
abbrev Acts := Bank Action

def top (s : Store) : Top := fun i => (s i).head?
def update (a : Acts) (s : Store) : Store := fun i => (a i).apply (s i)
def idle : Acts := fun _ => .keep

structure Script where
  State : Type
  [finite : Fintype State]
  entry : State
  step : State → Top → Option State × Acts

attribute [instance] Script.finite

namespace Script

inductive Trace (P : Script) : Option P.State → Store → ℕ → Option P.State → Store → Prop
  | nil {i x} : Trace P i x 0 i x
  | step {i x n j y} :
      Trace P (P.step i (top x)).1 (update (P.step i (top x)).2 x) n j y →
      Trace P (some i) x (n+1) j y

def Runs (P : Script) (x : Store) (n : ℕ) (y : Store) := P.Trace (some P.entry) x n none y

variable {P Q : Script} {i j k : Option P.State} {x y z : Store} {m n : ℕ}

theorem Trace.trans (h : P.Trace i x m j y) (g : P.Trace j y n k z) :
    P.Trace i x (m+n) k z := by
  induction h with
  | nil => simpa using g
  | step _ ih =>
    rw [Nat.succ_add]
    exact .step (ih g)

def retarget {A B : Type} (f : A → B) (r : Option B) : Option A → Option B
  | some a => some (f a)
  | none => r

theorem Trace.lift (h : P.Trace i x n j y) (f : P.State → Q.State) (r : Option Q.State)
    (hf : ∀ a u, Q.step (f a) u =
      (retarget f r (P.step a u).1,(P.step a u).2)) :
    Q.Trace (retarget f r i) x n (retarget f r j) y := by
  induction h with
  | nil => exact .nil
  | @step a x n j y _ ih =>
    apply Trace.step
    rw [hf]
    exact ih

def single (a : Top → Acts) : Script where
  State := Unit
  entry := ()
  step _ u := (none,a u)

theorem run_single (a : Top → Acts) (x : Store) : (single a).Runs x 1 (update (a (top x)) x) :=
  .step .nil

def follow (P Q : Script) : Script where
  State := P.State ⊕ Q.State
  entry := .inl P.entry
  step
    | .inl i,u => (retarget Sum.inl (some (Sum.inr Q.entry)) (P.step i u).1,(P.step i u).2)
    | .inr j,u => (retarget Sum.inr none (Q.step j u).1,(Q.step j u).2)

infixr:66 " ;;ₛ " => Script.follow

theorem Runs.seq (h : P.Runs x m y) (g : Q.Runs y n z) : (P ;;ₛ Q).Runs x (m+n) z :=
  (Trace.lift (Q := P ;;ₛ Q) h Sum.inl (some (Sum.inr Q.entry)) (by intros;rfl)).trans
    (Trace.lift (Q := P ;;ₛ Q) g Sum.inr none (by intros;rfl))

def branch (test : Top → Bool) (P Q : Script) : Script where
  State := Option (P.State ⊕ Q.State)
  entry := none
  step
    | none,u => (some (some (if test u then .inl P.entry else .inr Q.entry)),idle)
    | some (.inl i),u => (retarget (fun a => some (.inl a)) none (P.step i u).1,(P.step i u).2)
    | some (.inr j),u => (retarget (fun a => some (.inr a)) none (Q.step j u).1,(Q.step j u).2)

theorem Runs.yes (h : P.Runs x n y) (Q : Script) {test : Top → Bool} (ht : test (top x) = true) :
    (branch test P Q).Runs x (n+1) y := by
  apply Trace.step
  have hs := Trace.lift (Q := branch test P Q) h (fun i => some (.inl i)) none (by intros;rfl)
  change Trace (branch test P Q) (some (some (if test (top x) then Sum.inl P.entry else Sum.inr Q.entry))) x n none y
  rw [if_pos ht];exact hs

theorem Runs.no (h : Q.Runs x n y) (P : Script) {test : Top → Bool} (ht : test (top x) = false) :
    (branch test P Q).Runs x (n+1) y := by
  apply Trace.step
  have hs := Trace.lift (Q := branch test P Q) h (fun i => some (.inr i)) none (by intros;rfl)
  change Trace (branch test P Q) (some (some (if test (top x) then Sum.inl P.entry else Sum.inr Q.entry))) x n none y
  rw [ht];exact hs

def loop (test : Top → Bool) (P : Script) : Script where
  State := Option P.State
  entry := none
  step
    | none,u => (if test u then some (some P.entry) else none,idle)
    | some i,u => (retarget some (some none) (P.step i u).1,(P.step i u).2)

theorem stop (P : Script) {test : Top → Bool} (ht : test (top x) = false) :
    (loop test P).Runs x 1 x := by
  apply Trace.step
  change Trace (loop test P) (if test (top x) then some (some P.entry) else none) x 0 none x
  rw [ht];exact .nil

theorem Runs.again (h : P.Runs x m y) {test : Top → Bool} (ht : test (top x) = true)
    (g : (loop test P).Runs y n z) : (loop test P).Runs x (m+n+1) z := by
  apply Trace.step
  change Trace (loop test P) (if test (top x) then some (some P.entry) else none) x (m+n) none z
  rw [if_pos ht]
  exact (Trace.lift (Q := loop test P) h some (some none) (by intros;rfl)).trans g

end Script


end JointAreaLaws.Code
