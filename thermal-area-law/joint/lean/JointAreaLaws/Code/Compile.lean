import JointAreaLaws.Code.Script
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

/-! Compilation to the binary-stack machine in the two simulation statements. The entry address is zero and the halt address is distinct. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script

def bank {α : Type} (a b c d : α) : Bank α := ![a,b,c,d]
def state (a b c d : Word) : Store := bank a b c d

namespace Script
variable (P : Script)

noncomputable def encode : Option P.State ≃ Fin (Fintype.card P.State+1) := by
  classical
  let e : Option P.State ≃ Fin (Fintype.card P.State+1) :=
    Fintype.equivFinOfCardEq Fintype.card_option
  exact e.trans (Equiv.swap (e (some P.entry)) 0)

theorem start_addr : P.encode (some P.entry) = 0 := by simp [encode]

noncomputable def machine : Machine where
  states := Fintype.card P.State
  extra := 2
  step i u :=
    match P.encode.symm i with
    | none => none
    | some j =>
      let q := P.step j u
      some (P.encode q.1,q.2)

theorem machine_step (i : P.State) (x : Store) :
    P.machine.next (P.encode (some i),x) =
      some (P.encode (P.step i (top x)).1, update (P.step i (top x)).2 x) := by
  simp only [Machine.next,machine,Equiv.symm_apply_apply,Option.map_some];rfl

theorem machine_halt (x : Store) : P.machine.next (P.encode none,x) = none := by
  simp [Machine.next,machine]

variable {P} {x y : Store} {i j : Option P.State} {n : ℕ} {w : Word}

theorem Trace.compiled (h : P.Trace i x n j y) {m : ℕ}
    (h0 : P.machine.run w m = some (P.encode i,x)) :
    P.machine.run w (m+n) = some (P.encode j,y) := by
  induction h generalizing m with
  | nil => exact h0
  | @step a x n j y _ ih =>
    rw [show m + (n+1) = m+1+n by omega]
    apply ih
    rw [Machine.run,h0];exact machine_step _ _ _

theorem Runs.compiled (h : P.Runs (state w [] [] []) n y) :
    P.machine.Runs w (y 1) n := by
  have h0 : P.machine.run w 0 = some (P.encode (some P.entry),state w [] [] []) := by
    rw [Machine.run,Machine.start,start_addr]
    congr 2
    funext a
    change (if (a : Fin 4).val = 0 then w else []) = state w [] [] [] a
    fin_cases a <;> rfl
  refine ⟨(P.encode none,y),?_,P.machine_halt _,rfl⟩
  simpa only [Nat.zero_add] using Trace.compiled h h0

theorem at_state (a : Top → Acts) (u v r s : Word) :
    let k := a (top (state u v r s))
    (single a).Runs (state u v r s) 1
      (state ((k 0).apply u) ((k 1).apply v) ((k 2).apply r) ((k 3).apply s)) := by
  let k := a (top (state u v r s))
  have h : update k (state u v r s) =
      state ((k 0).apply u) ((k 1).apply v) ((k 2).apply r) ((k 3).apply s) := by
    funext i;fin_cases i <;> rfl
  have he := run_single a (state u v r s)
  rw [h] at he
  exact he

def a2c : Script := loop (fun u => (u 0).isSome)
  (single fun u => bank .pop .keep (.push ((u 0).getD false)) .keep)

def c2b : Script := loop (fun u => (u 2).isSome)
  (single fun u => bank .keep (.push ((u 2).getD false)) .pop .keep)

theorem reverse_in (a c : Word) :
    a2c.Runs (state a [] c []) (2*a.length+1) (state [] [] (a.reverse++c) []) := by
  induction a generalizing c with
  | nil => exact stop _ (show ((top (state [] [] c []) 0).isSome) = false from rfl)
  | cons b a ih =>
    have he := ih (b::c)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(a.length+1)+1=1+(2*a.length+1)+1 by omega]
    unfold a2c
    apply Runs.again _ rfl he
    exact at_state _ _ _ _ _

theorem reverse_out (b c : Word) :
    c2b.Runs (state [] b c []) (2*c.length+1) (state [] (c.reverse++b) [] []) := by
  induction c generalizing b with
  | nil => exact stop _ (show ((top (state [] b [] []) 2).isSome) = false from rfl)
  | cons a c ih =>
    have he := ih (a::b)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(c.length+1)+1=1+(2*c.length+1)+1 by omega]
    unfold c2b
    apply Runs.again _ rfl he
    exact at_state _ _ _ _ _

noncomputable def output (P : Script) := (P ;;ₛ a2c ;;ₛ c2b).machine

theorem Runs.output {v : Word} (h : P.Runs (state w [] [] []) n (state v [] [] [])) :
    P.output.Runs w v (n+(4*v.length+2)) := by
  have h₁ := reverse_in v []
  have h₂ := reverse_out [] v.reverse
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h₁ h₂
  have he := (h.seq (h₁.seq h₂)).compiled
  rw [show 4*v.length+2 = (2*v.length+1)+(2*v.length+1) by omega]
  exact he

end Script


end JointAreaLaws.Code
