set_option autoImplicit false
/-! Deterministic finite control with finitely many binary stacks. -/
namespace JointAreaLaws
namespace Bits

abbrev Word := List Bool

inductive Action
  | keep | pop | push (b : Bool)

def Action.apply : Action → Word → Word
  | .keep, w => w
  | .pop, w => w.tail
  | .push b, w => b :: w

structure Machine where
  states : Nat
  extra : Nat
  step : Fin (states+1) → (Fin (extra+2) → Option Bool) →
    Option (Fin (states+1) × (Fin (extra+2) → Action))

namespace Machine
variable (M : Machine)

abbrev Config := Fin (M.states+1) × (Fin (M.extra+2) → Word)

def start (input : Word) : M.Config := (0,fun j => if j.val = 0 then input else [])

def next (s : M.Config) : Option M.Config :=
  (M.step s.1 (fun i => (s.2 i).head?)).map fun q =>
    (q.1,fun i => (q.2 i).apply (s.2 i))


/-- Exact-step execution. After the first halt no later step has a state. -/
def run (input : Word) : Nat → Option M.Config
  | 0 => some (M.start input)
  | t+1 => (run input t).bind M.next

def Runs (input output : Word) (t : Nat) : Prop :=
  ∃ s : M.Config, M.run input t = some s ∧
    M.next s = none ∧ s.2 ⟨1,by omega⟩ = output

theorem after_halt {i o : Word} {t t' : Nat} (h : M.Runs i o t) (ht : t < t') :
    M.run i t' = none := by
  obtain ⟨s,e,stop,_⟩ := h
  induction t' with
  | zero => omega
  | succ u ih =>
    rw [run]
    by_cases h : t = u
    · subst u; rw [e]; exact stop
    · rw [ih (by omega)]; rfl

theorem deterministic {i o o' : Word} {t t' : Nat} (h : M.Runs i o t) (h' : M.Runs i o' t') :
    t = t' ∧ o = o' := by
  have ht : t = t' := by
    by_cases h₁ : t < t'
    · obtain ⟨s,e,_⟩ := h'
      rw [M.after_halt h h₁] at e
      contradiction
    by_cases h₂ : t' < t
    · obtain ⟨s,e,_⟩ := h
      rw [M.after_halt h' h₂] at e
      contradiction
    omega
  subst t'
  obtain ⟨s,e,_,rfl⟩ := h
  obtain ⟨s',e',_,rfl⟩ := h'
  have hs := Option.some.inj (e.symm.trans e')
  subst s'
  exact ⟨rfl,rfl⟩

end Machine
end Bits
end JointAreaLaws
