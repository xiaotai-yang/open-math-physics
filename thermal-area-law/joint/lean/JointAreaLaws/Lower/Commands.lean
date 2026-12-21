import JointAreaLaws.Lower.Alphabet
import JointAreaLaws.Lower.Charge

/-! Reversible moves in decoded coordinates. The bit string is present
even on inactive sites, so one does not sum over a variable-length suffix. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Equiv Finset

inductive Cmd (m : ℕ) where
  | flip (i : Fin (2*m))
  | hop (i : Fin (2*m))
  | step (i : Fin (2*m))
  | link
  | exit
  deriving DecidableEq, Fintype

variable {m n : ℕ} [NeZero m]
namespace Cmd

def whereAt : Cmd m → Fin (2*m)
  | .flip i | .hop i | .step i => i
  | .link | .exit => endBit (2*m)

def turn (x : Track m) (q : Fin m) :=
  if x (endBit (2*m)) then (finRotate m).symm q else finRotate m q

def advance (a : Access) (i : Fin (2*m)) (p : Phase m) (x : Track m) : Phase m :=
  if x i = false ∧ i.val < a.cap m then
    Equiv.swap (arm i.val) (arm (i.val+1)) p else p

def connect (p : Phase m) (x : Track m) : Phase m :=
  if x (endBit (2*m)) then Equiv.swap (arm (2*m)) (wind 0) p else p

def act (a : Access) (c : Clock m) : Cmd m → Clock m
  | .flip i => (c.1, if i.val = 0 ∨ reach c.1 ≤ i.val then toggle i c.2 else c.2)
  | .hop i => (c.1, if i.val+1 < reach c.1 then push (Tape.hop (2*m) i.val) c.2 else c.2)
  | .step i => (advance a i c.1 c.2,c.2)
  | .link => (connect c.1 c.2,c.2)
  | .exit =>
    match c.1 with
    | .inl _ => c
    | .inr q => (wind (turn c.2 q),toggle (endBit (2*m)) c.2)

def twist (c : Clock m) : Cmd m → Bool
  | .exit =>
    match c.1 with
    | .inl _ => false
    | .inr q => if c.2 (endBit (2*m)) then decide (q = 0)
                else decide (finRotate m q = 0)
  | _ => false

/-- The only weight change is at activation of cell zero. -/
def scale (c : Clock m) : Cmd m → ℝ
  | .step i => if i.val = 0 ∧ reach c.1 = 0 then (Real.sqrt (2*m))⁻¹ else 1
  | _ => 1

def pulse (c : Clock m) : Cmd m → Perm (Fin (2*m))
  | .hop i => if i.val+1 < reach c.1 ∧ readBit c.2 i.val ≠ readBit c.2 (i.val+1)
    then Tape.hop (2*m) i.val else 1
  | _ => 1

theorem turn_twice (x : Track m) (q : Fin m) :
    turn (toggle (endBit (2*m)) x) (turn x q) = q := by
  unfold turn
  cases h : x (endBit (2*m)) <;> simp [toggle,h,-finRotate_succ_symm_apply]

theorem twice (a : Access) (c : Clock m) (g : Cmd m) : act a (act a c g) g = c := by
  obtain ⟨p,x⟩ := c
  cases g with
  | flip i =>
    simp only [act]
    split <;> simp [toggle]
  | hop i =>
    simp only [act]
    split
    · rename_i h
      have hi := h.trans_le (reach_le p)
      rw [changed hi,changed hi]
      simp [Function.comp_def]
    · rfl
  | step i =>
    simp only [act,advance]
    split <;> simp
  | link =>
    simp only [act,connect]
    split <;> simp
  | exit =>
    cases p with
    | inl => rfl
    | inr q =>
      change (wind (turn (toggle (endBit (2*m)) x) (turn x q)),toggle _ (toggle _ x)) = _
      rw [turn_twice]
      simp [toggle,wind]

theorem twist_preserved (a : Access) (c : Clock m) (g : Cmd m) :
    twist (act a c g) g = twist c g := by
  obtain ⟨p,x⟩ := c
  cases g <;> try rfl
  cases p with
  | inl => rfl
  | inr q =>
    cases h : x (endBit (2*m)) <;> simp [act,wind,twist,turn,toggle,h,-finRotate_succ_symm_apply]

theorem allowed (a : Access) (c : Clock m) (g : Cmd m) (h : a.permits c) :
    a.permits (act a c g) := by
  obtain ⟨p,x⟩ := c
  change reach p ≤ a.cap m at h
  change reach _ ≤ _
  cases g with
  | flip | hop => exact h
  | step i =>
    change reach (advance a i p x) ≤ _
    unfold advance
    split
    · rename_i he
      rw [Equiv.swap_apply_def]
      split_ifs
      · rw [reach_arm (by omega)]; omega
      · rw [reach_arm (by omega)]; omega
      · exact h
    · exact h
  | link =>
    change reach (connect p x) ≤ _
    unfold connect
    split
    · rw [swap_apply_def]
      split_ifs with h1 h2
      · subst p; rwa [reach_arm le_rfl] at h
      · subst p; rw [reach_arm le_rfl]; exact h
      · exact h
    · exact h
  | exit => cases p <;> exact h

def applyAt (g : Cmd m) (x : World m n) (e : Fin n) :=
  Function.update x e (act (access x e) (x e) g)

@[simp] theorem apply_here (g : Cmd m) (x : World m n) (e : Fin n) :
    g.applyAt x e e = act (access x e) (x e) g := Function.update_self _ _ _

theorem apply_other (g : Cmd m) (x : World m n) (e j : Fin n) (h : j ≠ e) :
    g.applyAt x e j = x j := Function.update_of_ne h _ _

theorem legal_move (g : Cmd m) (x : World m n) (e : Fin n) (h : Legal x) :
    Legal (g.applyAt x e) := by
  exact (h.update _ _).mpr (allowed _ _ _ ((h.update e (x e)).mp (by simpa using h)))

@[simp] theorem apply_twice (g : Cmd m) (x : World m n) (e : Fin n) :
    g.applyAt (g.applyAt x e) e = x := by
  simp only [applyAt,access_eq,Function.update_self,twice,Function.update_idem,Function.update_eq_self]

end Cmd
end JointAreaLaws.Lower.Tape
