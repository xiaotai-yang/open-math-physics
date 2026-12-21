import JointAreaLaws.Router.Floor

/-! The lead terms retain their one-site or two-site support after all outputs are grouped in a bank. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {R : Type} {m n l : ℕ}

theorem bit_slot (u : Tail l) (j : Fin (l+1)) :
    slots l (Device.attach false u) j.succ = nodeBit u j := by
  cases j using Fin.lastCases with
  | last =>
    rw [show (Fin.last l).succ = Fin.last (l+1) from rfl,slots_last,node_end];rfl
  | cast j => rw [slots_mid,node_inner];rfl

theorem bit_turn (j i : Fin (l+1)) (u : Tail l) :
    nodeBit (turn i u.1,u.2) j =
      if j.val < l ∧ j = i then !nodeBit u j else nodeBit u j := by
  cases j using Fin.lastCases with
  | last => simp
  | cast j => simp [turn,Fin.ext_iff,j.isLt]

def changePair (i : Fin l) (u : Tail l) := (turn i.succ (turn i.castSucc u.1),u.2)

theorem change_bit (i : Fin l) (u : Tail l) (j : Fin (l+1)) :
    nodeBit (changePair i u) j =
      if j.val < l ∧ (j = i.castSucc ∨ j = i.succ) then !nodeBit u j else nodeBit u j := by
  have h := slot_change i.succ (Device.attach false u) j.succ
  rw [show bondChange i.succ (Device.attach false u) = Device.attach false (changePair i u) from
    bond_change _ _,bit_slot,bit_slot,show i.succ.castSucc = i.castSucc.succ from rfl] at h
  simpa only [Fin.val_succ,Nat.succ_pos,true_and,Nat.succ_lt_succ_iff,Fin.succ_inj] using h

theorem rest_mono (i : Fin l) (t : ℝ) :
    rest t i =
    (Complex.I/2 * forward (profile (l+1) t) i.succ.castSucc i.succ.succ) •
      Plane.mono (changePair i) (fun u => bondMark i.succ (Device.attach false u)) := by
  rw [rest,pairTerm,Majorana.piece,show (cliff l).op = major l from rfl,atNext]
  ext x y
  rw [submatrix_apply,Matrix.smul_apply,Matrix.smul_apply,mono_entry,mono_entry,bond_change]
  simp [Device.attach,changePair,Prod.ext_iff]

variable [Fintype R] [DecidableEq R]

def leadFactor (a : Address R m) (l : ℕ) :=
  (Decode.together (Address R m) (Mid l) Bool).trans (funSplitAt a (Tail l))

def panel (n : ℕ) (a : Address R m) (l : ℕ) :=
  (rightOp (Raw R m n) (Bank R m l)).comp (channel a l)

omit [Fintype R] in
theorem apply_live (a : Address R m) (p : Tail l → Tail l) (x : Bank R m l) :
    tailAt (applyOn (leadFactor a l) p x) a = p (tailAt x a) :=
  congrArg Prod.fst ((leadFactor a l).apply_symm_apply (_, _))

omit [Fintype R] in
theorem apply_else {a b : Address R m} (h : b ≠ a) (p : Tail l → Tail l) (x : Bank R m l) :
    tailAt (applyOn (leadFactor a l) p x) b = tailAt x b := by
  have he := congrArg Prod.snd ((leadFactor a l).apply_symm_apply
    (p (tailAt x a),(leadFactor a l x).2))
  exact congrFun he ⟨b,h⟩

namespace Floor
variable (P : Floor R m n l)

theorem panel_mono (A : P.grid.Region) (a : Address R m) (p : Tail l → Tail l) (u : Tail l → ℂ)
    (hc : ∀ x y,(∀ j,P.lead (a,j) ∈ A → nodeBit x j = nodeBit y j) →
      u x = u y ∧ ∀ j,P.lead (a,j) ∈ A → nodeBit (p x) j = nodeBit (p y) j)
    (ho : ∀ x j,P.lead (a,j) ∉ A → nodeBit (p x) j = nodeBit x j) :
    Acts P.pack A (panel n a l (Plane.mono p u)) := by
  change Acts P.pack A (rightOp (Raw R m n) (Bank R m l) (onFactor (leadFactor a l) (Plane.mono p u)))
  rw [at_mono,right_mono]
  apply mono_acts
  · intro x y h
    rw [P.agree] at h
    obtain ⟨he,hp⟩ := hc _ _ (h.2 a)
    refine ⟨he,(P.agree _ _ _).mpr ⟨h.1,?_⟩⟩
    intro b j hj
    dsimp only
    by_cases hb : b = a
    · subst b;rw [apply_live,apply_live];exact hp j hj
    rw [apply_else hb,apply_else hb];exact h.2 b j hj
  intro x
  apply (P.agree _ _ _).mpr
  refine ⟨same_iff.mp (fun _ _ => rfl),?_⟩
  intro b j hj
  dsimp only
  by_cases hb : b = a
  · subst b;rw [apply_live];exact ho _ j (mem_compl.mp hj)
  rw [apply_else hb]

theorem tip_here (a : Address R m) : Acts P.pack {P.lead (a,0)} (panel n a l (tipX l)) := by
  apply P.panel_mono
  · intro x y h;refine ⟨rfl,?_⟩
    intro j hj
    rw [bit_turn,bit_turn,h _ hj]
  intro x j hj
  rw [bit_turn,if_neg]
  rintro ⟨_,rfl⟩;exact hj (mem_singleton_self _)

theorem rest_here (a : Address R m) (j : Fin l) (t : ℝ) :
    Acts P.pack {P.lead (a,j.castSucc),P.lead (a,j.succ)} (panel n a l (rest t j)) := by
  rw [rest_mono,map_smul]
  apply Acts.smul
  apply P.panel_mono
  · intro x y h
    refine ⟨mark_agree j.succ ?_ ?_,fun i hi => ?_⟩
    · rw [show j.succ.castSucc = j.castSucc.succ from rfl,bit_slot,bit_slot]
      exact h _ (mem_insert_self _ _)
    · rw [bit_slot,bit_slot];exact h _ (mem_insert_of_mem (mem_singleton_self _))
    rw [change_bit,change_bit,h _ hi]
  intro x i hi
  rw [change_bit,if_neg]
  rintro ⟨_,rfl|rfl⟩
  · exact hi (mem_insert_self _ _)
  exact hi (mem_insert_of_mem (mem_singleton_self _))

end Floor

end JointAreaLaws.Router
