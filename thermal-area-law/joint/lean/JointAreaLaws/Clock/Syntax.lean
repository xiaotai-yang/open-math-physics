import JointAreaLaws.Clock.Payload

/-! An edge clock uses one eight-valued symbol per position, and one
lock bit at the far end. The marker stores which of three paths is
being traversed and whether the current gate has fired. -/
noncomputable section
namespace JointAreaLaws.Clock
open Finset Equiv Tree

inductive Branch where
  | carry | rest | compare
  deriving DecidableEq, Fintype

inductive Rune where
  | past | future | head (b : Branch) (post : Bool)
  deriving DecidableEq, Fintype

open Rune
abbrev Track (m : ℕ) := Pos m → Rune
abbrev Control (m : ℕ) := Track m × Bool
abbrev Stage (m : ℕ) := Branch × Pos m × Bool

def follows : Rune → Rune → Prop
  | past,b => b ≠ future
  | head _ _,b => b = future
  | future,b => b = future

instance (a b) : Decidable (follows a b) := by cases a <;> unfold follows <;> infer_instance

variable {m : ℕ}
def idle (m : ℕ) : Control m := (fun _ => future,false)

def print (s : Stage m) (i : Pos m) :=
  if i < s.2.1 then past else if i = s.2.1 then head s.1 s.2.2 else future

def showStage (s : Stage m) : Control m := (print s,true)

def legal (c : Control m) :=
  (c.2 = decide (c.1 0 ≠ future)) ∧ (c.1 (Fin.last m) ≠ past) ∧
  ∀ i : Fin m, follows (c.1 i.castSucc) (c.1 i.succ)

instance (c : Control m) : Decidable (legal c) := by unfold legal;infer_instance

@[simp] theorem idle_ok (m : ℕ) : legal (idle m) := by simp [legal,idle,follows]

theorem show_ok (s : Stage m) : legal (showStage s) := by
  simp only [showStage,legal,print]
  refine ⟨?_,?_,fun i => ?_⟩
  · simp only [Fin.lt_def,Fin.ext_iff,Fin.val_zero]
    split_ifs <;> first | rfl | omega
  · simp only [Fin.lt_def,Fin.val_last]
    split_ifs <;> first | (simp; done) | omega
  simp only [Fin.lt_def,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> first | simp [follows];done | omega

theorem show_ne (s : Stage m) : showStage s ≠ idle m :=
  fun h => (by decide : true ≠ false) (congrArg Prod.snd h)

@[simp] theorem at_head (b) (i : Pos m) (a) : (showStage (b,i,a)).1 i = head b a := by
  simp [showStage,print]

theorem head_iff (s : Stage m) (b) (i : Pos m) (a) :
    (showStage s).1 i = head b a ↔ s = (b,i,a) := by
  constructor
  · intro he
    change print s i = _ at he
    unfold print at he
    split_ifs at he; try contradiction
    rename_i _ h
    obtain ⟨rfl,rfl⟩ := head.inj he
    rw [h]
  rintro rfl;exact at_head _ _ _

theorem show_inj : Function.Injective (showStage (m := m)) := by
  rintro s ⟨b,i,a⟩ h
  rw [← head_iff,h,at_head]

theorem last_not_past {c : Control m} (h : legal c) :
    ∃ j : Pos m, c.1 j ≠ past ∧ ∀ i, i < j → c.1 i = past := by
  let F := univ.filter fun i => c.1 i ≠ past
  have hf : F.Nonempty := ⟨Fin.last m,mem_filter.mpr ⟨mem_univ _,h.2.1⟩⟩
  refine ⟨F.min' hf,(mem_filter.mp (F.min'_mem hf)).2,fun i hi => ?_⟩
  exact of_not_not fun hn => hi.not_ge (F.min'_le _ (mem_filter.mpr ⟨mem_univ _,hn⟩))

theorem future_tail {c : Control m} (h : legal c) {j : Pos m} (hj : c.1 j ≠ past) :
    ∀ i, j < i → c.1 i = future := by
  intro i
  induction i using Fin.induction with
  | zero => intro he;exact ((Fin.zero_le _).not_gt he).elim
  | succ k ih =>
    intro hk
    have he := h.2.2 k
    have hv : c.1 k.castSucc ≠ past := by
      by_cases h' : j = k.castSucc
      · rwa [← h']
      have he' : j < k.castSucc := by
        simp only [Fin.ext_iff,Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at *;omega
      rw [ih he'];decide
    cases hg : c.1 k.castSucc <;> rw [hg] at he hv <;> first | contradiction | exact he

theorem legal_decompose {c : Control m} (h : legal c) :
    c = idle m ∨ ∃ s, c = showStage s := by
  obtain ⟨j,hj,hl⟩ := last_not_past h
  have hr := future_tail h hj
  cases he : c.1 j with
  | past => contradiction
  | future =>
    have hz : j = 0 := by
      cases j using Fin.cases with
      | zero => rfl
      | succ i =>
        have ht := h.2.2 i
        rw [hl i.castSucc (by simp [Fin.lt_def]),he] at ht
        exact (ht rfl).elim
    subst j
    left;refine Prod.ext (funext fun i => ?_) ?_
    · rcases (Fin.zero_le i).eq_or_lt with e|e
      · rw [← e];exact he
      exact hr i e
    rw [h.1,he];rfl
  | head b a =>
    right
    have hv : c.1 = print (b,j,a) := by
      funext i
      rcases lt_trichotomy i j with ht|ht|ht
      · simp [print,ht,hl _ ht]
      · subst i;simp [print,he]
      · simp [print,ht.not_gt,ht.ne',hr _ ht]
    refine ⟨(b,j,a),Prod.ext hv ?_⟩
    have ha := (show_ok (b,j,a)).1
    rw [h.1,hv];exact ha.symm

end JointAreaLaws.Clock
