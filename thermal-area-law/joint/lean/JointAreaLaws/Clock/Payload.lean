import JointAreaLaws.Tree.Trial

/-! One spare column and m address columns. Occupied flags repeat in
the row. They permit local tests for blanks and for a fixed prefix. -/
noncomputable section
namespace JointAreaLaws.Clock
open Finset Core Tree
set_option synthInstance.maxSize 512
abbrev Digit := Bool × Bool
abbrev Pos (m : ℕ) := Fin (m+1)
abbrev Record (m : ℕ) := Pos m → Digit
abbrev Book (R : Type) (m n : ℕ) := Data R (Record m) m n

variable {m n : ℕ} {R : Type}

def write (a : Key m) (i : Pos m) : Digit :=
  (true,Fin.cases false (fun j => a j) i)

def alphabet (m : ℕ) : Alphabet (Key m) (Record m) where
  blank _ := (false,false)
  code := ⟨write,by
    intro x y h
    funext i
    exact congrArg Prod.snd (congrFun h i.succ)⟩
  ne a h := (by decide : true ≠ false) (congrArg Prod.fst (congrFun h 0))

abbrev empty (m : ℕ) := (alphabet m).blank

@[simp] theorem blank_at (j : Pos m) : empty m j = (false,false) := rfl
@[simp] theorem write_flag (a : Key m) (i : Pos m) : (write a i).1 = true := rfl
@[simp] theorem write_zero (a : Key m) : write a 0 = (true,false) := rfl
@[simp] theorem write_succ (a : Key m) (i : Fin m) : write a i.succ = (true,a i) := rfl

def prefixOK (v : Vertex m n) (i : Pos m) (c : Digit) :=
  ∀ (u : Node m), v = external u → ∀ j : Fin u.1.val,
    i.val = j.val+1 → c.2 = u.2 j

instance (v : Vertex m n) (i) (c) : Decidable (prefixOK v i c) := Classical.propDecidable _

def singleOK (v : Vertex m n) (i : Pos m) (c : Digit) :=
  if c.1 then (i = 0 → c.2 = false) ∧ prefixOK v i c else c.2 = false

instance (v : Vertex m n) (i) (c) : Decidable (singleOK v i c) := by
  unfold singleOK; split <;> infer_instance

def rowOK (v : Vertex m n) (c : Record m) :=
  (∀ i,singleOK v i (c i)) ∧ ∀ i : Fin m,(c i.castSucc).1 = (c i.succ).1

theorem write_check (v : Vertex m n) (a : Key m) (h : allowed v a) :
    rowOK v (write a) := by
  refine ⟨fun i => ?_,fun _ => rfl⟩
  rw [singleOK,write_flag,if_pos rfl]
  refine ⟨by rintro rfl;rfl,fun u hu j hj => ?_⟩
  subst v
  let r : Fin m := ⟨j.val,by omega⟩
  rw [show i = r.succ from Fin.ext hj,write_succ]
  exact h j

theorem checked (v : Vertex m n) (c : Record m) :
    rowOK v c ↔ accepts (alphabet m) v c := by
  constructor
  · rintro ⟨hs,ht⟩
    have he (i : Pos m) : (c i).1 = (c 0).1 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih => rw [← ht j,ih]
    by_cases h : (c 0).1 = true
    · let a : Key m := fun j => (c j.succ).2
      have hw : c = write a := by
        funext i
        refine Prod.ext ((he i).trans h) ?_
        cases i using Fin.cases with
        | zero =>
          have h' := hs 0
          rw [singleOK,h,if_pos rfl] at h'
          exact h'.1 rfl
        | succ => rfl
      rw [hw];right
      refine ⟨a,rfl,?_⟩
      rcases v with j|(_|u)
      · exact True.intro
      · exact True.intro
      intro j
      let r : Fin m := ⟨j.val,by omega⟩
      have h' := hs r.succ
      rw [singleOK,he,h,if_pos rfl] at h'
      exact h'.2 _ rfl j rfl
    left
    funext i
    have h' := hs i
    rw [singleOK,he,if_neg h] at h'
    exact Prod.ext ((he _).trans (Bool.eq_false_iff.mpr h)) h'
  · rintro (rfl|⟨a,rfl,h⟩)
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
    exact write_check _ _ h

def defects (v : Vertex m n) (c : Record m) : ℝ :=
  (∑ i,if singleOK v i (c i) then (0:ℝ) else 1) +
  ∑ j : Fin m, if (c j.castSucc).1 = (c j.succ).1 then (0:ℝ) else 1

theorem defects_nn (v : Vertex m n) (c : Record m) : 0 ≤ defects v c :=
  add_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (sum_nonneg fun _ _ => by split <;> norm_num)

theorem defects_le (v : Vertex m n) (c : Record m) : defects v c ≤ 2*(m+1:ℝ) := by
  unfold defects
  apply le_trans (b := (∑ _ : Pos m,(1:ℝ)) + ∑ _ : Fin m,(1:ℝ))
  · apply add_le_add <;> apply sum_le_sum <;> intro i _ <;> split <;> norm_num
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast;linarith

theorem defects_zero {v : Vertex m n} {c : Record m} (h : accepts (alphabet m) v c) :
    defects v c = 0 := by
  obtain ⟨h₁,h₂⟩ := (checked v c).mpr h
  simp only [defects,if_pos (h₁ _),if_pos (h₂ _),sum_const_zero,add_zero]

theorem defects_ge {v : Vertex m n} {c : Record m} (h : ¬accepts (alphabet m) v c) :
    1 ≤ defects v c := by
  rw [← checked,rowOK] at h
  unfold defects
  rcases not_and_or.mp h with h|h
  · obtain ⟨i,hi⟩ := not_forall.mp h
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => by split <;> norm_num)
    apply le_trans _ (single_le_sum (fun _ _ => by split <;> norm_num) (mem_univ i))
    rw [if_neg hi]
  obtain ⟨i,hi⟩ := not_forall.mp h
  apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by split <;> norm_num)
  apply le_trans _ (single_le_sum (fun _ _ => by split <;> norm_num) (mem_univ i))
  rw [if_neg hi]

end JointAreaLaws.Clock
