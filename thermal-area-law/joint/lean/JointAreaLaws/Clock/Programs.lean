import JointAreaLaws.Clock.Memory

/-! The three edge programs. One moves the entire pair of registers,
one leaves it in place, and one computes a collision bit reversibly. -/
noncomputable section
namespace JointAreaLaws.Clock
open Equiv Finset
open Tree (Edge Joint)
open Branch

variable {m n : ℕ}

def crossed (e : Edge m n) (i : Pos m) (a : Bool) (j : Pos m) :=
  (order e).symm j < i ∨ (order e).symm j = i ∧ a = true
instance (e : Edge m n) (i : Pos m) (a j) : Decidable (crossed e i a j) := by
  unfold crossed;infer_instance

def partialSwap (e : Edge m n) (i : Pos m) (a : Bool) (x : Pair m) : Pair m :=
  (fun j => if crossed e i a j then x.2.1 j else x.1 j,
   (fun j => if crossed e i a j then x.1 j else x.2.1 j),x.2.2)

theorem partial_twice (e : Edge m n) (i a) : Function.Involutive (partialSwap e i a) := by
  intro x
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) rfl) <;>
    simp only [partialSwap] <;> split <;> rfl

def exchangeOne (j : Pos m) (x : Pair m) : Pair m :=
  (Function.update x.1 j (x.2.1 j), Function.update x.2.1 j (x.1 j),x.2.2)

theorem exchange_one_twice (j : Pos m) : Function.Involutive (exchangeOne j) := by
  intro x; simp [exchangeOne]

theorem partial_step (e : Edge m n) (i : Pos m) (x) :
    partialSwap e i true x = exchangeOne (order e i) (partialSwap e i false x) := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) rfl) <;>
    by_cases h : j = order e i
  all_goals try subst j; simp [partialSwap,exchangeOne,crossed]
  all_goals simp [exchangeOne,partialSwap,Function.update_of_ne h,crossed,
    (show (order e).symm j ≠ i from fun he => h ((order e).symm_apply_eq.mp he))]

theorem partial_next (e : Edge m n) (i : Fin m) :
    partialSwap e i.succ false = partialSwap e i.castSucc true := by
  have h (j) : crossed e i.succ false j ↔ crossed e i.castSucc true j := by
    simp only [crossed,Fin.ext_iff,Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Bool.false_eq_true,and_false,or_false,and_true];omega
  funext x;simp only [partialSwap,h]

theorem partial_first (e : Edge m n) (x) : partialSwap e 0 false x = x := by
  simp [partialSwap,crossed]

theorem partial_last (e : Edge m n) (x) : partialSwap e (Fin.last m) true x = flipPair m x := by
  have h (j) : crossed e (Fin.last m) true j :=
    (Fin.le_last _).lt_or_eq.imp_right fun he => ⟨he,rfl⟩
  simp only [partialSwap,if_pos (h _)]
  rfl

def mismatch (e : Edge m n) (x : Pair m) (i : Pos m) :=
  decide (¬sameFull (x.1 (order e i)) (x.2.1 (order e i)))

def workFrame (b : Pos m → Bool) (i : Pos m) (a : Bool) := if a then after b i else prior b i

def monitor (e : Edge m n) (i : Pos m) (a : Bool) : Perm (Pair m) where
  toFun x := (x.1,x.2.1,workFrame (mismatch e x) i a x.2.2)
  invFun x := (x.1,x.2.1,(workFrame (mismatch e x) i a).symm x.2.2)
  left_inv _ := Prod.ext rfl (Prod.ext rfl (Equiv.symm_apply_apply _ _))
  right_inv _ := Prod.ext rfl (Prod.ext rfl (Equiv.apply_symm_apply _ _))

def program (e : Edge m n) : Stage m → Perm (Pair m)
  | (.carry,i,a) => (partial_twice e i a).toPerm _
  | (.rest,_,_) => 1
  | (.compare,i,a) => monitor e i a

def gate (e : Edge m n) (b : Branch) (i : Pos m) (x : Pair m) : Pair m :=
  match b with
  | .carry => exchangeOne (order e i) x
  | .rest => x
  | .compare => (x.1,x.2.1,check i (mismatch e x i) x.2.2)

def advance (b : Branch) (j : Fin m) (x : Pair m) : Pair m :=
  if b = .compare then (x.1,x.2.1,copy j x.2.2) else x

theorem gate_twice (e : Edge m n) (b i) : Function.Involutive (gate e b i) := by
  intro x
  cases b with
  | carry => exact exchange_one_twice _ _
  | rest => rfl
  | compare =>
    exact Prod.ext rfl (Prod.ext rfl (check_twice i (mismatch e x i) x.2.2))

theorem advance_twice (b) (i : Fin m) : Function.Involutive (advance b i) := by
  intro x
  unfold advance;split
  · exact Prod.ext rfl (Prod.ext rfl (copy_twice i x.2.2))
  rfl

@[simp] theorem program_first (e : Edge m n) (b : Branch) : program e (b,0,false) = 1 := by
  cases b
  · exact Equiv.ext (partial_first _)
  · rfl
  · rfl

theorem program_gate (e : Edge m n) (b : Branch) (i : Pos m) :
    program e (b,i,true) = (gate_twice e b i).toPerm _ * program e (b,i,false) := by
  cases b
  · exact Equiv.ext (partial_step _ _)
  · rfl
  · rfl

theorem program_step (e : Edge m n) (b : Branch) (i : Fin m) :
    program e (b,i.succ,false) = (advance_twice b i).toPerm _ * program e (b,i.castSucc,true) := by
  cases b
  · exact Equiv.ext (congrFun (partial_next e i))
  · rfl
  · apply Equiv.ext
    intro x
    exact Prod.ext rfl (Prod.ext rfl (prior_next (mismatch e x) i x.2.2))

def endStage (m : ℕ) (b : Branch) : Stage m := (b,Fin.last m,true)
@[simp] theorem program_swap (e : Edge m n) : program e (endStage m .carry) = flipPair m :=
  Equiv.ext (partial_last e)
@[simp] theorem program_rest (e : Edge m n) : program e (endStage m .rest) = 1 := rfl

variable {R : Type}
theorem program_test (e : Joint R m n) (x : Memory R m n) (h : x.2 e = clean m) :
    ((program e.2 (endStage m .compare) (fetch e x)).2.2 (Fin.last m)).2 = false ↔ equalAt e x.1 := by
  change (after (mismatch e.2 (fetch e x)) (Fin.last m) (x.2 e) (Fin.last m)).2 = _ ↔ _
  rw [h,compare_all]
  simp only [mismatch,decide_eq_false_iff_not,not_not,fetch,equalAt]
  constructor
  · intro ht i;obtain ⟨j,rfl⟩ := (order e.2).surjective i;exact ht _
  exact fun h i => h _

end JointAreaLaws.Clock
