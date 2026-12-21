import JointAreaLaws.Plane.Lead

/-! Exact two-site form of each product of neighbors. -/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs Finset
variable {m : ℕ}

def readSlot (x : Lead m) (i : Fin (m+2)) : Bool :=
  Fin.cases x.1.1 (fun j => Fin.lastCases x.2 (fun k => x.1.2 k) j) i

theorem read_head (x : Lead m) : readSlot x 0 = x.1.1 := rfl
theorem read_mid (x : Lead m) (i : Fin m) : readSlot x i.castSucc.succ = x.1.2 i := by
  simp [readSlot]
theorem read_last (x : Lead m) : readSlot x (Fin.last (m+1)) = x.2 := by
  rw [show Fin.last (m+1) = (Fin.last m).succ from rfl];simp only [readSlot,Fin.cases_succ,Fin.lastCases_last]

def slots (m : ℕ) : Lead m ≃ (Fin (m+2) → Bool) where
  toFun := readSlot
  invFun v := ((v 0,fun i => v i.castSucc.succ),v (Fin.last (m+1)))
  left_inv x := Prod.ext (Prod.ext (read_head x) (funext (read_mid x))) (read_last x)
  right_inv v := by
    funext i
    cases i using Fin.cases with
    | zero => exact read_head _
    | succ j =>
      cases j using Fin.lastCases with
      | last => exact read_last _
      | cast k => exact read_mid _ k

theorem slots_head (x : Lead m) : slots m x 0 = x.1.1 := read_head x
theorem slots_mid (x : Lead m) (i : Fin m) : slots m x i.castSucc.succ = x.1.2 i := read_mid x i
theorem slots_last (x : Lead m) : slots m x (Fin.last (m+1)) = x.2 := read_last x

def bondChange (e : Fin (m+1)) (x : Lead m) : Lead m :=
  ((x.1.1, (if e.val = 0 then turn e x.1.2 else
    turn e (turn ⟨e.val-1,by omega⟩ x.1.2))),x.2)

def bondMark (e : Fin (m+1)) (x : Lead m) :=
  (if e.val = 0 then Complex.I else -1) * bitSign (slots m x e.castSucc) * ending e x.2

theorem atStart (m : ℕ) :
    major m (0 : Fin (m+1)).castSucc * major m (0 : Fin (m+1)).succ =
    mono (bondChange 0) (bondMark 0) := by
  change headOp m * jordan 0 = _
  rw [headOp,jordan,mono_pair]
  congr 1
  · funext x; simp [bondChange,firstFlip,hopFlip]
  funext x
  simp only [bondMark,mark,firstFlip,Fin.val_zero,if_true,bitSign_not,parity_zero,
    show (0:Fin (m+1)).castSucc = 0 from rfl,slots_head]
  ring

theorem bond_change (i : Fin m) (x : Lead m) :
    bondChange i.succ x = ((x.1.1,turn i.succ (turn i.castSucc x.1.2)),x.2) := by
  simp [bondChange];rfl

theorem mark_pair (i : Fin m) (x : Lead m) :
    mark i.castSucc x * mark i.succ x = bitSign (x.1.2 i) * ending i.succ x.2 := by
  have he : i.castSucc ≠ Fin.last m := by simp [Fin.ext_iff,ne_of_lt i.isLt]
  have ht : ending i.castSucc x.2 = 1 := if_neg he
  unfold mark
  rw [ht,mul_one,parity_next]
  calc
    _ = (bitSign x.1.1 * bitSign x.1.1) * (parity i.castSucc x.1.2 * parity i.castSucc x.1.2)
       * bitSign (x.1.2 i) * ending i.succ x.2 := by ring
    _ = _ := by rw [bitSign_sq,parity_sq,one_mul,one_mul]

theorem atNext (i : Fin m) :
    major m i.succ.castSucc * major m i.succ.succ =
    mono (bondChange i.succ) (bondMark i.succ) := by
  change jordan i.castSucc * jordan i.succ = _
  rw [jordan,jordan,mono_pair]
  congr 1
  · funext x; simp [hopFlip,bond_change]
  funext x
  rw [mark_turn,if_pos (show i.castSucc < i.succ by simp [Fin.lt_def]),
    mul_mul_mul_comm,neg_mul_neg,Complex.I_mul_I,mark_pair,bondMark,if_neg (by simp),
    show i.succ.castSucc = i.castSucc.succ from rfl,slots_mid,mul_assoc]

theorem lead_pair (e : Fin (m+1)) :
    major m e.castSucc * major m e.succ = mono (bondChange e) (bondMark e) := by
  cases e using Fin.cases
  · exact atStart _
  exact atNext _

end JointAreaLaws.Plane
