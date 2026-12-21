import JointAreaLaws.Walk.Calibrate

/-! One update at each position fixes the scanned prefix and leaves the suffix unchanged. This allows the proof to use exactly the saved blocks even for a query at a different local field. -/
noncomputable section
namespace JointAreaLaws.Walk
open Bits Code Finset Gibbs Matrix Real Search
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates Engine Shadow Conditioning Segment
variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X : I → Type} {C : Context I} {L : ℕ} {D : Context J} {f : J → I}
namespace Board
variable {S : Board C L A X B} {m : ℕ} {i : I} {W : S.Requests}
namespace Interval
variable (R : S.Interval i m)

def stage (h : S.Reader W) (v : S.State i m) (k : ℕ) :=
  ((List.finRange m).take k).foldl (R.update h) v

theorem stage_end (h : S.Reader W) (v : S.State i m) : R.stage h v m = R.pass h v := by
  rw [stage,pass,List.take_of_length_le List.length_finRange.le]

theorem stage_succ (h : S.Reader W) (v : S.State i m) (j : Fin m) :
    R.stage h v (j.val+1) = R.update h (R.stage h v j) j := by
  rw [stage,List.take_succ_eq_append_getElem (by simp),List.foldl_append,List.getElem_finRange]
  rfl

theorem right (h : S.Reader W) (v : S.State i m) (j : Fin m) (k : ℕ) (hk : k ≤ j.val) :
    R.stage h v k j = v j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let i' : Fin m := ⟨k,by omega⟩
    have he : j ≠ i' := by intro e;have := congrArg Fin.val e;dsimp [i'] at this;omega
    rw [R.stage_succ h v i',update,Function.update_of_ne he]
    exact ih (by omega)

theorem fixed (h : S.Reader W) (v : S.State i m) (j : Fin m)
    (k l : ℕ) (hk : j.val < k) (hl : k ≤ l) (hm : l ≤ m) :
    R.stage h v l j = R.stage h v k j := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases he : k = l+1
    · rw [he]
    let i' : Fin m := ⟨l,hm⟩
    have hh : j ≠ i' := by intro e;have := congrArg Fin.val e;dsimp [i'] at this;omega
    rw [R.stage_succ h v i',update,Function.update_of_ne hh]
    exact ih (by omega) (by omega)

theorem pass_at (h : S.Reader W) (v : S.State i m) (j : Fin m) :
    R.pass h v j = R.result h (R.stage h v j) j := by
  rw [← R.stage_end,R.fixed h v j (j.val+1) m (by omega) j.isLt le_rfl,
    R.stage_succ,update,Function.update_self]

theorem left_list (h : S.Reader W) (v : S.State i m) (j : Fin m) :
    R.prefixList (R.stage h v j) j = R.prefixList (R.pass h v) j := by
  rw [← R.stage_end]
  unfold prefixList
  apply List.ext_getElem
  · simp
  intro k hk hk'
  have ht : k < j.val := by simpa using hk
  rw [List.getElem_take,List.getElem_take,List.getElem_ofFn,List.getElem_ofFn,
    R.tape_eq,R.tape_eq]
  rw [R.fixed h v ⟨k,ht.trans j.isLt⟩ j.val m ht j.isLt.le le_rfl]

theorem right_list (h : S.Reader W) (v : S.State i m) (j : Fin m) :
    R.suffixList (R.stage h v j) j = R.suffixList v j := by
  unfold suffixList
  apply List.ext_getElem
  · simp
  intro k hk hk'
  rw [List.getElem_drop,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn,R.tape_eq,R.tape_eq]
  rw [R.right h v _ j.val (by dsimp;omega)]

end Interval
end Board


end JointAreaLaws.Walk
