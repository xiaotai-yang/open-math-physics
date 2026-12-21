import JointAreaLaws.Walk.Board
import JointAreaLaws.Fold.Reader

/-! A fixed open interval of row records. The query bit is attached to the outgoing transition of the candidate site. -/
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
variable (S : Board C L A X B) {m : ℕ} {i : I}

abbrev Label (S : Board C L A X B) (i : I) := (S.a i).Grid
abbrev Requests (S : Board C L A X B) := Pool.Weights S.Letter S.Label
abbrev ScoreBlock (S : Board C L A X B) (i : I) := Numeric.Block (Boundary.Double (S.Label i))

def Reader (S : Board C L A X B) (W : S.Requests) :=
  Fold.Reader S.pool true S.sc.filtered W

structure Interval (i : I) (m : ℕ) where
  x : Fin m → X i
  grouped : Grouped (fun k => S.row i (x k)) (finRotate m) ((S.a i).link (S.b i))
  length : 0 < m
  limit : (m:ℝ) ≤ exp (S.a i).prec

abbrev State (S : Board C L A X B) (i : I) (m : ℕ) := Fin m → S.Choice i
def fields {i : I} {m : ℕ} (v : S.State i m) (j : Fin m) :=
  (S.config i).fields (v j).val
def good (v : S.State i m) := ∀ j,Stable S.e (S.a i) (S.b i) (v j).val

variable {S}

theorem fields_h (v : S.State i m) : Field.Legal (S.fields v) :=
  fun _ => (S.config i).fields_h _

theorem good.ready {v : S.State i m} (h : S.good v) :
    Conditioning.Ready ((S.a i).ball (S.b i)) (S.fields v) :=
  ⟨fields_h v,fun j => (h j).small⟩

theorem fields_update (v : S.State i m) (j : Fin m) (w : S.Choice i) :
    S.fields (Function.update v j w) =
      Function.update (S.fields v) j ((S.config i).fields w.val) := by
  funext k
  by_cases he : k = j
  · subst k;simp [fields]
  simp [fields,Function.update_of_ne he]

namespace Interval
variable (R : S.Interval i m)

def letters (v : S.State i m) (j : Fin m) : S.Letter i := (R.x j,v j)
def tape (v : S.State i m) := Fold.mark (R.letters v) ∅
def prefixList (v : S.State i m) (j : Fin m) := (List.ofFn (R.tape v)).take j.val
def suffixList (v : S.State i m) (j : Fin m) := (List.ofFn (R.tape v)).drop (j.val+1)
def middle (j : Fin m) (w : S.Choice i) : Fold.Marked (S.Letter i) := ((R.x j,w),true)

theorem line (v : S.State i m) : S.pool.line i (R.letters v) := R.grouped
theorem tape_eq (v : S.State i m) (j : Fin m) :
    R.tape v j = ((R.x j,v j),false) := by simp [tape,letters,Fold.mark]

theorem marked (v : S.State i m) (j : Fin m) (w : S.Choice i) :
    List.ofFn (Fold.mark (R.letters (Function.update v j w)) {j}) =
      R.prefixList v j ++ R.middle j w :: R.suffixList v j := by
  let y := Fold.mark (R.letters (Function.update v j w)) {j}
  have he (k : Fin m) (hk : k ≠ j) : y k = R.tape v k := by
    simp [y,tape,letters,Fold.mark,hk]
  have h₁ : (List.ofFn y).take j.val = R.prefixList v j := by
    apply List.ext_getElem
    · simp [prefixList]
    intro k hk hk'
    have ht : k < j.val := by simpa using hk
    unfold prefixList at hk' ⊢
    rw [List.getElem_take,List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    exact he _ (by intro e;have := congrArg Fin.val e;dsimp at this;omega)
  have h₂ : (List.ofFn y).drop (j.val+1) = R.suffixList v j := by
    apply List.ext_getElem
    · simp [suffixList]
    intro k hk hk'
    unfold suffixList at hk' ⊢
    rw [List.getElem_drop,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
    exact he _ (by intro e;have := congrArg Fin.val e;dsimp at this;omega)
  have h₃ : y j = R.middle j w := by simp [y,middle,letters,Fold.mark]
  rw [← h₁,← h₂,← h₃,Fold.pivot]

end Interval
end Board


end JointAreaLaws.Walk
