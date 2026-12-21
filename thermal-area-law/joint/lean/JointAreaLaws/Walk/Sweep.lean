import JointAreaLaws.Walk.Cached
import JointAreaLaws.Code.Sweep

/-! One complete sweep of the encoded fields and the prescribed number of repetitions, charged against the interval length. -/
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
variable {S : Board C L A X B} {W : S.Requests} {m : J → ℕ}
    {R : ∀ j,S.Interval (f j) (m j)} {v : ∀ j,S.State (f j) (m j)} {k : ∀ j,Fin (m j)}


namespace Interval
variable {i : I} {n : ℕ}
def string (R : S.Interval i n) (v : S.State i n) :=
  List.ofFn (fun j => Fold.flag S.pool i (R.tape v j))

theorem step (h : S.Reader W) (he : Extension C D f)
    (hx : Calc D fun j => Fold.flag S.pool (f j) ((R j).tape (v j) (k j)))
    (hl : Calc D fun j => (R j).left W ((R j).pass h (v j)) (k j))
    (hr : Calc D fun j => (R j).rightData W (v j) (k j)) :
    Calc D fun j => Fold.flag S.pool (f j) ((R j).tape ((R j).pass h (v j)) (k j)) := by
  let Y j := (R j).stage h (v j) (k j)
  have ha : Calc D fun j => (R j).left W (Y j) (k j) :=
    hl.congr fun j => by simp only [left,Y,left_list]
  have hb : Calc D fun j => (R j).rightData W (Y j) (k j) :=
    hr.congr fun j => by simp only [rightData,Y,right_list]
  have hz : Calc D fun j => S.call.data (f j) ((R j).x (k j)) := hx.fst.fst
  have hy := h.choose (k := k) (R := R) (v := Y) he hz ha hb
  apply ((hz.pair hy).pair (Calc.const _ false)).congr
  intro j;rw [tape_eq,pass_at];rfl

variable {T : Tape J}

theorem items (R : ∀ j,S.Interval (f j) (m j)) (v : ∀ j,S.State (f j) (m j)) :
    Items (C.pull f).r fun j => (R j).string (v j) :=
  (Fold.Short.reindex (Fold.flag_size S.pool) f).inputs (fun j => (R j).tape (v j))

theorem sweep (h : S.Reader W) (ht : Supply (C.pull f) T)
    (hn : Size T.r m) (hx : Reads T fun j => (R j).string (v j)) :
    Reads T fun j => (R j).string ((R j).pass h (v j)) := by
  let x j := (R j).tape (v j)
  let y j := (R j).tape ((R j).pass h (v j))
  rw [← ht.size] at hn
  have hv := (Fold.Reader.routine h).lift (Extension.pull C f)
  apply (hv.sweep (x := x) ht ((Fold.Reader.caps h).reindex f) hn hx y ?_).fst
  intro H D u k he _ hi hl hr
  exact step (R := fun j => R (u j)) (k := k) (v := fun j => v (u j))
    h ((Extension.pull C f).trans he) hi hl hr

theorem iterate (h : S.Reader W) (ht : Supply (C.pull f) T)
    (hn : Size T.r m) (hx : Reads T fun j => (R j).string (v j)) :
    Reads T fun j => (R j).string ((R j).optimize h (v j)) := by
  let N j := (S.a (f j)).scans
  let X' j k := (R j).string ((R j).round h (v j) k)
  have hs : Linear T.r T.n m :=
    hx.length_bound.mono (fun j => (List.length_ofFn (f := fun k => Fold.flag S.pool (f j)
      ((R j).tape (v j) k))).symm.le)
  have hsc := S.sc.scans.lift (Extension.pull C f)
  apply ht.repeat hsc.known hsc.size X' hx
  · let K := Time N
    have hi := items (f := fun j : K => f (owner j))
      (fun j => R (owner j)) (fun j => (R (owner j)).round h (v (owner j)) (turn j))
    apply Capacity.list
    · have he : (fun j : K => C.r (f (owner j))) = (T.pull owner).r :=
        congrArg (fun r => fun j : K => r (owner j)) ht.size
      rw [← he];exact hi
    exact (hs.reindex owner).mono (fun j => List.length_ofFn.le)
  intro H E u k he _ hk hc hu
  have hm : Size E.r (fun l => m (u l)) := by
    rw [← he.size]
    rw [← ht.size] at hn
    exact hn.reindex u
  have hy := sweep (f := f ∘ u) (R := fun l => R (u l))
    (v := fun l => (R (u l)).round h (v (u l)) (k l)) h he hm hu
  exact hy.congr fun l => by rw [show X' _ _ = (R (u l)).string
    ((R (u l)).round h (v (u l)) (k l+1)) from rfl,round,Function.iterate_succ_apply'];rfl

end Interval
end Board


end JointAreaLaws.Walk
