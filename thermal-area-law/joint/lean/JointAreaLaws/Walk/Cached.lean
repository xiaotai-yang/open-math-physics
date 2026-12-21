import JointAreaLaws.Walk.Sides

/-! An integer score computed from one site and the two available interval products. The score outside the physically reachable set has no role in the program. -/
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


def transferOrder (S : Board C L A X B) := (Engine.score S.sc.filtered).e

def save (S : Board C L A X B) (i : I) :=
  Fold.store (Fold.flag S.pool) S.transferOrder i

namespace Interval
variable {i : I} {n : ℕ}
def left (R : S.Interval i n) (W : S.Requests) (v : S.State i n) (k : Fin n) :=
  S.save i (Fold.forward (Fold.weight W i) (Fold.cost S.pool i) (R.prefixList v k))
def rightData (R : S.Interval i n) (W : S.Requests) (v : S.State i n) (k : Fin n) :=
  S.save i (Fold.backward (Fold.weight W i) (Fold.cost S.pool i) (R.suffixList v k))

end Interval

theorem Reader.answer (h : S.Reader W) (he : Extension C D f)
    (hx : Calc D fun j => S.call.data (f j) ((R j).x (k j)))
    (hl : Calc D fun j => (R j).left W (v j) (k j))
    (hr : Calc D fun j => (R j).rightData W (v j) (k j))
    {u : ∀ j,S.Choice (f j)}
    (hu : Calc D fun j => S.coordinates (f j) (u j)) :
    Packed D (fun j => S.transferOrder (f j)) (fun j => (R j).answer W (v j) (k j) (u j)) := by
  have ht := (Fold.Reader.routine h).lift he
  have hm := (hx.pair hu).pair (Calc.const D true)
  have hp := ht.center (l := fun j => (R j).prefixList (v j) (k j))
    (x := fun j => (R j).middle (k j) (u j)) (r := fun j => (R j).suffixList (v j) (k j))
    hl hm hr
  exact hp

theorem Reader.score (h : S.Reader W) (he : Extension C D f)
    (hx : Calc D fun j => S.call.data (f j) ((R j).x (k j)))
    (hl : Calc D fun j => (R j).left W (v j) (k j))
    (hr : Calc D fun j => (R j).rightData W (v j) (k j))
    {u : ∀ j,(S.a (f j)).Index A}
    (ha : ∀ j,Allowed S.e (S.a (f j)) (S.b (f j)) (u j))
    (hu : Calc D fun j => indices S.e (S.a (f j)) (u j)) :
    Calc D fun j => (R j).score W (v j) (k j) (u j) := by
  let y j : S.Choice (f j) := ⟨u j,ha j⟩
  have hp := h.answer (R := R) (k := k) (v := v) he hx hl hr (u := y) hu
  have g := S.sc.lift he
  have hd := hp.log ((Fold.Reader.routine h).hw.pull he) g.size.known g.size.size
  have hb := Calc.taxApprox (g.cell S.e).width g.pen.known g.size.known g.size.size
  have hm : Calc D (fun j => ((2:ℚ)^(S.a (f j)).base)⁻¹) :=
    ((Calc.const D 1).qdiv ((Calc.const D 2).qpow g.base.known g.base.size)).congr
      fun _ => one_div _
  apply (hd.query hb hm).congr
  intro j
  rw [Interval.score,dif_pos (ha j)];rfl

theorem Reader.choose (h : S.Reader W) (he : Extension C D f)
    (hx : Calc D fun j => S.call.data (f j) ((R j).x (k j)))
    (hl : Calc D fun j => (R j).left W (v j) (k j))
    (hr : Calc D fun j => (R j).rightData W (v j) (k j)) :
    Calc D fun j => S.coordinates (f j) ((R j).result h (v j) (k j)) := by
  apply Walk.select (S.sc.lift he) S.e (fun j => (R j).score W (v j) (k j))
  intro K E g u hg hv hc
  exact h.score (R := fun j => R (g j)) (k := fun j => k (g j))
    (v := fun j => v (g j)) (he.trans hg) (hg.lift hx) (hg.lift hl) (hg.lift hr)
    (u := u) (fun j => (R (g j)).allowed h _ _ (hv j)) hc

end Board


end JointAreaLaws.Walk
