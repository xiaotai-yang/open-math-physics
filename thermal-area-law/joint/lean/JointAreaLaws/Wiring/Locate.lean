import JointAreaLaws.Wiring.Board
import JointAreaLaws.Code.Check

/-! Reading a site dimension, testing whether a slot is occupied, and locating its source index. The same code serves both cells of a coupling. -/
noncomputable section
namespace JointAreaLaws.Wiring
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {a : ∀ i,Place (f i)} {l : ∀ i,Packing.Local R (width (f i))}

structure Directory (C : Context I) (f : I → Job M d R t) (a : ∀ i, Place (f i)) : Prop
    extends Basics C f where
  hr : 0 < R
  address : Calc C fun i => (a i).val
  labels : Calc C fun i => Wiring.labels (f i) (a i)

structure Coordinate (C : Context I) (l : ∀ i,Packing.Local R (width (f i))) : Prop where
  w : Calc C fun i => (l i).1.val
  b : Calc C fun i => (l i).2.1.val
  r : Calc C fun i => (l i).2.2.1.val
  x : Calc C fun i => (l i).2.2.2.val

theorem Coordinate.lift (h : Coordinate C (f := f) l) (he : Extension C D g) :
    Coordinate D (f := fun j => f (g j)) (fun j => l (g j)) :=
  ⟨he.lift h.w,he.lift h.b,he.lift h.r,he.lift h.x⟩

theorem lookup_code {L : I → Labels} {s : I → ℕ} (h : Calc C L) (hs : Calc C s) :
    Calc C fun i => lookup (L i) (s i) :=
  ((h.filter (p := fun i a => decide (a.1=s i)) fun _ _ _ _ he hx _ =>
    hx.fst.eq (he.lift hs)).headD (0,1)).snd

namespace Directory
variable (u : Directory C f a)
include u

theorem lift (he : Extension C D g) :
    Directory D (fun j => f (g j)) (fun j => a (g j)) :=
  ⟨u.toBasics.lift he,u.hr,he.lift u.address,he.lift u.labels⟩

theorem position (v : Coordinate C (f := f) l) :
    Calc C fun i => (a i).val*span R (width (f i))+Packing.offset (l i) :=
  (u.address.mul u.step).add ((((v.w.mul u.k.succ.succ).add v.b).mul (Calc.const _ R)).add v.r)

theorem assigned (v : Coordinate C (f := f) l) :
    Calc C fun i => source (f i).n (a i) (l i) := by
  have ht := u.position v
  exact (Check.lt ht u.excess).select (((Calc.const _ 2).mul ht).add v.x) (ht.add u.excess)

theorem occupied (v : Coordinate C (f := f) l) :
    Check C fun i => used (f i).n (a i) (l i) := by
  have hs := (Check.lt (u.position v) u.excess).either (Check.eq v.x (Calc.const C 0))
  exact (hs.both (Check.lt (u.assigned v) u.n)).congr fun i => by simp only [used,live,source,Fin.ext_iff,Fin.val_zero]

theorem dim (v : Coordinate C (f := f) l) :
    Calc C fun i => sizeAt (f i).Λ (a i,l i) :=
  ((u.occupied v).select (lookup_code u.labels (u.assigned v)) (Calc.const _ 1)).congr
    fun _ => found_at _ u.hr _ _

theorem marked (v : Coordinate C (f := f) l) {L : I → List ℕ} (hl : Calc C L) :
    Check C fun i => Packing.marked (f i).n (L i) (a i,l i) :=
  (u.occupied v).both (Check.mem (u.assigned v) hl)
end Directory

theorem main {j : ∀ i,Place (f i)} (h : Basics C f) (hr : 0 < R)
    (hx : Calc C fun i => data (f i) (j i)) : Directory C f j :=
  ⟨h,hr,hx.fst,hx.snd.fst⟩

theorem successor {j : ∀ i,Place (f i)} (h : Basics C f) (hr : 0 < R)
    (hx : Calc C fun i => data (f i) (j i)) :
    Directory C f (fun i => finRotate _ (j i)) :=
  ⟨h,hr,h.next (j := j) hx.fst,hx.snd.snd.fst⟩


end JointAreaLaws.Wiring
