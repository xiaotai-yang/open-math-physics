import JointAreaLaws.Shadow.Endpoint
import JointAreaLaws.Shadow.Pressure
import JointAreaLaws.Field.Local

/-! Index permutations for embedding the two end interactions, with exact identity factors on every unused component. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Step Cells
variable {I A : Type} [Fintype A] [DecidableEq A] {G : Gauge I}
    {X Y : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
    [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)]
    {S : Shape G X} {T : Shape G Y} {U : Shape G (fun _ => A)}
    {k : I → ℕ} {W : ∀ i,Fin (k i) → Type}
    [∀ i j,Fintype (W i j)] [∀ i j,DecidableEq (W i j)]
    {V : Shape G (fun i => Layer (W i))}

theorem Grid.onLeft {P : ∀ i,Op (X i)} (h : Grid S S P) (T : Shape G Y) :
    Grid (S.prod T) (S.prod T) fun i => leftOp _ (Y i) (P i) := h.kronecker (Grid.one T)
theorem Grid.onRight {P : ∀ i,Op (Y i)} (h : Grid T T P) (S : Shape G X) :
    Grid (S.prod T) (S.prod T) fun i => rightOp (X i) _ (P i) :=
  ((Grid.one S).kronecker h).congr fun _ => (Cells.right_eq _ _).symm
theorem Grid.combine {P : ∀ i,Op (X i)} {Q : ∀ i,Op (Y i)}
    (h : Grid S S P) (g : Grid T T Q) :
    Grid (S.prod T) (S.prod T) fun i => Search.combine (P i) (Q i) :=
  (h.onLeft T).add (g.onRight S)

theorem Grid.attachL {P : ∀ i,Op (X i × A)} (h : Grid (S.prod U) (S.prod U) P)
    (T : Shape G Y) (V : Shape G (fun i => Layer (W i))) :
    let Z := (U.core V).prod (S.prod T)
    Grid Z Z fun i => Step.attachL (Y i) A (W i) (P i) := by
  intro Z
  apply Grid.intro
  intro J D f x y he hx hy
  let K := U.lift he
  let L := V.lift he
  let M := S.lift he
  let N := T.lift he
  let R := ((K.prod K).prod L).prod (M.prod N)
  have ha : R.index x := hx
  have hb : R.index y := hy
  have hh : Grid (M.prod K) (M.prod K) (fun j => P (f j)) := h.lift he
  have hu := hh.get (ha.snd.fst.pair ha.fst.fst.fst) (hb.snd.fst.pair hb.fst.fst.fst)
  have hv := (Grid.one (K.prod L)).get (ha.fst.fst.snd.pair ha.fst.snd)
    (hb.fst.fst.snd.pair hb.fst.snd)
  have hw := (Grid.one N).get ha.snd.snd hb.snd.snd
  exact (hu.mul hv).mul hw

theorem Grid.attachR {P : ∀ i,Op (Y i × A)} (h : Grid (T.prod U) (T.prod U) P)
    (S : Shape G X) (V : Shape G (fun i => Layer (W i))) :
    let Z := (U.core V).prod (S.prod T)
    Grid Z Z fun i => Step.attachR (X i) A (W i) (P i) := by
  intro Z
  apply Grid.intro
  intro J D f x y he hx hy
  let K := U.lift he
  let L := V.lift he
  let M := S.lift he
  let N := T.lift he
  let R := ((K.prod K).prod L).prod (M.prod N)
  have ha : R.index x := hx
  have hb : R.index y := hy
  have hh : Grid (N.prod K) (N.prod K) (fun j => P (f j)) := h.lift he
  have hu := hh.get (ha.snd.snd.pair ha.fst.fst.snd) (hb.snd.snd.pair hb.fst.fst.snd)
  have hv := (Grid.one (K.prod L)).get (ha.fst.fst.fst.pair ha.fst.snd)
    (hb.fst.fst.fst.pair hb.fst.snd)
  have hw := (Grid.one M).get ha.snd.fst hb.snd.fst
  exact (hu.mul hv).mul hw


end JointAreaLaws.Shadow
