import JointAreaLaws.Engine.Register

/-! The physical order of each group and the operator crossing from one group to the next. -/
noncomputable section
namespace JointAreaLaws.Engine
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Channel Segment
variable {I J A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {G : Shadow.Gauge I} {D : Context J} {f : J → I} {a : I → Plan} {L : ℕ}
    {e : Code.Order A} {h : Scale G L a} {b : I → ℝ}
    {M : ∀ i,Row A ((a i).Inner A)} {P : ∀ i,(a i).Pair A} {z : I → ℂ}

def ends (G : Shadow.Gauge I) (e : Code.Order A) :=
  (Shape.fixed G e).prod (Shape.fixed G e)

structure Presented (h : Scale G L a) (e : Code.Order A)
    (M : ∀ i,Row A ((a i).Inner A)) : Prop where
  left : Interior (h.cell e) fun i => (M i).first
  middle : Interior (h.cell e) fun i => (M i).core
  right : Interior (h.cell e) fun i => (M i).last
  west : Grid (ends G e) (ends G e) fun i => (M i).west
  east : Grid (ends G e) (ends G e) fun i => (M i).east
  bond : Grid (ends G e) (ends G e) fun i => (M i).bond

omit [DecidableEq A] [Nonempty A] in
theorem Presented.lift (g : Presented h e M) (he : Extension G.C D f) :
    Presented (h.lift he) e (fun j => M (f j)) :=
  ⟨g.left.lift he,g.middle.lift he,g.right.lift he,g.west.lift he,g.east.lift he,g.bond.lift he⟩

omit [Nonempty A] in
theorem endBlock {K : ∀ i,Step.Terms ((a i).Register A)} {B : I → Op (A × A)}
    (hg : Interior (h.cell e) K) (hb : Grid (ends G e) (ends G e) B) :
    let Z := (h.cell e).prod (Shape.fixed G e)
    Grid Z Z (fun i => Row.endBlock (K i) (B i)) := by
  intro Z
  have he : Grid Z Z (fun i => Segment.flip _ _ (Stitch.extend A
      (Stitch.sndView A A ((a i).Inner A)) (B i))) := by
    apply Grid.intro
    intro K E f x y hu hx hy
    let U := Shape.fixed (G.lift hu) e
    let V := (h.lift hu).layer e
    let T := (((U.prod U).prod V).prod U)
    have ha : T.index x := hx
    have hd : T.index y := hy
    have hh : Grid (U.prod U) (U.prod U) fun j => B (f j) := hb.lift hu
    have hw := hh.get (ha.snd.pair ha.fst.fst.snd) (hd.snd.pair hd.fst.fst.snd)
    exact hw.mul ((Grid.one (U.prod V)).get (ha.fst.fst.fst.pair ha.fst.snd)
      (hd.fst.fst.fst.pair hd.fst.snd))
  exact (hg.assemble.onLeft (Shape.fixed G e)).add he

omit [Nonempty A] in
theorem Presented.cluster (g : Presented h e M) :
    Cluster (h.cell e) (h.cell e) (Shape.fixed G e) (h.layer e) (fun i => (M i).group) :=
  ⟨endBlock g.left g.west,endBlock g.right g.east,g.middle⟩

omit [Nonempty A] in
theorem Presented.inter (g : Presented h e M) :
    let Z := (h.cell e).prod (h.cell e)
    Grid Z Z (fun i => (M i).inter) := by
  intro Z
  apply Grid.intro
  intro K E f x y hu hx hy
  let U := Shape.fixed (G.lift hu) e
  let V := (h.lift hu).layer e
  let T := (U.prod U).prod V
  have ha : (T.prod T).index x := hx
  have hd : (T.prod T).index y := hy
  have hh : Grid (U.prod U) (U.prod U) fun j => (M (f j)).bond := g.bond.lift hu
  have hw := hh.get (ha.fst.fst.fst.pair ha.snd.fst.fst)
    (hd.fst.fst.fst.pair hd.snd.fst.fst)
  have he := (Grid.one (U.prod V)).get (ha.fst.fst.snd.pair ha.fst.snd)
    (hd.fst.fst.snd.pair hd.fst.snd)
  have hi := (Grid.one (U.prod V)).get (ha.snd.fst.snd.pair ha.snd.snd)
    (hd.snd.fst.snd.pair hd.snd.snd)
  exact (hw.mul he).mul hi


end JointAreaLaws.Engine
