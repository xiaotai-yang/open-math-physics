import JointAreaLaws.Engine.Scores

/-! Bit evaluation of the four-layer scalar transfer. The probe flags retain the identity branch used for the conditioning bound. -/
noncomputable section
namespace JointAreaLaws.Engine
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Port
variable {I : Type} {G : Shadow.Gauge I} {X J K A : I → Type}
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    [∀ i,Fintype (J i)] [∀ i,Fintype (K i)]
    {S : Shape G X} {U : Shape G J} {V : Shape G K}
    {w : ∀ i,J i → ℂ} {P : ∀ i,Loop.Tile (J i) (X i)}
    {Q : ∀ i,Loop.Tile (K i) (X i)}

structure Active (U : Shape G J) (S : Shape G X)
    (w : ∀ i,J i → ℂ) (P : ∀ i,Loop.Tile (J i) (X i)) : Prop where
  weight : Values U w
  entries : Cube U U S P

def phase {J : Type} (a : Bool × J) : ℂ := if a.1 then 0 else 1

omit [(i : I) → DecidableEq (X i)] in
theorem fromTile {T : ∀ i,Loop.FlagTile (J i) (X i)}
    (h : Cube (active U) (active U) S fun i => raw (T i)) :
    Active (active U) S (fun _ => phase) (fun i => raw (T i)) := by
  refine ⟨?_,h⟩
  apply Values.intro
  intro K D f a he ha
  have hu : (active (U.lift he)).index a := ha
  exact Near.ite (flag_bit hu.fst) (Near.zero _) (Near.one _)

namespace Active
omit [(i : I) → DecidableEq (X i)] in
theorem pair {r : ∀ i,K i → ℂ} (h : Active U S w P) (g : Active V S r Q) :
    Active (U.prod V) S (fun i a => w i a.1*r i a.2) fun i => Loop.product (P i) (Q i) := by
  constructor
  · apply Values.intro
    intro K D f a he ha
    have hu : ((U.lift he).prod (V.lift he)).index a := ha
    exact (h.weight.visit he hu.fst).mul (g.weight.visit he hu.snd)
  apply Cube.intro
  intro K D f a b x y he ha hb hx hy
  have ha' : ((U.lift he).prod (V.lift he)).index a := ha
  have hb' : ((U.lift he).prod (V.lift he)).index b := hb
  exact (((h.entries.lift he).grid ha'.fst hb'.fst).mul
    ((g.entries.lift he).grid ha'.snd hb'.snd)).get hx hy

omit [(i : I) → DecidableEq (X i)] in
theorem adjoint (h : Active U S w P) :
    Active U S (fun i a => star (w i a)) (fun i => Loop.adj (P i)) := by
  refine ⟨Near.star h.weight,?_⟩
  apply Cube.intro
  intro K D f a b x y he ha hb hx hy
  exact ((h.entries.lift he).get ha hb hy hx).star

def probeOp {X : Type} [DecidableEq X] (V : Op X) : Loop.Tile Bool X :=
  fun a _ => if a then 1 else V

theorem probe {B : ∀ i,Op (X i)} (hb : Grid S S B) :
    Active (flag G) S (fun _ b => if b then 0 else 1) (fun i => probeOp (B i)) := by
  constructor
  · apply Values.intro
    intro K D f a he ha
    have hh : (flag (G.lift he)).index a := ha
    exact Near.ite (flag_bit hh) (Near.zero _) (Near.one _)
  apply Cube.intro
  intro K D f a b x y he ha hb' hx hy
  have hh : (flag (G.lift he)).index a := ha
  exact (grid_ite (flag_bit hh) (Grid.one _) (hb.lift he)).get hx hy

omit [(i : I) → DecidableEq (X i)] in
theorem scalar (h : Active U S w P) :
    Grid U U (fun i => Loop.transfer (fun a b => w i a • P i a b)) := by
  apply Grid.intro
  intro K D f a b he ha hb
  exact (((h.entries.lift he).grid ha hb).smul (h.weight.visit he ha)).trace

end Active

def side (U : Shape G J) := (flag G).prod ((U.prod (flag G)).prod U)
def layers (U : Shape G J) (V : Shape G K) := (side U).prod (side V)

structure Located (U : Shape G J) (S : Shape G X) (k : ∀ i,A i)
    (P : ∀ i,Operator (A i) (J i) (X i)) : Prop where
  live : Active U S (fun i => (P i).weights (k i)) (fun i => (P i).terms (k i))

variable {k : ∀ i,A i} {R : ∀ i,Operator (A i) (J i) (X i)}
    {T : ∀ i,Operator (A i) (K i) (X i)}
    {B C E F : ∀ i,A i → Op (X i)}

theorem Located.side (h : Located U S k R) (hb : Grid S S fun i => B i (k i))
    (hc : Grid S S fun i => C i (k i)) :
    Located (side U) S k fun i => (R i).side (B i) (C i) :=
  ⟨(Active.probe hb).pair ((h.live.pair (Active.probe hc)).pair h.live.adjoint)⟩

theorem Located.four (h : Located U S k R) (g : Located V S k T)
    (hb : Grid S S fun i => B i (k i)) (hc : Grid S S fun i => C i (k i))
    (he : Grid S S fun i => E i (k i)) (hf : Grid S S fun i => F i (k i)) :
    let P i := ((R i).side (B i) (C i)).pair ((T i).side (E i) (F i))
    Grid (layers U V) (layers U V) fun i => Loop.transfer (gate (P i).weights (P i).terms (k i)) :=
  ((h.side hb hc).live.pair (g.side he hf).live).scalar


end JointAreaLaws.Engine
