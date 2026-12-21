import JointAreaLaws.Engine.Package

/-! Local tensors for adjacent sites. The active and deleted alternatives share one data layout including a distinguished idle label. -/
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
variable {K : I → Type} [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)] {V : Shape G K}
    {Q R : ∀ i,(a i).Package A (K i)} {j : ∀ i,K i} {soft : Bool}
    {B : ∀ i,Op ((a i).Register A × (a i).Register A)}

def flag (G : Shadow.Gauge I) := Shape.fixed G (alphabet Bool)
def active (V : Shape G K) := (flag G).prod V
def score (V : Shape G K) := (flag G).prod (V.prod V)

theorem flag_bit {x : I → Bool} (h : (flag G).index x) : Calc G.C x :=
  (h.eq (fixed_index _ _ true)).congr fun _ => by simp

theorem Built.select (g : Built h e V Q) (hj : V.index j) (r : Bool) :
    Built h e V fun i => Loop.select (Q i) (j i) r := by
  cases r with
  | false => exact g
  | true =>
    refine ⟨Visible.absent _ (hd := h.dim.known) (hs := h.dim.small) hj _ _ _,?_⟩
    intro i x
    exact ⟨LegBound.idle (a i).end_pos,LegBound.idle (a i).end_pos⟩

omit [(i : I) → DecidableEq (K i)] [Nonempty A] in
theorem Built.neighbor (g : Built h e V Q) (r : Built h e V R)
    (hb : Grid ((h.cell e).prod (h.cell e)) ((h.cell e).prod (h.cell e)) B)
    (ht : ∀ i,‖B i‖ ≤ exp (a i).localStep) :
    Cube V V (h.physical e) fun i => Loop.localTable (a i).levels (B i) (Q i) (R i) := by
  apply Cube.intro
  intro J D f v u x y he hv hu hx hy
  let Z := (h.lift he).cell e
  have hq := (g.lift he).computed.get hv
  have hr := (r.lift he).computed.get hu
  have hs (j : J) : 0 ≤ (a (f j)).endCost+(a (f j)).endCost+(a (f j)).localStep :=
    add_nonneg (add_nonneg (a _).end_pos (a _).end_pos) (a _).localStep_pos.le
  have hi := hq.2.2.bridge hr.2.1 (hb.lift he)
    (fun j => (g.legs (f j) (v j)).2) (fun j => (r.legs (f j) (u j)).1)
    (fun j => ht (f j)) hs (h.connectors.pull f)
  have hx' : (Z.prod (Z.prod Z)).index x := hx
  have hy' : (Z.prod (Z.prod Z)).index y := hy
  exact (hq.1.kronecker hi).get hx' hy'

def block {a : Plan} {K : Type} [Fintype K] [DecidableEq K] (B : Op (a.Register A × a.Register A))
    (Q R : a.Package A K) (j : K) : Loop.FlagTile K (a.Physical A) :=
  fun u v => Loop.localTable a.levels B (Loop.select Q j u) (Loop.select R j v)

theorem Built.table (g : Built h e V Q) (r : Built h e V R) (hj : V.index j)
    (hb : Grid ((h.cell e).prod (h.cell e)) ((h.cell e).prod (h.cell e)) B)
    (ht : ∀ i,‖B i‖ ≤ exp (a i).localStep) :
    Cube (active V) (active V) (h.physical e) fun i => Port.raw (block (B i) (Q i) (R i) (j i)) := by
  have hc (b c : Bool) := (g.select hj b).neighbor (r.select hj c) hb ht
  apply Cube.intro
  intro J D f v u x y he hv hu hx hy
  have hv' : (active (V.lift he)).index v := hv
  have hu' : (active (V.lift he)).index u := hu
  have hw (b c) := ((hc b c).lift he).get hv'.snd hu'.snd hx hy
  apply (Near.ite (flag_bit hv'.fst) (Near.ite (flag_bit hu'.fst) (hw true true) (hw true false))
    (Near.ite (flag_bit hu'.fst) (hw false true) (hw false false))).congr
  intro i
  simp only [Port.raw,block]
  cases (v i).1 <;> cases (u i).1 <;> rfl


end JointAreaLaws.Engine
