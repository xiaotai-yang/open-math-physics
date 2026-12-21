import JointAreaLaws.Engine.Neighbor

/-! Reading both the physical tensor and the conditional weight matrix from a two-group table, including the marked and unmarked cases. -/
noncomputable section
namespace JointAreaLaws.Engine
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I : Type} {G : Shadow.Gauge I} {X J : I → Type} [∀ i,Fintype (X i)]
    [∀ i,Fintype (J i)] {S : Shape G X} {V : Shape G J} {w : I → ℝ}
    {T : ∀ i,Loop.FlagTile (J i) (X i)} {m : I → Bool}

def force (w : ℝ) (m a : Bool) : ℝ := if a then w^2 else if m then 0 else 1

def marked {X J : Type} [Fintype X] (w : ℝ) (m : Bool) (T : Loop.FlagTile J X) :
    Op (Boundary.Double J) :=
  Matrix.of fun a b => (force w m a.1:ℂ) * Loop.pair (T a.1 b.1) (T a.1 b.1) a.2 b.2

theorem mark_eq {I J X : Type} [Fintype X] [Fintype J] [Fintype I] [DecidableEq I]
    (w : ℝ) (s : Finset I) (i : I) (T : Loop.FlagTile J X) :
    marked w (decide (i ∈ s)) T = Loop.square w s i T := by
  ext a b
  simp only [marked,Loop.square,force,Loop.strength,Matrix.of_apply,decide_eq_true_eq]

theorem force_acc {a : I → Bool} (hw : Acc G w) (hm : Calc G.C m) (ha : Calc G.C a) :
    Acc G fun i => force (w i) (m i) (a i) :=
  Acc.ite ha (hw.pow 2) (Acc.ite hm (Acc.zero _) (Acc.one _))

theorem score_table (h : Cube (active V) (active V) S fun i => Port.raw (T i))
    (hw : Acc G w) (hm : Calc G.C m) :
    Grid (score V) (score V) fun i => marked (w i) (m i) (T i) := by
  apply Grid.intro
  intro K D f a b he ha hb
  let W := V.lift he
  have ha' : (score W).index a := ha
  have hb' : (score W).index b := hb
  have hu : Cube (active W) (active W) (S.lift he) (fun i => Port.raw (T (f i))) := h.lift he
  have hx := hu.grid (ha'.fst.pair ha'.snd.fst) (hb'.fst.pair hb'.snd.fst)
  have hy := hu.grid (ha'.fst.pair ha'.snd.snd) (hb'.fst.pair hb'.snd.snd)
  have ht := force_acc (hw.lift he) (he.lift hm) (flag_bit ha'.fst)
  exact (Near.ofReal ht).mul (hx.adjoint.mul hy).trace

def activePart {X J : Type} (T : Loop.FlagTile J X) : Loop.Tile (Bool × J) X :=
  fun a b => (if a.1 then (0:ℂ) else 1) • Port.raw T a b

theorem physical_table (h : Cube (active V) (active V) S fun i => Port.raw (T i)) :
    Cube (active V) (active V) S fun i => activePart (T i) := by
  apply Cube.intro
  intro K D f a b x y he ha hb hx hy
  have ha' : (active (V.lift he)).index a := ha
  have hz := Near.ite (flag_bit ha'.fst) (Near.zero (G.lift he)) (Near.one _)
  exact hz.mul ((h.lift he).get ha hb hx hy)


end JointAreaLaws.Engine
