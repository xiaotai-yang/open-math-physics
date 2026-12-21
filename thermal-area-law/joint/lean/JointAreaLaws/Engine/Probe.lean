import JointAreaLaws.Engine.Tensors

/-! A single edge of the four-layer network. Each term in a probe expansion can supply a different physical matrix at every insertion. -/
noncomputable section
namespace JointAreaLaws.Engine
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Segment Channel
variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X K : I → Type} [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
    {C : Context I} {L : ℕ} {D : Context J} {f : J → I}
    {P : Pool C L A X B} {z : I → ℂ} {soft : Bool} {r : I → ℝ}
open Numeric
namespace Pool
variable {V : Shape (zero P.hc) K} {ok : P.Rule K} {Q : P.Choices K} {j : ∀ i,K i}

abbrev Probes (P : Pool C L A X B) := ∀ i,X i → X i → Op ((P.a i).Physical A)
abbrev Half (K : Type) := Port.Operator.Double (Virtual K)
abbrev Four (K : Type) := Half K × Half K

def OnEdge (P : Pool C L A X B) (Y : P.Probes) :=
  Grid (P.edges.physical P.e) (P.edges.physical P.e)
    (fun x => Y x.1.1 x.1.2.1.1 x.1.2.1.2)

theorem empty (P : Pool C L A X B) : P.OnEdge (fun _ _ _ => 1) := Grid.one _

def localOp {K X : Type} (T : Loop.FlagTile K X) (j : K) : Port.Operator Unit (Virtual K) X :=
  ⟨Port.exclude,fun _ => Port.raw T,(true,j)⟩

def combine {K X : Type} [Fintype X] [DecidableEq X]
    (U V : Loop.FlagTile K X) (j : K) (M N R S : Op X) : Op (Four K) :=
  let H := ((localOp U j).side (fun _ => M) (fun _ => N)).pair
    ((localOp V j).side (fun _ => R) (fun _ => S))
  Loop.transfer (Port.gate H.weights H.terms ())

variable {z' : I → ℂ} {R : P.Choices K} {ok' : P.Rule K}
    {Y Z Y' Z' : P.Probes}

theorem Stocks.four (h : P.Stocks V ok Q) (g : P.Stocks V ok' R) (hg : P.Readable)
    (hz : P.Range soft z) (hz' : P.Range soft z') (hj : V.index j)
    (hy : P.OnEdge Y) (hu : P.OnEdge Z) (hy' : P.OnEdge Y') (hu' : P.OnEdge Z') :
    let U := layers (active (P.edgeMap V)) (active (P.edgeMap V))
    Grid U U fun x => combine (full Q soft z j x) (full R soft z' j x) (j x.1.1)
      (Y x.1.1 x.1.2.1.1 x.1.2.1.2) (Z x.1.1 x.1.2.1.1 x.1.2.1.2)
      (Y' x.1.1 x.1.2.1.1 x.1.2.1.2) (Z' x.1.1 x.1.2.1.1 x.1.2.1.2) := by
  let S := P.edges.physical P.e
  let T := active (P.edgeMap V)
  let m (_ : Edge X × ℕ) := ()
  let op (Q : P.Choices K) (z : I → ℂ) (x : Edge X × ℕ) :=
    localOp (full Q soft z j x) (j x.1.1)
  have hf : Located T S m (op Q z) :=
    ⟨fromTile (T := full Q soft z j) (U := P.edgeMap V) (h.table hg hz hj)⟩
  have hq : Located T S m (op R z') :=
    ⟨fromTile (T := full R soft z' j) (U := P.edgeMap V) (g.table hg hz' hj)⟩
  let t (Y : P.Probes) (x : Edge X × ℕ) (_ : Unit) := Y x.1.1 x.1.2.1.1 x.1.2.1.2
  exact hf.four (B := t Y) (C := t Z) (E := t Y') (F := t Z') hq hy hu hy' hu'

abbrev Traces (X K : I → Type) := ∀ i,X i → X i → Numeric.Block (Four (K i))

def rawFour (P : Pool C L A X B) (soft : Bool) (z z' : I → ℂ)
    (j : ∀ i,K i) (U W : P.Atlas K) (Y Z Y' Z' : P.Probes) (i : I) (x y : X i) :=
  combine (P.edgeTable soft z j U i x y) (P.edgeTable soft z' j W i x y) (j i)
    (Y i x y) (Z i x y) (Y' i x y) (Z' i x y)

def four {G : Shadow.Gauge I} (V : Shape G K) := layers (active V) (active V)

structure Products (P : Pool C L A X B) (soft : Bool) (z z' : I → ℂ)
    (V : Shape (zero P.hc) K) (j : ∀ i,K i) (U W : P.Atlas K)
    (Y Z Y' Z' : P.Probes) (F : Traces X K) : Prop where
  accurate : ∀ i x y,approx (P.a i).size (P.rawFour soft z z' j U W Y Z Y' Z' i x y) (F i x y)
  evaluate : Packed (P.call.prod P.call).ctx (fun u => (four V).e u.1)
    (fun u => F u.1 u.2.1 u.2.2)

theorem Stocks.products (h : P.Stocks V ok Q) (g : P.Stocks V ok' R) (hg : P.Readable)
    (hz : P.Range soft z) (hz' : P.Range soft z') (hj : V.index j)
    (hy : P.OnEdge Y) (hu : P.OnEdge Z) (hy' : P.OnEdge Y') (hu' : P.OnEdge Z') :
    ∃ (U W : P.Atlas K) (F : Traces X K),
      (∀ i x,ok i x (U i x)) ∧ (∀ i x,ok' i x (W i x)) ∧
        P.Products soft z z' V j U W Y Z Y' Z' F := by
  have hv := h.four g hg hz hz' hj hy hu hy' hu'
  obtain ⟨M,hM,k,hk⟩ := round_matrix hv (P.edges.size.scale 3)
  let U (x : Edge X) := (x,(C.r x.1+2)^k)
  let W : Traces X K := fun i x y => M (U ⟨i,(x,y),false⟩)
  let P₀ := P.call.prod P.call
  let t (x : Σ i,X i × X i) : Edge X := ⟨x.1,x.2,false⟩
  have he : Extension P.call.line.ctx P₀.ctx t :=
    P.call.line.extend P₀.outer (x := fun x => (x.2,false))
      (P₀.arg.pair (Calc.const _ false))
  have ht := hM.extend ((onDemand (P.call.line.budget P.hc) k).trans he)
  let v (Q : P.Choices K) : P.Atlas K := fun i x => Q (⟨i,x⟩,(C.r i+2)^k)
  refine ⟨v Q,v R,W,fun i x => h.valid (⟨i,x⟩,(C.r i+2)^k),fun i x => g.valid (⟨i,x⟩,(C.r i+2)^k),?_,ht⟩
  intro i x y
  exact hk (U ⟨i,(x,y),false⟩) le_rfl

end Pool


end JointAreaLaws.Engine
