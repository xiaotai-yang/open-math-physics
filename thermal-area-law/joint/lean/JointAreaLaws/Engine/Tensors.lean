import JointAreaLaws.Engine.Query

/-! Rational tables for the physical output, with a locally computable order for every physical and virtual index. -/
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
abbrev Virtual (K : Type) := Bool × K
abbrev Entries (a : Plan) (A K : Type) :=
  (Virtual K × Virtual K) × a.Physical A × a.Physical A
abbrev Arrays (P : Pool C L A X B) (K : I → Type) :=
  ∀ i,X i → X i → Entries (P.a i) A (K i) → Gaussian

def ordering (P : Pool C L A X B) (V : Shape (zero P.hc) K) :=
  (active V).cube (active V) (P.sc.physical P.e)

def asTile {a : Plan} {R : Type} (F : Entries a A R → Gaussian) : Loop.Tile (Virtual R) (a.Physical A) :=
  fun j k => Matrix.of fun x y => value (F ((j,k),x,y))

structure Tensors (P : Pool C L A X B) (soft : Bool) (z : I → ℂ) (V : Shape (zero P.hc) K)
    (j : ∀ i,K i) (R : P.Atlas K) (W : P.Arrays K) : Prop where
  accurate : ∀ i x y a b s t,
    ‖asTile (W i x y) a b s t - activePart (P.edgeTable soft z j R i x y) a b s t‖ ≤
      4/2^(3*(P.a i).size)
  output : Calc (P.call.prod P.call).ctx
    (fun u => Code.table ((P.ordering V).e u.1) (W u.1 u.2.1 u.2.2))

theorem Tensors.eval {R : P.Atlas K} {W : P.Arrays K} (h : P.Tensors soft z V j R W)
    (he : Extension C D f) {x y : ∀ i,X (f i)}
    (hx : Calc D (fun i => P.call.data (f i) (x i)))
    (hy : Calc D (fun i => P.call.data (f i) (y i))) :
    Calc D (fun i => Code.table ((P.ordering V).e (f i)) (W (f i) (x i) (y i))) := by
  have ha := (P.call.prod P.call).extend he (x := fun i => (x i,y i)) (hx.pair hy)
  have ht := ha.lift h.output
  exact ht

theorem Stocks.tensors (h : P.Stocks V ok Q) (hg : P.Readable) (hz : P.Range soft z)
    (hj : V.index j) :
    ∃ k : ℕ,∀ l,k ≤ l →
      ∃ W : P.Arrays K,
        P.Tensors soft z V j (fun i x => Q (⟨i,x⟩,(C.r i+2)^l)) W := by
  let Z := (active (P.edgeMap V)).cube (active (P.edgeMap V)) (P.edges.physical P.e)
  let F (x : Edge X × ℕ) := vector (activePart (full Q soft z j x))
  have ht : Values Z F :=
    physical_table (T := full Q soft z j) (V := P.edgeMap V) (S := P.edges.physical P.e)
      (h.table hg hz hj)
  obtain ⟨v,hv,k,hk⟩ := round_array ht (P.edges.size.scale 3)
  let Y (x : Edge X × ℕ) t := Shadow.read (3*(P.a x.1.1).size) (v x t)
  have hy : Calc P.junction.C (fun x => Code.table (Z.e x) (Y x)) :=
    Z.write (F := Y) (calc_read (Z.keep.lift (P.edges.size.scale 3).known)
      (Z.keep.small (P.edges.size.scale 3).size) (Z.read hv))
  let W₀ := P.call.prod P.call
  let g (x : Σ i,X i × X i) : Edge X := ⟨x.1,x.2,false⟩
  have he : Extension P.call.line.ctx W₀.ctx g :=
    P.call.line.extend W₀.outer (x := fun x => (x.2,false))
      (W₀.arg.pair (Calc.const _ false))
  refine ⟨k,?_⟩
  intro l hl
  let U (x : Edge X) := (x,(C.r x.1+2)^l)
  let W : P.Arrays K := fun i x y => Y (U ⟨i,(x,y),false⟩)
  have hu := ((onDemand (P.call.line.budget P.hc) l).trans he).lift hy
  refine ⟨W,?_,hu⟩
  intro i x y a b s t
  let q : Edge X := ⟨i,(x,y),false⟩
  have hd : P.junction.high k (U q) := (P.junction.le hl _).trans le_rfl
  exact hk (U q) hd ((a,b),s,t)

theorem Stocks.output (h : P.Stocks V ok Q) (hg : P.Readable) (hz : P.Range soft z)
    (hj : V.index j) :
    ∃ (R : P.Atlas K) (W : P.Arrays K),
      (∀ i x,ok i x (R i x)) ∧ P.Tensors soft z V j R W := by
  obtain ⟨k,hk⟩ := h.tensors hg hz hj
  obtain ⟨W,hW⟩ := hk k le_rfl
  exact ⟨_,W,fun i x => h.valid (⟨i,x⟩,(C.r i+2)^k),hW⟩
end Pool


end JointAreaLaws.Engine
