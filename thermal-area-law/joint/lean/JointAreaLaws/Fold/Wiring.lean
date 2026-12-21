import JointAreaLaws.Fold.Forward

/-! Instantiating the cached scans with the actual signed-integer pressure matrices and the four-layer transfer matrices. -/
noncomputable section
namespace JointAreaLaws.Fold
open Bits Code Finset Gibbs Matrix Real Numeric
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Engine
open Segment Channel
variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X K : I → Type} [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
    {C : Context I} {L : ℕ} {D : Context J} {f : J → I}
    {P : Pool C L A X B} {z : I → ℂ} {soft : Bool} {r : I → ℝ}

abbrev Marked (X : Type) := X × Bool

def flag (P : Pool C L A X B) (i : I) (x : Marked (X i)) := (P.call.data i x.1,x.2)

def cost (P : Pool C L A X B) (i : I) := 4*(P.a i).size

def weight (W : Pool.Weights X K) (i : I) (x y : Marked (X i)) := W i x.1 y.1 x.2

variable {V : Shadow.Shape (Engine.zero P.hc) K} {j : ∀ i,K i} {U R : P.Atlas K}
    {W : Pool.Weights X K} {z' : I → ℂ} {F : Pool.Traces X K}
    {Y Z Y' Z' : P.Probes}

theorem flag_size (P : Pool C L A X B) : Short C.r (flag P) :=
  (P.call.size.reindex (fun j : Σ i,Marked (X i) => ⟨j.1,j.2.1⟩)).prod (Size.bool _ _)

theorem price (h : P.Queries soft z V j U W) :
    Routine C (flag P) (Engine.score V).e (cost P) (weight W) := by
  refine ⟨(Engine.score V).width,(P.sc.size.scale 4).known,?_⟩
  intro J D f x y he hx hy
  exact h.eval he (x := fun i => (x i).1) (y := fun i => (y i).1) hx.fst hy.fst hx.snd

theorem price_cap (h : P.Queries soft z V j U W) :
    Caps C.r (flag P) (cost P) (weight W) :=
  (price h).caps (flag_size P) (P.sc.size.scale 4).small

theorem trace (h : P.Products soft z z' V j U R Y Z Y' Z' F) :
    Routine C P.call.data (Pool.four V).e (cost P) F := by
  refine ⟨(Pool.four V).width,(P.sc.size.scale 4).known,?_⟩
  intro J D f x y he hx hy
  have ha := (P.call.prod P.call).extend he (x := fun i => (x i,y i)) (hx.pair hy)
  have ht := h.evaluate
  unfold Packed at ht ⊢
  exact ha.lift ht

theorem trace_cap (h : P.Products soft z z' V j U R Y Z Y' Z' F) :
    Caps C.r P.call.data (cost P) F :=
  (trace h).caps P.call.size (P.sc.size.scale 4).small


end JointAreaLaws.Fold
