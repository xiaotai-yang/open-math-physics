import JointAreaLaws.Engine.Call

/-! A family of local rows and admissible fields. The domain is indexed by a physical instance and may contain every allowed trial of the coordinate search. -/
noncomputable section
namespace JointAreaLaws.Engine
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Segment
variable {I A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Format B] {X : I → Type} {C : Context I} {L : ℕ}

abbrev Edge (X : I → Type) := Σ i,(X i × X i) × Bool

structure Pool (C : Context I) (L : ℕ) (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (X : I → Type) (B : Type) [Format B] where
  e : Code.Order A
  hc : Calc C C.r
  a : I → Plan
  sc : Scale (zero hc) L a
  ha : ∀ i,Plan.Alphabet A (a i)
  b : I → ℝ
  call : Arguments C X B
  row : ∀ i,X i → Row A ((a i).Inner A)
  fields : ∀ i,X i → (a i).Pair A
  legal : ∀ i x,Admissible (a i) (b i) (row i x) (fields i x)

namespace Pool
variable (P : Pool C L A X B)

def station := working (P.call.budget P.hc)
def junction := working (P.call.line.budget P.hc)

theorem base : Scale (working P.hc) L (fun j => P.a j.1) :=
  ⟨fun _ => P.sc.fixed _,(zero P.hc).ext.lift P.sc.input,
    (zero P.hc).ext.lift P.sc.width,P.sc.space.reindex Prod.fst⟩

theorem each : Scale P.station L (fun j => P.a j.1.1) :=
  P.base.lift (P.call.enter P.hc)
theorem edges : Scale P.junction L (fun j => P.a j.1.1) :=
  P.base.lift (P.call.line.enter P.hc)

def single (j : Sigma X × ℕ) := P.row j.1.1 j.1.2
def field (j : Sigma X × ℕ) := P.fields j.1.1 j.1.2

structure Readable : Prop where
  rows : Presented P.each P.e P.single
  fields : Fields (P.each.cell P.e) (P.each.cell P.e) P.field

def simple (i : I) (x : X i) := P.fields i x = Field.Pair.zero _ _

def Range (soft : Bool) (z : I → ℂ) :=
  (∀ i,(P.a i).Window (P.b i) (z i)) ∧ Near (working P.hc) (fun j => z j.1) ∧
  (if soft then ∀ i,1 ≤ P.b i else (∀ i,‖z i‖*P.b i ≤ (P.a i).base) ∧ ∀ i x,P.simple i x)

def inlet (x : Edge X × ℕ) : Sigma X × ℕ := (⟨x.1.1,x.1.2.1.1⟩,x.2)
def outlet (x : Edge X × ℕ) : Sigma X × ℕ := (⟨x.1.1,x.1.2.1.2⟩,x.2)

def gate (soft : Bool) (z : I → ℂ) (i : I) (x y : X i) :=
  buffered (P.row i x) (P.row i y) (P.fields i x) (P.fields i y) soft (z i)

variable {P} {z : I → ℂ} {soft : Bool}

theorem Range.bound (hz : P.Range soft z) (i : I) (x y : X i) :
    ‖P.gate soft z i x y‖ ≤ exp (P.a i).localStep := by
  apply gate_bound (P.legal _ _) (P.legal _ _) (P.ha _) (hz.1 i)
  cases soft
  · have hs : (∀ i,‖z i‖*P.b i ≤ (P.a i).base) ∧ ∀ i x,P.simple i x := hz.2.2
    exact Or.inr ⟨rfl,hs.2 i x,hs.2 i y⟩
  exact Or.inl (hz.2.2 i)

theorem Readable.gates (h : P.Readable) (hz : P.Range soft z) :
    let Z := (P.edges.cell P.e).prod (P.edges.cell P.e)
    Grid Z Z fun j => P.gate soft z j.1.1 j.1.2.1.1 j.1.2.1.2 := by
  intro Z
  have hl : Extension P.station.C P.junction.C inlet := P.call.fromLeft P.hc
  have hr : Extension P.station.C P.junction.C outlet := P.call.fromRight P.hc
  have ha : Presented P.edges P.e (fun j => P.single (inlet j)) := h.rows.lift hl
  have hb : Presented P.edges P.e (fun j => P.single (outlet j)) := h.rows.lift hr
  have hu : Fields (P.edges.cell P.e) (P.edges.cell P.e) (fun j => P.field (inlet j)) :=
    h.fields.lift hl
  have hv : Fields (P.edges.cell P.e) (P.edges.cell P.e) (fun j => P.field (outlet j)) :=
    h.fields.lift hr
  exact ha.gate hb hu hv (b := fun j => P.b j.1.1) (fun _ => P.legal _ _) soft
    (hz.2.1.lift (P.call.line.enter P.hc))

end Pool


end JointAreaLaws.Engine
