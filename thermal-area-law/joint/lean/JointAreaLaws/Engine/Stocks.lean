import JointAreaLaws.Engine.Pool

/-! Choosing the local basis histories once for each admissible site record. Different requests reuse the same family of choices. -/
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

namespace Pool
variable (P : Pool C L A X B)

def singleMap (V : Shape (zero P.hc) K) := V.fresh.lift (P.call.enter P.hc)
def edgeMap (V : Shape (zero P.hc) K) := V.fresh.lift (P.call.line.enter P.hc)

abbrev Rule (K : I → Type) := ∀ i,X i → (P.a i).Package A (K i) → Prop
abbrev Atlas (K : I → Type) := ∀ i,X i → (P.a i).Package A (K i)
abbrev Choices (K : I → Type) :=
  ∀ j : Sigma X × ℕ,(P.a j.1.1).Package A (K j.1.1)

def brief (z : I → ℂ) : P.Rule (fun i => (P.a i).Direct) :=
  fun i x Q => Direct (P.ha i) (P.row i x) (z i) Q

def deep (r : I → ℝ) (z : I → ℂ) : P.Rule (fun i => (P.a i).Grid) :=
  fun i x Q => Interpolated (P.ha i) (P.row i x) (P.fields i x) (r i) (z i) Q

structure Stocks (V : Shape (zero P.hc) K) (ok : P.Rule K) (Q : P.Choices K) : Prop where
  built : Built P.each P.e (P.singleMap V) Q
  valid : ∀ j : Sigma X × ℕ,ok j.1.1 j.1.2 (Q j)

variable {P}

theorem Readable.direct (h : P.Readable) (hz : P.Range false z) :
    ∃ Q,P.Stocks P.sc.direct (P.brief z) Q := by
  have hs : (∀ i,‖z i‖*P.b i ≤ (P.a i).base) ∧ ∀ i x,P.simple i x := hz.2.2
  obtain ⟨Q,hb,hq⟩ := h.rows.direct (b := fun j : Sigma X × ℕ => P.b j.1.1)
    (fun j => P.ha j.1.1) (fun j => (P.legal j.1.1 j.1.2).valid)
    (hz.2.1.lift (P.call.enter P.hc)) (fun j => hs.1 j.1.1)
  exact ⟨Q,hb,hq⟩

theorem Readable.filtered (h : P.Readable) (hz : P.Range true z)
    (hr : Acc (working P.hc) fun j => r j.1)
    (ht : ∀ i,(P.a i).Accept (r i) (z i)) (hm : ∀ i,r i*P.b i ≤ (P.a i).u) :
    ∃ Q,P.Stocks P.sc.filtered (P.deep r z) Q := by
  obtain ⟨Q,hb,hq⟩ := h.rows.filtered (b := fun j : Sigma X × ℕ => P.b j.1.1) (fun j => P.ha j.1.1)
    h.fields (fun j => P.legal j.1.1 j.1.2) (fun j => hz.2.2 j.1.1)
    (hz.2.1.lift (P.call.enter P.hc)) (hr.lift (P.call.enter P.hc))
    (fun j => ht j.1.1) (fun j => hm j.1.1)
  exact ⟨Q,hb,hq⟩

variable {V : Shape (zero P.hc) K} {ok : P.Rule K} {Q : P.Choices K} {j : ∀ i,K i}

def edgeTable (P : Pool C L A X B) (soft : Bool) (z : I → ℂ) (j : ∀ i,K i) (Q : P.Atlas K)
    (i : I) (x y : X i) :=
  Engine.block (P.gate soft z i x y) (Q i x) (Q i y) (j i)

def atPrecision (Q : P.Choices K) (p : ℕ) : P.Atlas K :=
  fun i x => Q (⟨i,x⟩,p)

def full (Q : P.Choices K) (soft : Bool) (z : I → ℂ) (j : ∀ i,K i) (x : Edge X × ℕ) :=
  P.edgeTable soft z j (atPrecision Q x.2) x.1.1 x.1.2.1.1 x.1.2.1.2

theorem Stocks.table (h : P.Stocks V ok Q) (hg : P.Readable) (hz : P.Range soft z)
    (hj : V.index j) :
    Cube (active (P.edgeMap V)) (active (P.edgeMap V)) (P.edges.physical P.e)
      fun x => Port.raw (full Q soft z j x) := by
  have ha : Built P.edges P.e (P.edgeMap V) (fun x => Q (inlet x)) :=
    h.built.lift (P.call.fromLeft P.hc)
  have hb : Built P.edges P.e (P.edgeMap V) (fun x => Q (outlet x)) :=
    h.built.lift (P.call.fromRight P.hc)
  have hv : (P.edgeMap V).index (fun x => j x.1.1) :=
    ((zero P.hc).ext.trans (P.call.line.enter P.hc)).lift hj
  exact ha.table hb hv (hg.gates hz) fun _ => hz.bound _ _ _

end Pool


end JointAreaLaws.Engine
