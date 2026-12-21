import JointAreaLaws.Engine.Stocks

/-! Extracting one finite algorithm for every pair of admissible neighboring site records and either value of the marker bit. -/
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

abbrev Weights (X K : I → Type) := ∀ i,X i → X i → Bool → Numeric.Block (Boundary.Double (K i))

def approx {X : Type} (n : ℕ) (M : Op X) (P : Numeric.Block X) :=
  ∃ D : Matrix X X Digit, P = Fixed D (3*n) ∧ ∀ x y,‖(P.value-M) x y‖ ≤ 4/2^(3*n)

def scoreAt (P : Pool C L A X B) (soft : Bool) (z : I → ℂ) (j : ∀ i,K i) (R : P.Atlas K)
    (i : I) (x y : X i) (m : Bool) :=
  marked (P.a i).weight m (P.edgeTable soft z j R i x y)

structure Queries (P : Pool C L A X B) (soft : Bool) (z : I → ℂ) (V : Shape (zero P.hc) K)
    (j : ∀ i,K i) (R : P.Atlas K) (W : Weights X K) : Prop where
  accurate : ∀ i x y m,approx (P.a i).size (P.scoreAt soft z j R i x y m) (W i x y m)
  evaluate : Packed P.call.line.ctx (fun u => (score V).e u.1)
    (fun u => W u.1 u.2.1.1 u.2.1.2 u.2.2)

theorem Queries.eval {R : P.Atlas K} {W : Weights X K} (h : P.Queries soft z V j R W)
    (he : Extension C D f) {x y : ∀ i,X (f i)} {m : J → Bool}
    (hx : Calc D (fun i => P.call.data (f i) (x i)))
    (hy : Calc D (fun i => P.call.data (f i) (y i))) (hm : Calc D m) :
    Packed D (fun i => (score V).e (f i)) (fun i => W (f i) (x i) (y i) (m i)) :=
  by
    let u (i : J) : Edge X := ⟨f i,(x i,y i),m i⟩
    have ha : Extension P.call.line.ctx D u :=
      P.call.line.extend he (x := fun i => ((x i,y i),m i)) ((hx.pair hy).pair hm)
    have ht := h.evaluate
    unfold Packed at ht ⊢
    have hu := ha.lift ht
    exact hu

theorem Stocks.matrices (h : P.Stocks V ok Q) (hg : P.Readable) (hz : P.Range soft z)
    (hj : V.index j) :
    ∃ k : ℕ,∀ l,k ≤ l →
      ∃ W : Weights X K,
        P.Queries soft z V j (fun i x => Q (⟨i,x⟩,(C.r i+2)^l)) W := by
  have ht := h.table hg hz hj
  have hw : Calc P.junction.C (fun x => x.1.2.2) :=
    (zero (P.call.line.budget P.hc)).ext.lift P.call.line.arg.snd
  have hv := score_table (T := full Q soft z j) (V := P.edgeMap V) (S := P.edges.physical P.e)
    ht P.edges.weight hw
  obtain ⟨M,hM,k,hk⟩ := round_matrix hv (P.edges.size.scale 3)
  refine ⟨k,?_⟩
  intro l hl
  let U (x : Edge X) := (x,(C.r x.1+2)^l)
  let W : Weights X K := fun i x y m => M (U ⟨i,(x,y),m⟩)
  refine ⟨W,?_,hM.extend (onDemand (P.call.line.budget P.hc) l)⟩
  intro i x y m
  let q : Edge X := ⟨i,(x,y),m⟩
  have he : P.junction.high k (U q) := (P.junction.le hl _).trans le_rfl
  exact hk (U q) he

theorem Stocks.queries (h : P.Stocks V ok Q) (hg : P.Readable) (hz : P.Range soft z)
    (hj : V.index j) :
    ∃ (R : P.Atlas K) (W : Weights X K),
      (∀ i x,ok i x (R i x)) ∧ P.Queries soft z V j R W := by
  obtain ⟨k,hk⟩ := h.matrices hg hz hj
  obtain ⟨W,hW⟩ := hk k le_rfl
  exact ⟨_,W,fun i x => h.valid (⟨i,x⟩,(C.r i+2)^k),hW⟩

end Pool


end JointAreaLaws.Engine
