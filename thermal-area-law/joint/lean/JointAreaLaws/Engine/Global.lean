import JointAreaLaws.Engine.Probe

/-! From a common set of local packages to a circuit certificate on any open interval, with arbitrary admissible trial fields. -/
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
variable {V : Shape (zero P.hc) K} {ok : P.Rule K} {Q : P.Choices K}

def transitions (P : Pool C L A X B) (soft : Bool) (z : I → ℂ) (i : I)
    {m : ℕ} (x : Fin m → X i) := fun j => P.gate soft z i (x j) (x (finRotate m j))

def line (P : Pool C L A X B) (i : I) {m : ℕ} (x : Fin m → X i) :=
  Grouped (fun j => P.row i (x j)) (finRotate m) ((P.a i).link (P.b i))

def Sound (P : Pool C L A X B) (soft : Bool) (z : I → ℂ) (U : P.Atlas K) :=
  ∀ (i : I) (m : ℕ) (x : Fin m → X i),∀ h : P.line i x,
    (m:ℝ) ≤ exp (P.a i).prec →
    ∀ hv : Field.Legal (fun j => P.fields i (x j)),
    (P.a i).Certificate (finRotate m) (P.transitions soft z i x) (fun j => U i (x j))
      (Segment.Grouped.line h |>.energy soft hv) (z i)

theorem sound_direct {U : P.Atlas (fun i => (P.a i).Direct)}
    (hz : P.Range false z) (hu : ∀ i x,P.brief z i x (U i x)) : P.Sound false z U := by
  intro i m x h hm hv
  let R j := P.row i (x j)
  have hs : (∀ i,‖z i‖*P.b i ≤ (P.a i).base) ∧ ∀ i x,P.simple i x := hz.2.2
  choose T ht he using fun j => hu i (x j)
  have hh := Rates.Plan.weak (wire _ (P.ha i)) h (P.ha i) (hz.1 i) (by simpa using hm)
    (hs.1 i) T ht
  have eq : (fun j => U i (x j)) = Rates.Plan.weakData (a := P.a i) (wire _ (P.ha i)) R (z i) T :=
    funext he
  have eP : (fun j => P.fields i (x j)) = Rates.Plan.zeroFields (Fin m) (P.a i) A :=
    funext fun _ => hs.2 _ _
  have eg : P.transitions false z i x = (P.a i).buffers (Segment.Grouped.line h) false
      (fun j => P.fields i (x j)) (z i) := rfl
  rw [eq,eg]
  revert hv;rw [eP]
  intro _;exact hh

theorem sound_filtered {U : P.Atlas (fun i => (P.a i).Grid)}
    (hz : P.Range true z) (ht : ∀ i,(P.a i).Accept (r i) (z i))
    (hm : ∀ i,r i*P.b i ≤ (P.a i).u)
    (hu : ∀ i x,P.deep r z i x (U i x)) : P.Sound true z U := by
  intro i m x h hn hv
  choose T hT he using fun j => hu i (x j)
  have hb : 1 ≤ P.b i := hz.2.2 i
  have hs : Field.Bounded (fun j => P.fields i (x j)) (2*(P.a i).ball (P.b i)+1) :=
    fun _ => (P.legal _ _).small
  have hh := Rates.Plan.strong (wire _ (P.ha i)) h (P.ha i) (hz.1 i) (by simpa using hn)
    hb (ht i) (hm i) hv hs T hT
  have eq : (fun j => U i (x j)) = Rates.Plan.gridData (a := P.a i) (wire _ (P.ha i))
      (fun j => P.row i (x j)) (fun j => P.fields i (x j)) (z i) (r i) T := funext he
  rw [eq];exact hh

def Complete (P : Pool C L A X B) (soft : Bool) (z : I → ℂ) (ok : P.Rule K) :=
  ∀ U : P.Atlas K,(∀ i x,ok i x (U i x)) → P.Sound soft z U

theorem legal_fields (P : Pool C L A X B) (i : I) {m : ℕ} (x : Fin m → X i) :
    Field.Legal (fun j => P.fields i (x j)) := fun _ => (P.legal _ _).herm

end Pool


end JointAreaLaws.Engine
