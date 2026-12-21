import JointAreaLaws.Merge.Run
import JointAreaLaws.Rates.Division

/-! An interface for a calibrated grouped chain. The reference energy is the branch retaining all groups. The arrangement of the output wires is handled separately. -/
noncomputable section
namespace JointAreaLaws.Output
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Engine Segment Channel
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X K : I → Type} [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
    {C : Context I} {L : ℕ} {D : Context J} {f : J → I} {T : Tape I}
    {P : Pool C L A X B} {z y : I → ℂ} {soft : Bool} {m : I → ℕ}
    {x : ∀ i,Fin (m i) → X i} {V : Shape (Engine.zero P.hc) K} {j : ∀ i,K i}

def Can (P : Pool C L A X B) (soft : Bool) (V : Shape (Engine.zero P.hc) K) (z : I → ℂ) :=
  P.Range soft z ∧ ∃ (ok : P.Rule K) (Q : P.Choices K), P.Stocks V ok Q ∧ P.Complete soft z ok

theorem direct (hg : P.Readable) (hz : P.Range false z) : Can P false P.sc.direct z :=
  let ⟨Q,hQ⟩ := hg.direct hz
  ⟨hz,_,Q,hQ,fun _ => Pool.sound_direct hz⟩

theorem sampled (hg : P.Readable) (hz : P.Range true z) {r : I → ℝ}
    (hr : Acc (working P.hc) fun u => r u.1)
    (ht : ∀ i,(P.a i).Accept (r i) (z i)) (hm : ∀ i,r i*P.b i ≤ (P.a i).u) :
    Can P true P.sc.filtered z :=
  let ⟨Q,hQ⟩ := hg.filtered hz hr ht hm
  ⟨hz,_,Q,hQ,fun _ => Pool.sound_filtered hz ht hm⟩

def ensemble (P : Pool C L A X B) (soft : Bool) (i : I) {m : ℕ} (x : Fin m → X i)
    (h : P.line i x) :=
  (Grouped.line h).energy soft (P.legal_fields i x)

structure Line (T : Tape I) (P : Pool C L A X B) (soft : Bool)
    (V : Shape (Engine.zero P.hc) K) (j : ∀ i,K i) (x : ∀ i,Fin (m i) → X i) : Prop where
  context : Supply C T
  available : P.Readable
  known : V.index j
  cap : ∀ i,(P.a i).Fits (K i)
  start : Can P soft V (Fold.HalfTime I)
  sites : Reads T (fun i => List.ofFn (Fold.inputs (Fold.flag P) (fun i => Fold.mark (x i) ∅) i))
  size : Size C.r m
  nonempty : ∀ i,0 < m i
  bound : ∀ i,(m i:ℝ) ≤ exp (P.a i).prec
  path : ∀ i,P.line i (x i)
  uniform : ∀ i,let E := ensemble P soft i (x i) (path i)
                Process.total (P.a i).weight E univ ≤ (1+(P.a i).tolerance)*(E ∅).Z

namespace Line
variable (h : Line T P soft V j x)

def E (h : Line T P soft V j x) (i : I) := ensemble P soft i (x i) (h.path i) ∅

omit [(i : I) → DecidableEq (K i)] in
theorem base (i : I) : (h.E i).mat = (Grouped.line (h.path i)).base :=
  Field.Line.bare _ _ (P.legal_fields i (x i))

omit [(i : I) → DecidableEq (K i)] in
theorem total (i : I) :
    Process.total (P.a i).weight (ensemble P soft i (x i) (h.path i)) univ ≤ exp 1*(h.E i).Z :=
  (h.uniform i).trans (mul_le_mul_of_nonneg_right
    (by linarith [(P.a i).tolerance_small,add_one_le_exp (1:ℝ)]) (h.E i).Z_pos.le)

include h
omit [(i : I) → DecidableEq (K i)] in
theorem long : Linear T.r T.n m :=
  h.sites.length_bound.mono fun _ => List.length_ofFn.symm.le

omit [(i : I) → DecidableEq (K i)] in
theorem letters : Reads T (fun i => List.ofFn (Fold.inputs P.call.data x i)) := by
  have hm := (Fold.flag_size P).inputs (fun i => Fold.mark (x i) ∅)
  rw [h.context.size] at hm
  exact (h.sites.map hm (fun _ => Prod.fst) fun _ _ _ _ _ h _ => h.fst).congr
    fun i => by rw [List.map_ofFn];rfl

end Line


end JointAreaLaws.Output
