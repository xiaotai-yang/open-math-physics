import JointAreaLaws.Output.Line
import JointAreaLaws.Fold.Total

/-! A common denominator and logarithm algorithm for the grouped line. The resulting binary block is small enough for additional local arithmetic. -/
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
open Numeric

structure Local (C : Context I) (T : Tape I) {Y : Type} [Format Y] (v : I → Y) : Prop where
  read : Reads T v
  size : Size C.r v

theorem Local.apply {Y Z : Type} [Format Y] [Format Z] {y : I → Y} {z : I → Z}
    (h : Local C T y) (ht : Supply C T)
    (hf : ∀ (J : Type) (D : Context J) (f : J → I),Extension C D f →
      Calc D (fun i => y (f i)) → Calc D (fun i => z (f i))) :
    Local C T z := by
  have he := hf _ (C.add y h.size) id (C.extendsBy y h.size) (C.read y h.size)
  exact ⟨ht.localize h.read (ht.size ▸ h.size) hf,he.size⟩

theorem Local.pair {Y Z : Type} [Format Y] [Format Z] {y : I → Y} {z : I → Z}
    (h : Local C T y) (g : Local C T z) : Local C T (fun i => (y i,z i)) :=
  ⟨h.read.pair g.read,h.size.prod g.size⟩

namespace Line
variable (h : Line T P soft V j x)

include h in
theorem reader : ∃ W,Fold.Reader P soft V W := by
  obtain ⟨hz,_,_,hQ,hc⟩ := h.start
  obtain ⟨U,W,hu,hw⟩ := hQ.queries h.available hz h.known
  exact ⟨W,⟨j,U,hc U hu,hw⟩⟩

abbrev Value (K : I → Type) := ∀ i,Numeric.Block (Boundary.Double (K i))

def Evaluated (h : Line T P soft V j x) (B : Value K) :=
  Local C T (fun i => Code.pack ((Engine.score V).e i) (B i)) ∧
    ∀ i,(P.a i).Denominator (h.E i).Z (B i)

theorem reference : ∃ B,h.Evaluated B := by
  obtain ⟨W,hw⟩ := h.reader
  let s i := Fold.mark (x i) ∅
  let B := Fold.closeAll (Fold.weight W) (Fold.cost P) s
  letI : ∀ i,Nonempty (K i) := fun i => ⟨j i⟩
  refine ⟨B,⟨hw.routine.final (x := s) h.context hw.caps h.size h.sites,
      hw.routine.size hw.caps h.size s⟩,?_⟩
  intro i
  have he := hw.final (i := i) (x i) (h.path i) (h.nonempty i) (h.bound i)
    (P.legal_fields i (x i))
  have hl := he.1.error (h.nonempty i)
  rw [Loop.upper_empty] at hl
  have ht : (B i).Small (4*(P.a i).size) := by
    obtain ⟨_,_,hs,hq⟩ := hw.witness
    exact ((Fold.forward_correct (Fold.weight W i) (Fold.cost P i) (List.ofFn (s i))).certify
      (h.nonempty i) (Fold.Reader.leaf i (x i) ∅ hq hs (h.path i) (h.bound i))).small
  exact Plan.denominator (h.E i).Z_pos ((Grouped.line (h.path i)).total_lower
    (P.legal_fields i (x i)) soft _) (h.uniform i) ht hl he.2

theorem logZ : ∃ z : I → ℚ,Local C T z ∧ ∀ i, |(z i:ℝ)-Real.log (h.E i).Z| ≤ (P.a i).delta := by
  obtain ⟨Z,hz,he⟩ := h.reference
  refine ⟨fun i => (Z i).log (P.a i).size,hz.apply h.context ?_,fun i => (he i).log⟩
  intro J D f hg hh
  have hq : Packed D (fun j => (Engine.score V).e (f j)) (fun j => Z (f j)) := hh
  exact hq.log ((Engine.score V).width.pull hg) (hg.lift P.sc.size.known) (hg.small P.sc.size.size)

end Line


end JointAreaLaws.Output
