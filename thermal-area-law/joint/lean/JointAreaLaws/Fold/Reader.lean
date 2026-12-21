import JointAreaLaws.Fold.Wiring
import JointAreaLaws.Engine.Global

/-! Correctness of a marked or unmarked pressure query on arbitrary stored intervals, including a possibly different field for the requested position. -/
noncomputable section
namespace JointAreaLaws.Fold
open Bits Code Finset Gibbs Matrix Real Numeric
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Engine Rates
open Segment Channel
variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X K : I → Type} [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
    {C : Context I} {L : ℕ} {D : Context J} {f : J → I}
    {P : Pool C L A X B} {z : I → ℂ} {soft : Bool} {r : I → ℝ}

def mark {m : ℕ} {X : Type} (x : Fin m → X) (s : Finset (Fin m)) (i : Fin m) : Marked X :=
  (x i,decide (i ∈ s))

abbrev HalfTime (I : Type) := fun _ : I => (1/2:ℂ)

structure Reader (P : Pool C L A X B) (soft : Bool) (V : Shadow.Shape (Engine.zero P.hc) K)
    (W : Pool.Weights X K) : Prop where
  witness : ∃ (j : ∀ i,K i) (Q : P.Atlas K),
    P.Sound soft (HalfTime I) Q ∧ P.Queries soft (HalfTime I) V j Q W

namespace Reader
variable {V : Shadow.Shape (Engine.zero P.hc) K} {W : Pool.Weights X K} {m : ℕ}

theorem routine (h : Reader P soft V W) :
    Routine C (Fold.flag P) (Engine.score V).e (cost P) (weight W) :=
  let ⟨_,_,_,hq⟩ := h.witness;price hq
theorem caps (h : Reader P soft V W) :
    Caps C.r (Fold.flag P) (cost P) (weight W) :=
  let ⟨_,_,_,hq⟩ := h.witness;price_cap hq

theorem leaf {U : P.Atlas K} {j : ∀ i,K i}
    (i : I) (x : Fin m → X i) (s : Finset (Fin m))
    (hq : P.Queries soft (HalfTime I) V j U W)
    (hs : P.Sound soft (HalfTime I) U)
    (hg : P.line i x) (hn : (m:ℝ) ≤ exp (P.a i).prec) (v : Fin m) :
    Leaf (cost P i) (cost P i)
      ((P.a i).inputs (P.transitions soft (HalfTime I) i x) (fun k => U i (x k)) (j i) s v)
      (weight W i (mark x s v) (mark x s (finRotate m v))) := by
  have hc := hs i m x hg hn (P.legal_fields i x)
  obtain ⟨D,hD,he⟩ := hq.accurate i (x v) (x (finRotate m v)) (decide (v ∈ s))
  change Leaf _ _ _ (W i (x v) (x (finRotate m v)) (decide (v ∈ s)))
  rw [hD] at he ⊢
  apply hc.leaf (P.ha i) (j i) s v D
  unfold Pool.scoreAt at he
  rw [mark_eq] at he
  exact he

theorem query (h : Reader P soft V W) {i : I} (x : Fin m → X i) (s : Finset (Fin m))
    (hg : P.line i x) (hm : 0 < m) (hn : (m:ℝ) ≤ exp (P.a i).prec)
    (hv : Field.Legal (fun j => P.fields i (x j))) {u : Summary (Marked (X i)) (Boundary.Double (K i))}
    (hu : correct (weight W i) (cost P i) (List.ofFn (mark x s)) u) :
    (P.a i).Query ((Grouped.line hg).energy soft hv) s
      ((product (weight W i) (cost P i) u).log (P.a i).size) := by
  obtain ⟨j,Q,hs,hq⟩ := h.witness
  exact ⟨K i,inferInstance,inferInstance,_,_,j i,_,hs i m x hg hn hv,
    hu.certify hm (leaf i x s hq hs hg hn),rfl⟩

theorem final (h : Reader P soft V W) {i : I} (x : Fin m → X i)
    (hg : P.line i x) (hm : 0 < m) (hn : (m:ℝ) ≤ exp (P.a i).prec)
    (hv : Field.Legal (fun j => P.fields i (x j))) :
    let Q := product (weight W i) (cost P i)
      (forward (weight W i) (cost P i) (List.ofFn (mark x ∅)))
    (P.a i).Query ((Grouped.line hg).energy soft hv) ∅ (Q.log (P.a i).size) ∧
    |(Matrix.trace Q.value).re - Process.total (P.a i).weight
       ((Grouped.line hg).energy soft hv) univ| ≤
       (P.a i).error*Process.total (P.a i).weight ((Grouped.line hg).energy soft hv) univ := by
  intro Q
  have hu := forward_correct (weight W i) (cost P i) (List.ofFn (mark x ∅))
  refine ⟨h.query x ∅ hg hm hn hv hu,?_⟩
  obtain ⟨j,R,hs,hq⟩ := h.witness
  have he := (hs i m x hg hn hv).relative hm (by norm_num [HalfTime])
    (j := j i) (s := ∅) (hu.certify hm (leaf i x ∅ hq hs hg hn))
  rw [Loop.upper_empty] at he;exact he

end Reader


end JointAreaLaws.Fold
