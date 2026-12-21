import JointAreaLaws.Output.Read

/-! A single collection of rational physical tiles for the grouped evolution. Each tile depends only on two adjacent records and the shared input. -/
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

namespace Line

def tile (P : Pool C L A X B) (x : ∀ i,Fin (m i) → X i) (W : P.Arrays K)
    (i : I) (t : Fin (m i)) :=
  Pool.asTile (W i (x i t) (x i (finRotate (m i) t)))

def material (P : Pool C L A X B) (x : ∀ i,Fin (m i) → X i) (W : P.Arrays K) (i : I) :=
  (P.a i).output (finRotate (m i)) (tile P x W i)

def name (P : Pool C L A X B) (V : Shape (Engine.zero P.hc) K) (W : P.Arrays K)
    (i : I) (x y : X i) := Code.table ((P.ordering V).e i) (W i x y)

def Give (P : Pool C L A X B) (V : Shape (Engine.zero P.hc) K) (W : P.Arrays K) :=
  ∀ (J : Type) (D : Context J) (f : J → I) (l r : ∀ j,X (f j)),
    Extension C D f → Calc D (fun i => P.call.data (f i) (l i)) →
      Calc D (fun i => P.call.data (f i) (r i)) →
      Calc D (fun i => name P V W (f i) (l i) (r i))

variable (h : Line T P soft V j x)

theorem physical (hz : Can P soft V z) :
    ∃ W : P.Arrays K, Give P V W ∧ ∀ i,Estimate (h.E i) (z i) (material P x W i) (P.a i).error := by
  obtain ⟨hw,_,_,hQ,hc⟩ := hz
  obtain ⟨R,W,ht,hH⟩ := hQ.output h.available hw h.known
  refine ⟨W,fun _ _ _ _ _ he hx hy => hH.eval he hx hy,?_⟩
  intro i
  have hp := hc R ht i _ (x i) (h.path i) (h.bound i) (P.legal_fields i (x i))
  exact hp.emitted (P.ha i) (hw.1 i).upper (by linarith [(hw.1 i).lower]) (h.total i) (j i)
    (tile P x W i) (fun k => hH.accurate i (x i k) (x i (finRotate (m i) k)))

theorem half :
    ∃ W : P.Arrays K, Give P V W ∧ ∀ i, CkgGap.matHsNorm
      (normed (h.E i) (material P x W i) - cp (h.E i).gibbs (1/2)) ≤ (P.a i).error := by
  obtain ⟨W,hw,he⟩ := h.physical h.start
  exact ⟨W,hw,fun _ => estimate_half (he _)⟩

theorem probe (hz : Can P soft V z) (ht : ∀ i,(z i).re = 1/4) :
    ∃ W : P.Arrays K, Give P V W ∧ ∀ i,∀ U,‖U‖ ≤ 1 →
      CkgGap.matHsNorm (normed (h.E i) (material P x W i * U * (material P x W i)ᴴ)
        - exactWord (h.E i) (z i) U) ≤ 3*(P.a i).error := by
  obtain ⟨W,hw,he⟩ := h.physical hz
  exact ⟨W,hw,fun i _ hu => estimate_probe (he i) (ht i) (P.a i).error_one hu⟩

end Line


end JointAreaLaws.Output
