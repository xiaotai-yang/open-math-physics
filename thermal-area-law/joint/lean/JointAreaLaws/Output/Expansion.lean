import JointAreaLaws.Output.Combine

/-! General finite probe sums in all four positions. The site matrices need only be contractions, and the outer coefficients are computed Gaussian rationals. -/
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

abbrev SiteOp (P : Pool C L A X B) (m : I → ℕ) (i : I) :=
  Op (Fin (m i) → (P.a i).Physical A)

structure Expansion (T : Tape I) (P : Pool C L A X B) (x : ∀ i,Fin (m i) → X i)
    (D : Type) [Fintype D] (Y : ∀ i,SiteOp P m i) where
  c : I → D → Gaussian
  localCoeff : ∀ d,Local C T (fun i => c i d)
  small : ∀ i d,‖value (c i d)‖ ≤ 1
  term : D → P.Probes
  valid : ∀ d,Line.Suitable P x (term d)
  eq : ∀ i,Y i = expand (c i) (fun d => Line.observable P x (term d) i)

def identity (h : Line T P soft V j x) : Expansion T P x Unit (fun _ => 1) where
  c _ _ := Code.Gaussian.real 1
  localCoeff _ := Local.constant h.context _
  small _ _ := by simp
  term _ := fun _ _ _ => 1
  valid _ := Line.unit _ _
  eq i := by
    simp only [expand,Fintype.sum_unique,Code.Gaussian.value_real,Rat.cast_one,one_smul]
    exact (Rates.relocate_identity _).symm

variable {U W R S : ∀ i,SiteOp P m i}
    {D₁ D₂ D₃ D₄ : Type} [Fintype D₁] [Fintype D₂] [Fintype D₃] [Fintype D₄]

theorem Line.general (h : Line T P soft V j x) (hz : Can P soft V z) (hy : Can P soft V y)
    (hz' : ∀ i,(z i).re = 1/4) (hy' : ∀ i,(y i).re = 1/4)
    (u : Expansion T P x D₁ U) (w : Expansion T P x D₂ W)
    (r : Expansion T P x D₃ R) (s : Expansion T P x D₄ S) :
    Computes C T (fun i => Rates.target (h.E i) (z i) (y i) (U i) (W i) (R i) (S i))
      (fun i => Fintype.card D₁ * (Fintype.card D₂ * (Fintype.card D₃ *
        (Fintype.card D₄ * (P.a i).precisionGoal)))) := by
  let H (i : I) := Rates.target (h.E i) (z i) (y i)
  let U' i d := Line.observable P x (u.term d) i
  let W' i d := Line.observable P x (w.term d) i
  let R' i d := Line.observable P x (r.term d) i
  let S' i d := Line.observable P x (s.term d) i
  apply (Computes.sum h.context u.c (fun i a => H i (U' i a) (W i) (R i) (S i))
    u.localCoeff u.small ?_).congr
  · intro i;rw [u.eq,sum₁]
  intro a
  apply (Computes.sum h.context w.c (fun i b => H i (U' i a) (W' i b) (R i) (S i))
    w.localCoeff w.small ?_).congr
  · intro i;dsimp only [H];rw [w.eq,sum₂]
  intro b
  apply (Computes.sum h.context r.c (fun i c => H i (U' i a) (W' i b) (R' i c) (S i))
    r.localCoeff r.small ?_).congr
  · intro i;dsimp only [H];rw [r.eq,sum₃]
  intro c
  apply (Computes.sum h.context s.c (fun i d => H i (U' i a) (W' i b) (R' i c) (S' i d))
    s.localCoeff s.small ?_).congr
  · intro i;dsimp only [H];rw [s.eq,sum₄]
  intro d
  exact h.trace hz hy hz' hy' (u.valid a) (w.valid b) (r.valid c) (s.valid d)


end JointAreaLaws.Output
