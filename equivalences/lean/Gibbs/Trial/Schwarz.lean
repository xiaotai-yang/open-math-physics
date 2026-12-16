import Gibbs.Trial.Order
import Gibbs.Entropy.DataProcessing

/-! # Schwarz pullback simultaneously controls both expressions -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trial
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

variable {f : Op κ → Op μ} {X' Y' Z' : Op κ}

def Pull (f : Op κ → Op μ) (A : Op μ) (B : Op κ) : Prop :=
  ∀ W, pair B W = pair A (f W)

omit [DecidableEq μ] [DecidableEq κ] in
lemma Pull.sub (a : Pull f A X') (b : Pull f B Y') : Pull f (A-B) (X'-Y') := by
  intro W
  rw [Skew.symm (X'-Y'),Skew.sub,Skew.symm _ X',Skew.symm _ Y',a W,b W,
    Skew.symm (A-B),Skew.sub,Skew.symm A,Skew.symm B]

omit [DecidableEq μ] [DecidableEq κ] in
lemma pullback (h : Schwarz f) (p : 0 ≤ A) (q : 0 ≤ B)
    (a : Pull f A X') (b : Pull f B Y') (c : Pull f C Z') :
    Better X' Y' Z' A B C := by
  intro t u W
  refine ⟨f W,step u (c W) ?_ ?_⟩
  · rw [a _]; exact mono_pair p (Matrix.le_iff.mpr (h.rev W))
  rw [b _]; exact mono_pair q (Matrix.le_iff.mpr (h.diff W))

theorem contracts (h : Schwarz f) (p : A.PosDef) (q : B.PosDef)
    (r : X'.PosDef) (s : Y'.PosDef)
    (a : Pull f A X') (b : Pull f B Y') (c : Pull f C Z') :
    metric X' Y' Z' ≤ metric A B C :=
  (pullback h p.posSemidef.nonneg q.posSemidef.nonneg a b c).metric_le r s p q

theorem processes (h : Schwarz f) (p : A.PosDef) (q : B.PosDef)
    (r : X'.PosDef) (s : Y'.PosDef) (a : Pull f A X') (b : Pull f B Y') :
    Information.divergence Y' X' ≤ Information.divergence B A :=
  (pullback h p.posSemidef.nonneg q.posSemidef.nonneg a b (b.sub a)).divergence_le r s p q

end Gibbs.Trial
