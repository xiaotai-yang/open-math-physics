import Gibbs.KernelFlow.Pair

/-! # The exact derivative of unnormalized relative entropy -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.KernelFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}

def slack (D S : Op μ) := 1 - K D D S

def change (D S F G : Op μ) := pair G (lg S - lg D) + pair F (slack D S)

lemma change_add (D S F G A B : Op μ) :
    change D S (F+A) (G+B) = change D S F G + change D S A B := by
  simp only [change,Skew.add]
  ring

lemma order (p : D.PosDef) (q : 0 ≤ S) (l : S ≤ D) :
    0 ≤ slack D S ∧ slack D S ≤ 1 := by
  rw [slack]
  exact ⟨sub_nonneg.mpr ((Loewner.mono p l).trans_eq (Levels.normalize p)),
    sub_le_self _ (Loewner.positive p q)⟩

lemma mass (F : Op μ) : pair F 1 = Envelope.mass F := by
  rw [Skew.symm,pair,conjTranspose_one,Matrix.one_mul];rfl

lemma slope (p : D.PosDef) (q : S.PosDef) (F G : Op μ) :
    pair G (lg S - lg D) + pair S (K S S G - K D D F) - Envelope.mass (G-F) =
      change D S F G := by
  rw [Skew.sub S,radial q,←adjoint p p,Skew.symm _ F,Envelope.sub,change,slack,Skew.sub F,mass]
  ring

theorem divergence (d : HasDerivAt f F s) (e : HasDerivAt g G s)
    (p : (f s).PosDef) (q : (g s).PosDef) :
    HasDerivAt (fun t => Information.divergence (g t) (f t))
      (change (f s) (g s) F G) s := by
  rw [←slope p q]
  exact (pair_deriv e ((logarithm e q).sub (logarithm d p))).sub (tr_deriv (e.sub d))

end Gibbs.KernelFlow
