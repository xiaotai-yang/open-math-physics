import Gibbs.KernelFlow.Divergence

/-! # Separate the common evolution from a change of the measured operator -/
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

def diff (D S A F G H : Op μ) :=
  pair H (K D S A) + pair A (vary D S A F G H)

theorem metric (d : HasDerivAt f F s) (e : HasDerivAt g G s) (u : HasDerivAt h H s)
    (p : (f s).PosDef) (q : (g s).PosDef) :
    HasDerivAt (fun t => Information.metric (f t) (g t) (h t))
      (diff (f s) (g s) (h s) F G H) s :=
  pair_deriv u (hasDeriv d e u p q)

lemma tangent_add (D F G : Op μ) : tangent D (F+G) = tangent D F + tangent D G := by
  rw [tangent,tangent,tangent,map_add,mul_add,add_mul,neg_add]

lemma unfold_diff (p : D.PosDef) (q : S.PosDef) (A F G H X Z : Op μ) :
    diff D S A (F+X) G (H+Z) =
    diff D S A F G H + 2 * pair Z (K D S A) +
      pair A (average (tangent D X * place A * kernel S)) := by
  have r : vary D S A (F+X) G (H+Z) =
      vary D S A F G H + K D S Z + average (tangent D X * place A * kernel S) := by
    rw [vary,vary,formula (invertible p) (invertible q),←map_add,←map_add,
      tangent_add,map_add place]
    apply congrArg average
    simp only [mul_add,add_mul]
    abel
  have z := (adjoint p q A Z).symm.trans (Skew.symm _ _)
  rw [diff,diff,r,Skew.add,Skew.symm A _,
    Skew.add,Skew.add,Skew.symm _ A,Skew.symm (K D S Z) A,z,
    Skew.symm _ A]
  ring

end Gibbs.KernelFlow
