import Gibbs.KernelFlow.Log

/-! # Trace pairings along arbitrary differentiable matrix paths -/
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

def tr : Op μ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Envelope.mass
      map_add' := Envelope.add
      map_smul' := fun a X => by rw [Envelope.mass,trace_smul]; exact map_smul Complex.reCLM _ _ }

def starMap : Op μ →L[ℝ] Op μ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun a X => by simp [conjTranspose_smul] }

def test (X : Op μ) := tr.comp (ContinuousLinearMap.mul ℝ (Op μ) Xᴴ)

lemma test_eq (X A : Op μ) : test X A = pair X A := rfl

lemma tr_deriv (d : HasDerivAt f F s) : HasDerivAt (fun t => Envelope.mass (f t)) (Envelope.mass F) s :=
  (tr (μ:=μ)).hasFDerivAt.comp_hasDerivAt s d

lemma pair_deriv (d : HasDerivAt f F s) (e : HasDerivAt g G s) :
    HasDerivAt (fun t => pair (f t) (g t)) (pair F (g s) + pair (f s) G) s := by
  have w := tr.hasFDerivAt.comp_hasDerivAt s
    ((starMap.hasFDerivAt.comp_hasDerivAt s d).fun_mul e)
  rw [map_add] at w
  exact w

end Gibbs.KernelFlow
