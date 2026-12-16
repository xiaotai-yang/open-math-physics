import Gibbs.KernelFlow.Average

/-! # An invertible matrix pencil in the algebra of continuous functions -/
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

def place : Op μ →L[ℝ] C(Segment,Op μ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ContinuousMap.const _ X
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def shift : Op μ →L[ℝ] C(Segment,Op μ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ⟨fun t => ((t:ℝ):ℂ) • X, by fun_prop⟩
      map_add' := fun X Y => by
        apply ContinuousMap.ext
        intro t
        exact smul_add ((t:ℝ):ℂ) X Y
      map_smul' := fun s X => by
        apply ContinuousMap.ext
        intro t
        exact smul_comm ((t:ℝ):ℂ) s X }

def intercept (μ : Type) [Fintype μ] [DecidableEq μ] : C(Segment,Op μ) :=
  ⟨fun t => ((1-(t:ℝ):ℝ):ℂ) • (1 : Op μ), by fun_prop⟩

def pencil (X : Op μ) := intercept μ + shift X
def kernel (X : Op μ) := Ring.inverse (pencil X)

lemma pencil_at (X : Op μ) (u : Segment) : pencil X u = Loewner.line X u := rfl
omit [DecidableEq μ] in
lemma shift_at (X : Op μ) (u : Segment) : shift X u = ((u:ℝ):ℂ) • X := rfl
omit [DecidableEq μ] in
lemma place_at (X : Op μ) (u : Segment) : place X u = X := rfl

lemma invertible (p : X.PosDef) : IsUnit (pencil X) := by
  have k := Loewner.continuous p
  rw [Set.uIcc_of_le zero_le_one] at k
  let W : C(Segment,Op μ) := ⟨Set.restrict _ (resolvent X),
    continuousOn_iff_continuous_restrict.mp k⟩
  exact ⟨⟨pencil X, W, ContinuousMap.ext fun u => Loewner.right p u.property,
    ContinuousMap.ext fun u => Loewner.left p u.property⟩,rfl⟩

lemma kernel_at (h : IsUnit (pencil X)) (u : Segment) :
    kernel X u = Loewner.resolvent X u := by
  apply Eq.symm
  apply Matrix.inv_eq_right_inv
  exact congrArg (fun f : C(Segment,Op μ) => f u) (Ring.mul_inverse_cancel _ h)

end Gibbs.KernelFlow
