import Gibbs.Loewner.Pencil

/-! # Integration commutes with rectangular matrix products -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


variable {ν : Type} [Fintype ν] [DecidableEq ν]
variable {f : ℝ → Matrix μ κ ℂ} {g : ℝ → Matrix κ ν ℂ}

omit [DecidableEq μ] [DecidableEq ν] in
lemma start (h : IntervalIntegrable f volume 0 1) (U : Matrix ν μ ℂ) :
    U * (∫ t in (0:ℝ)..1, f t) = ∫ t in (0:ℝ)..1, U * f t := by
  let L : Matrix μ κ ℂ →ₗ[ℂ] Matrix ν κ ℂ :=
    { toFun := fun X => U*X
      map_add' := Matrix.mul_add U
      map_smul' := fun z X => Matrix.mul_smul U z X }
  exact (L.toContinuousLinearMap.intervalIntegral_comp_comm h).symm

omit [DecidableEq μ] in
lemma finish (h : IntervalIntegrable f volume 0 1) (U : Matrix κ ν ℂ) :
    (∫ t in (0:ℝ)..1, f t) * U = ∫ t in (0:ℝ)..1, f t * U := by
  let L : Matrix μ κ ℂ →ₗ[ℂ] Matrix μ ν ℂ :=
    { toFun := fun X => X*U
      map_add' := fun X Y => Matrix.add_mul X Y U
      map_smul' := fun z X => Matrix.smul_mul z X U }
  exact (L.toContinuousLinearMap.intervalIntegral_comp_comm h).symm

omit [DecidableEq μ] in
lemma entry (h : IntervalIntegrable f volume 0 1) (i : μ) (j : κ) :
    (∫ t in (0:ℝ)..1, f t) i j = ∫ t in (0:ℝ)..1, f t i j :=
  ((entryLinearMap ℂ ℂ i j).toContinuousLinearMap.intervalIntegral_comp_comm h).symm

end Gibbs.Loewner
