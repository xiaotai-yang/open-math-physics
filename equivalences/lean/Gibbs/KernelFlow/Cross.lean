import Gibbs.KernelFlow.Cauchy

/-! # Contractivity of the cross test at every physical input -/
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

omit [DecidableEq κ] in
lemma mixed (p : D.PosDef) (q : (Y*Yᴴ).PosDef) (Z : Matrix μ κ ℂ) (A : Op μ) :
    K D (Y*Yᴴ) (Z*Yᴴ)*Aᴴ + A*K (Y*Yᴴ) D (Z*Yᴴ)ᴴ ≤
      K D D (Z*Zᴴ) + A*K (Y*Yᴴ) (Y*Yᴴ) (Y*Yᴴ)*Aᴴ := by
  rw [formula (invertible p) (invertible q),formula (invertible q) (invertible p),
    formula (invertible p) (invertible p),formula (invertible q) (invertible q),
    ←avg_mul,←mul_avg,←mul_avg,←avg_mul,←map_add,←map_add]
  apply compare
  intro t
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,kernel_at (invertible p),
    kernel_at (invertible q),place_at]
  exact expand (floor_pos p t.property).isHermitian (floor_pos q t.property).isHermitian Y Z A

omit [DecidableEq κ] in
lemma cross_square (p : D.PosDef) (q : (Y*Yᴴ).PosDef) (l : Z*Zᴴ ≤ D) :
    K D (Y*Yᴴ) (Z*Yᴴ)*(K D (Y*Yᴴ) (Z*Yᴴ))ᴴ ≤ 1 := by
  have m := mixed p q Z (K D (Y*Yᴴ) (Z*Yᴴ))
  rw [←adj p q,Levels.normalize q,mul_one,add_le_add_iff_right] at m
  exact m.trans ((Loewner.mono p l).trans_eq (Levels.normalize p))

local instance : CStarAlgebra (Op μ) where

lemma op_norm (t : A*Aᴴ ≤ 1) : ‖A‖ ≤ 1 := by
  have m := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_self_mul_conjTranspose A).nonneg).mpr t
  change ‖A * star A‖ ≤ 1 at m
  rw [CStarRing.norm_self_mul_star] at m
  nlinarith

end Gibbs.KernelFlow
