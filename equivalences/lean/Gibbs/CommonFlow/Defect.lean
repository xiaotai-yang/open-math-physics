import Gibbs.CommonFlow.Product

/-! # A time derivative equal to the evolved Schwarz defect -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.CommonFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}
open Production KernelFlow TraceDual
variable {L T₀ : Generator μ}

def product (L : Generator μ) (X : Op μ) (t s : ℝ) :=
  flow L s ((flow L (t-s) X)ᴴ * flow L (t-s) X)

def square (L : Generator μ) (Y : Op μ) := L (Yᴴ*Y) - (L Y)ᴴ*Y - Yᴴ*L Y

def defectAt (L : Generator μ) (X : Op μ) (t s : ℝ) :=
  flow L s (square L (flow L (t-s) X))

lemma derivative (L : Generator μ) (X : Op μ) (t s : ℝ) :
    HasDerivAt (product L X t) (defectAt L X t s) s := by
  have m := backward L X t s
  have n : HasDerivAt (fun r => (flow L (t-r) X)ᴴ) (-(L (flow L (t-s) X))ᴴ) s := by
    have a := starMap.hasFDerivAt.comp_hasDerivAt s m
    rw [map_neg] at a
    exact a
  have y := apply L (n.fun_mul m)
  rw [neg_mul,mul_neg,←add_assoc,←sub_eq_add_neg,←sub_eq_add_neg] at y
  exact y

lemma continuous (L : Generator μ) (X : Op μ) (t : ℝ) : Continuous (defectAt L X t) := by
  have f := Decay.flow_cont L
  have g : Continuous (fun s => flow L (t-s) X) :=
    (f.comp (continuous_const.sub continuous_id')).clm_apply continuous_const
  have h := L.continuous.comp g
  exact f.clm_apply (((L.continuous.comp
    (g.matrix_conjTranspose.matrix_mul g)).sub
      (h.matrix_conjTranspose.matrix_mul g)).sub (g.matrix_conjTranspose.matrix_mul h))

end Gibbs.CommonFlow
