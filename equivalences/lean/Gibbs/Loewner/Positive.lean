import Gibbs.Loewner.Chain
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Positivity of the logarithm differential -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


local instance : CStarAlgebra (Op μ) where

lemma positive (p : X.PosDef) (h : 0 ≤ A) : 0 ≤ K X X A := by
  rw [K,intervalIntegral.integral_of_le zero_le_one]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have k := (floor_pos p (Set.Ioc_subset_Icc_self ht)).isHermitian
  change 0 ≤ resolvent X t * A * resolvent X t
  have l := (nonneg_iff_posSemidef.mp h).mul_mul_conjTranspose_same (resolvent X t)
  rw [k.eq] at l
  exact nonneg_iff_posSemidef.mpr l

lemma mono (p : X.PosDef) (h : A ≤ B) : K X X A ≤ K X X B := by
  have l := positive p (sub_nonneg.mpr h)
  rw [←sub_add_cancel B A,add p p]
  exact le_add_of_nonneg_left l

lemma interval_order {f g : ℝ → Op μ}
    (h : IntervalIntegrable f volume 0 1) (k : IntervalIntegrable g volume 0 1)
    (j : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≤ g t) :
    (∫ t in (0:ℝ)..1, f t) ≤ ∫ t in (0:ℝ)..1, g t := by
  rw [←sub_nonneg,←intervalIntegral.integral_sub k h,intervalIntegral.integral_of_le zero_le_one]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact sub_nonneg.mpr (j t (Set.Ioc_subset_Icc_self ht))

end Gibbs.Loewner

