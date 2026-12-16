import Gibbs.Binning.Pieces

/-! # A simultaneous noncommutative Bessel inequality with no dependence on the number of cells -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}
variable (B : Bins r ε)


local instance : CStarAlgebra (Op μ) where

theorem bessel {f : ℝ → Op μ} (h : Integrable f)
    (k : Integrable (fun v => (f v)ᴴ * f v))
    (s : ∀ u, volume (B.cell u) ≠ ⊤) (p : ∀ u, volume.real (B.cell u) ≤ 1) :
    (∑ u ∈ B.points, (∫ v in B.cell u, f v)ᴴ * (∫ v in B.cell u, f v)) ≤
      ∫ v, (f v)ᴴ * f v := by
  apply (sum_le_sum fun u _ => reward_ge B h (s u) (p u)).trans
  rw [← integral_finset_sum _ fun u _ => reward_int B h (s u)]
  rw [←sub_nonneg,←integral_sub k (integrable_finset_sum _ fun u _ => reward_int B h (s u))]
  exact integral_nonneg fun v => sub_nonneg.mpr (no_double B f v)

end Gibbs.Binning
