import Gibbs.FirstOrder.Theorem

/-! # Real Hilbert–Schmidt pairing in rectangular coordinates -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Skew
open Alignment Double CkgGap FirstOrder
variable {μ κ ι : Type} [Fintype μ] [Fintype κ] [Fintype ι]
  {X Y Z P Q : Matrix μ κ ℂ} {L M A D B : Op μ} {a b c u v w : ℝ}

def pair (X Y : Matrix μ κ ℂ) := (trace (Xᴴ*Y)).re

lemma symm (X Y : Matrix μ κ ℂ) : pair X Y = pair Y X := by
  rw [pair,pair,←Complex.conj_re (trace (Yᴴ*X)),←Complex.star_def,←trace_conjTranspose,
    conjTranspose_mul,conjTranspose_conjTranspose]

lemma switch (A : Op μ) (X Y : Matrix μ κ ℂ) :
    pair (A * X) Y = pair X (Aᴴ * Y) := by
  rw [pair,pair,conjTranspose_mul,Matrix.mul_assoc]

lemma sub (X Y Z : Matrix μ κ ℂ) : pair X (Y-Z) = pair X Y - pair X Z := by
  rw [pair,pair,pair,Matrix.mul_sub,trace_sub,Complex.sub_re]

lemma flat_inner (X Y : Matrix μ κ ℂ) :
    inner ℂ (Ordered.flat X) (Ordered.flat Y) = trace (Xᴴ*Y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type,
    Finset.sum_comm,Matrix.trace]
  refine sum_congr rfl fun j _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  exact sum_congr rfl fun i _ => mul_comm (Y i j) _

lemma cauchy (X Y : Matrix μ κ ℂ) :
    |pair X Y| ≤ matHsNorm X * matHsNorm Y := by
  rw [pair,←flat_inner,←Ordered.flat_norm,←Ordered.flat_norm]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

end Gibbs.Skew
