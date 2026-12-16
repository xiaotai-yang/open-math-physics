import Gibbs.Skew.Pair

/-! # The principal terms cancel in the antisymmetric pairing -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Skew
open Alignment Double CkgGap FirstOrder
variable {μ κ ι : Type} [Fintype μ] [Fintype κ] [Fintype ι]
  {X Y Z P Q : Matrix μ κ ℂ} {L M A D B : Op μ} {a b c u v w : ℝ}

lemma cancel (d : D.IsHermitian) (X Y : Matrix μ κ ℂ) :
    pair X (D*Y) = pair Y (D*X) := by
  rw [symm,switch,d.eq]

lemma difference (d : D.IsHermitian) (L B : Op μ) (P Q : Matrix μ κ ℂ) :
    pair (Lᴴ*B*P) Q - pair ((Lᴴ*B)ᴴ*P) Q =
      pair (B*P) (dev D P Q L) - pair (L*P) (dev D P Q B) := by
  rw [dev,dev,sub,sub,cancel d,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,Matrix.mul_assoc,switch,switch Bᴴ,
    conjTranspose_conjTranspose,conjTranspose_conjTranspose]
  ring

lemma cost (d : D.IsHermitian) (L B : Op μ) (P Q : Matrix μ κ ℂ) :
    |pair (Lᴴ*B*P) Q - pair ((Lᴴ*B)ᴴ*P) Q| ≤ error D P Q L * error D P Q B := by
  rw [difference d]
  apply (abs_sub _ _).trans
  apply (add_le_add (cauchy _ _) (cauchy _ _)).trans
  rw [error,error]
  linarith [mul_nonneg (matHsNorm_nonneg (L*P)) (matHsNorm_nonneg (B*P)),
    mul_nonneg (matHsNorm_nonneg (dev D P Q L)) (matHsNorm_nonneg (dev D P Q B))]

lemma add (X Y Z : Matrix μ κ ℂ) : pair (X+Y) Z = pair X Z + pair Y Z := by
  rw [pair,pair,pair,conjTranspose_add,Matrix.add_mul,trace_add,Complex.add_re]

lemma sum_pair (f : ι → Op μ) (P Q : Matrix μ κ ℂ) :
    pair ((∑ i, f i)*P) Q = ∑ i, pair (f i*P) Q := by
  simp only [pair,Matrix.sum_mul,conjTranspose_sum,trace_sum,Complex.re_sum]

end Gibbs.Skew
