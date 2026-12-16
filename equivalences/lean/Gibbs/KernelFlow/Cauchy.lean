import Gibbs.KernelFlow.Positive

/-! # A matrix Cauchy inequality for the polarized logarithmic kernel -/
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

lemma adj (p : D.PosDef) (q : S.PosDef) (A : Op μ) :
    (K D S A)ᴴ = K S D Aᴴ := by
  rw [formula (invertible p) (invertible q),formula (invertible q) (invertible p)]
  apply average_adj
  intro t
  simp only [ContinuousMap.mul_apply,place_at,kernel_at (invertible p),kernel_at (invertible q),
    conjTranspose_mul,(floor_pos p t.property).isHermitian.eq,
    (floor_pos q t.property).isHermitian.eq,Matrix.mul_assoc]

lemma avg_mul (P : C(Segment,Op μ)) (A : Op μ) :
    average (P * place A) = average P * A := by
  let B := (ContinuousLinearMap.mul ℝ (Op μ)).flip A
  change (∫ u in (0:ℝ)..1, P (clamp u) * A) = B (average P)
  rw [pass]
  rfl

lemma mul_avg (P : C(Segment,Op μ)) (A : Op μ) :
    average (place A * P) = A * average P := by
  let B := ContinuousLinearMap.mul ℝ (Op μ) A
  change (∫ u in (0:ℝ)..1, A * P (clamp u)) = B (average P)
  rw [pass]
  rfl

omit [DecidableEq μ] [DecidableEq κ] in
lemma expand (l : X.IsHermitian) (v : S.IsHermitian)
    (Y Z : Matrix μ κ ℂ) (A : Op μ) :
    X*(Z*Yᴴ)*S*Aᴴ + A*(S*(Z*Yᴴ)ᴴ*X) ≤
      X*(Z*Zᴴ)*X + A*(S*(Y*Yᴴ)*S)*Aᴴ := by
  have m := (posSemidef_self_mul_conjTranspose (X*Z - A*S*Y)).nonneg
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,sub_sub_sub_comm] at m
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,l.eq,v.eq,Matrix.mul_assoc] at m ⊢
  rw [←sub_nonneg]
  convert m using 1
  abel

end Gibbs.KernelFlow
