import Gibbs.KernelFlow.Gradient

/-! # A column contraction from the resolvent identity -/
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

omit [DecidableEq μ] [DecidableEq κ] in
lemma sandwich (Y : Matrix μ κ ℂ) (h : T ≤ M) : Y*T*Yᴴ ≤ Y*M*Yᴴ := by
  have l := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same Y
  rwa [Matrix.mul_sub,Matrix.sub_mul,←Matrix.le_iff] at l

lemma contraction (h : X.IsHermitian) (j : X*X ≤ X) : X ≤ 1 := by
  have t := (posSemidef_self_mul_conjTranspose (1-X)).nonneg
  rw [conjTranspose_sub,conjTranspose_one,h.eq] at t
  rw [←sub_nonneg,show 1-X=(1-X)*(1-X)+(X-X*X) by noncomm_ring]
  exact add_nonneg t (sub_nonneg.mpr j)

lemma squeeze (l : 0 ≤ t) (p : D.PosDef)
    (b : (t:ℂ) • (Y*Yᴴ) ≤ D) :
    (t:ℂ) • (Yᴴ*D⁻¹*Y) ≤ 1 := by
  have w := p.inv.isHermitian.eq
  apply contraction
  · exact show ((t:ℂ) • (Yᴴ*D⁻¹*Y))ᴴ = _ by
      simp only [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
        conjTranspose_mul,conjTranspose_conjTranspose,w,Matrix.mul_assoc]
  have m := sandwich (Yᴴ * D⁻¹) b
  rw [Matrix.mul_assoc Yᴴ D⁻¹ D,Matrix.nonsing_inv_mul D
    ((Matrix.isUnit_iff_isUnit_det _).mp p.isUnit),Matrix.mul_one,
    conjTranspose_mul,w,conjTranspose_conjTranspose] at m
  have z := Envelope.scale l (sub_nonneg.mpr m)
  rw [smul_sub,sub_nonneg] at z
  simpa only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc] using z

end Gibbs.KernelFlow
