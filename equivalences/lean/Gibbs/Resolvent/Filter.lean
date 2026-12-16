import Gibbs.Direct.Quadratic
import Gibbs.Purity.Projection

/-! # A resolvent replaces finite support spectral truncation -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Resolvent
open Direct Purity Register Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {K D L P Q X Y : Op μ} {a b c t ε δ : ℝ}


def low (K : Op μ) (b : ℝ) := (1+(b:ℂ) • K)⁻¹

omit [Fintype μ] in
lemma good (k : K.PosSemidef) (p : 0 ≤ b) : ((1:Op μ)+(b:ℂ) • K).PosDef :=
  PosDef.one.add_posSemidef (k.smul (show 0 ≤ (b:ℂ) from Complex.nonneg_iff.mpr ⟨p,rfl⟩))

lemma pos (k : K.PosSemidef) (p : 0 ≤ b) : (low K b).PosSemidef :=
  (good k p).inv.posSemidef

lemma right (k : K.PosSemidef) (p : 0 ≤ b) :
    (1+(b:ℂ) • K)*low K b = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (good k p).isUnit)

lemma left (k : K.PosSemidef) (p : 0 ≤ b) :
    low K b*(1+(b:ℂ) • K) = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (good k p).isUnit)

lemma filter_eq (k : K.PosSemidef) (p : 0 ≤ b) :
    low K b + (b:ℂ) • (low K b*K) = 1 := by
  simpa only [Matrix.mul_add,mul_one,Matrix.mul_smul] using left k p

lemma fixes (k : K.PosSemidef) (p : 0 ≤ b) (y : K * Y = 0) : low K b * Y = Y := by
  have l := congrArg (fun A => A * Y) (filter_eq k p)
  simpa only [Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,y,mul_zero,smul_zero,
    add_zero,one_mul] using l

end Gibbs.Resolvent
