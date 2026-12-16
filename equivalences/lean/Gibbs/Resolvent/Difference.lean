import Gibbs.Resolvent.Cost

/-! # Locality costs only a single power of the resolvent parameter -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Resolvent
open Direct Purity Register Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {K D L P Q X Y : Op μ} {a b c t ε δ : ℝ}


lemma identity (k : K.PosSemidef) (l : L.PosSemidef) (p : 0 ≤ b) :
    low L b - low K b = (b:ℂ) • (low L b * (K-L) * low K b) := by
  have h : (1+(b:ℂ) • K) - (1+(b:ℂ) • L) = (b:ℂ) • (K-L) := by
    rw [smul_sub,add_sub_add_left_eq_sub]
  rw [←Matrix.smul_mul,←Matrix.mul_smul,←h,Matrix.mul_sub,Matrix.sub_mul,
    left l p,Matrix.mul_assoc,right k p,mul_one,one_mul]

lemma diff (k : K.PosSemidef) (l : L.PosSemidef) (p : 0 ≤ b) :
    ‖low L b - low K b‖ ≤ b * ‖L-K‖ := by
  rw [identity k l p,norm_smul,Complex.norm_real,norm_of_nonneg p,norm_sub_rev L K]
  apply mul_le_mul_of_nonneg_left _ p
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (bound k p)).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (bound l p))))

lemma low_map (f : Op μ →⋆ₐ[ℂ] Op κ) (k : K.PosSemidef) (p : 0 ≤ b) :
    f (low K b) = low (f K) b := by
  have e := congrArg f (left k p)
  rw [map_mul,map_add,map_smul,map_one] at e
  have t := congrArg (fun A => A * low (f K) b) e
  dsimp only at t
  rwa [Matrix.mul_assoc,right (Recovery.Channel.embed_positive f k) p,mul_one,one_mul] at t

end Gibbs.Resolvent
