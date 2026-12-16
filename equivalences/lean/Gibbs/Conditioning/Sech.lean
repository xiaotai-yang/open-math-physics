import Gibbs.Conditioning.LogIdentity
import Gibbs.Fourier.DriftIntegral

/-!
# Positive hyperbolic-secant averages

Two such averages will take the place of a singular integral when passing
from a square-root pairing to an ordinary correlation.
-/
noncomputable section
open Matrix Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def brack (B : Op ι) : Generator ι := LinearMap.toContinuousLinearMap {
  toFun := fun A => B*A-A*B
  map_add' := fun A C => by rw [Matrix.mul_add,Matrix.add_mul,add_sub_add_comm]
  map_smul' := fun c A => by rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub];rfl }

lemma brack_apply (B A : Op ι) : brack B A = B*A-A*B := rfl

def multiplier (u b : ℝ) := 2 * sechWeight (u*b)

lemma multiplier_eq (u b : ℝ) : multiplier u b = (cosh (u*b/4))⁻¹ := by
  rw [multiplier,sechWeight,cosh_eq,neg_div,inv_div]
  exact (div_eq_mul_inv _ _).symm

lemma phase_scaled (u b x : ℝ) :
    phase b (u*clock x) = phase (u*b) (clock x) := by
  unfold phase
  rw [Complex.ofReal_mul,Complex.ofReal_mul]
  congr 1
  ring

namespace Energy
variable (D : Energy ι)

def multiplierMap (w : ℝ → ℝ) (A : Op ι) : Op ι :=
  ∑ k, (w (D.freq k):ℂ) • D.piece k A

lemma multiplier_coord (w : ℝ → ℝ) (A : Op ι) (i j : ι) :
    D.toBasis (D.multiplierMap w A) i j =
      (w (D.freq (i,j)):ℂ) * D.toBasis A i j := by
  rw [multiplierMap,toBasis_sum,Matrix.sum_apply]
  simp only [toBasis_smul,Matrix.smul_apply,piece_coord,smul_eq_mul, mul_ite,mul_zero,
    Fintype.sum_ite_eq']

lemma multiplier_compose (w v : ℝ → ℝ) (A : Op ι) :
    D.multiplierMap w (D.multiplierMap v A) =
      D.multiplierMap (fun b => w b * v b) A := by
  apply D.toBasis_injective
  ext i j : 1
  simp only [multiplier_coord,Complex.ofReal_mul,mul_assoc]

lemma multiplier_bracket (w : ℝ → ℝ) (A : Op ι) :
    D.multiplierMap w (brack D.mat A) =
      D.multiplierMap (fun b => w b * b) A := by
  apply D.toBasis_injective
  ext i j : 1
  rw [multiplier_coord,multiplier_coord,brack_apply,toBasis_sub,toBasis_mul,toBasis_mul,
    toBasis_mat,sub_apply,diagonal_mul,mul_diagonal,Complex.ofReal_mul,freq,Complex.ofReal_sub]
  ring

def averageIntegrand (u : ℝ) (F : Op ι) (x : ℝ) :=
  ((2:ℂ)*↑(CKG.weight x)) • D.rotate (u*clock x) F

theorem sech_integral (u : ℝ) (F : Op ι) :
    Integrable (D.averageIntegrand u F) onUnit ∧
    (∫ x, D.averageIntegrand u F x ∂onUnit) = D.multiplierMap (multiplier u) F := by
  let f := fun k x => (2 * tilt 0 (u*D.freq k) x) • D.piece k F
  have m (k) : Integrable (f k) onUnit :=
    ((show Integrable (tilt 0 (u*D.freq k)) onUnit from tilt_integrable (by norm_num) _).const_mul
      (2:ℂ)).smul_const _
  have e : D.averageIntegrand u F = fun x => ∑ k, f k x := by
    funext x
    rw [averageIntegrand]
    conv_lhs => arg 2; arg 3; rw [← D.pieces F]
    rw [rotate_sum,smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [rotate_piece,smul_smul,phase_scaled]
    simp only [f,tilt,zero_mul,exp_zero,Complex.ofReal_one,one_mul,mul_assoc]
  rw [e,integral_finset_sum _ fun k _ => m k]
  refine ⟨integrable_finset_sum _ fun k _ => m k,?_⟩
  rw [multiplierMap]
  refine sum_congr rfl fun k _ => ?_
  unfold f onUnit
  erw [integral_smul_const,integral_const_mul,integral_tilt,multiplier,Complex.ofReal_mul,
    Complex.ofReal_ofNat]

end Energy
end Gibbs
