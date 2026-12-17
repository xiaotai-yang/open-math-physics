import Magnets.Ward.Algebra
import Gibbs.Conditioning.Pairing

/-! # The bounded divided difference in the Gibbs integration-by-parts formula -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C P Q U V : Op ι} {z w : ℂ}
variable {D : Energy ι} {K u t : ℝ}

def phi (u b : ℝ) := if b = 0 then u/4 else response u b / b

lemma phi_mul (u b : ℝ) : phi u b * b = response u b := by
  by_cases h : b = 0
  · simp [h,response]
  rw [phi,if_neg h,div_mul_cancel₀ _ h]

lemma phi_even (u b : ℝ) : phi u (-b) = phi u b := by
  simp [phi,response,mul_neg,neg_div,tanh_neg,div_neg]

lemma phi_derivative (u b : ℝ) :
    HasDerivAt (fun t => phi t b) (1/4 * (multiplier u b * multiplier u b)) u := by
  by_cases h : b = 0
  · simpa [phi,h,multiplier_eq] using (hasDerivAt_id' u).div_const (4:ℝ)
  simp only [phi,if_neg h]
  convert (hasDeriv_response u b).div_const b using 1
  field_simp

def smear (D : Energy ι) (u : ℝ) : Op ι →ₗ[ℂ] Op ι where
  toFun := D.multiplierMap (phi u)
  map_add' A B := by
    apply D.toBasis_injective
    ext i j : 1
    simp only [Energy.multiplier_coord,Energy.toBasis_add,Matrix.add_apply,mul_add]
  map_smul' z A := by
    apply D.toBasis_injective
    ext i j : 1
    simp only [RingHom.id_apply,Energy.multiplier_coord,Energy.toBasis_smul,
      Matrix.smul_apply,smul_eq_mul,mul_left_comm]

lemma smear_eq (D : Energy ι) (u : ℝ) (A : Op ι) :
    smear D u A = D.multiplierMap (phi u) A := rfl

lemma smear_zero (D : Energy ι) (A : Op ι) : smear D 0 A = 0 := by
  have p (b : ℝ) : phi 0 b = 0 := by simp [phi,response]
  simp [smear_eq,Energy.multiplierMap,p]

lemma smear_star (D : Energy ι) (u : ℝ) (A : Op ι) :
    (smear D u A)ᴴ = smear D u Aᴴ := by
  apply D.toBasis_injective
  ext i j : 1
  have h : D.freq (j,i) = - D.freq (i,j) := by simp [Energy.freq]
  simp only [smear_eq,Energy.toBasis_star,Energy.multiplier_coord,conjTranspose_apply,
    star_mul',Complex.star_def,Complex.conj_ofReal,h,phi_even]

lemma smear_derivative (D : Energy ι) (A : Op ι) (u : ℝ) :
    HasDerivAt (fun t => smear D t A) ((1/4:ℂ) •
      D.multiplierMap (multiplier u) (D.multiplierMap (multiplier u) A)) u := by
  rw [Energy.multiplier_compose]
  simp only [smear_eq,Energy.multiplierMap,smul_sum]
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  have a := @HasDerivAt.smul_const ℝ _ (Op ι) _ _ u ℂ _ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ _) _ _
    (phi_derivative u (D.freq k)).ofReal_comp (D.piece k A)
  simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    smul_smul] using a

end Magnets.Ward
