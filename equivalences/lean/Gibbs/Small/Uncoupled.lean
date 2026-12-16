import Gibbs.CKG.Locality
import Gibbs.Locality.Twirl

/-!
# The exact rates for an uncoupled site
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.CKG

def flat (ι : Type*) [Fintype ι] [DecidableEq ι] : Energy ι := ⟨1,one_mem _,0⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] lemma flat_mat : (flat ι).mat = 0 := by
  simp [Energy.mat,flat]

@[simp] lemma flat_basis (A : Op ι) : (flat ι).toBasis A = A := by
  simp [Energy.toBasis,flat]

omit [DecidableEq ι] in
lemma flat_gain (P A : Op ι) :
    gain 0 P A = (coeff 0 0 : ℂ) • (Pᴴ * (A * P)) := by
  ext j l : 1
  simp only [gain_apply, entry, Pi.zero_apply, sub_self, smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

lemma flat_drift {P : Op ι} (ph : P.IsHermitian) (pu : P * P = 1) :
    drift 0 P = ((coeff 0 0 : ℂ) / 2) • 1 := by
  ext i j : 1
  rw [drift_apply, mass, flat_gain, ph.eq, one_mul, pu, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]
  simp only [w, Pi.zero_apply, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one]
  ring

theorem flat_action {P : Op ι} (ph : P.IsHermitian) (pu : P * P = 1) (A : Op ι) :
    single (flat ι) P A = (coeff 0 0 : ℂ) • (P * A * P - A) := by
  apply (flat ι).toBasis_injective
  rw [single_basis, flat_basis, flat_basis, flat_basis]
  change seed 0 P A = _
  rw [seed_apply, flat_gain, flat_drift ph pu, ph.eq, ← mul_assoc, conjTranspose_smul,
    conjTranspose_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_sub]
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal, map_ofNat]
  module

def rate : ℝ := 4 * coeff 0 0

lemma rate_pos : 0 < rate := mul_pos (by norm_num) (coeff_pos _ _)

end Gibbs.CKG
