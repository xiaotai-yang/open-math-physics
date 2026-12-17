import Magnets.Tiny.Spectrum

/-! # Two real matrices on the multiplicity space

The first is a complex structure after division by √3. The other is
a reflection. Neither matrix acts on the excited states.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double


lemma c_skew : coreCᴴ = -coreC := by
  rw [coreC,conjTranspose_smul,←mat_adj,c2_adj,mat_times]
  norm_num

lemma z_self : coreZᴴ = coreZ := by
  rw [coreZ,conjTranspose_smul,←mat_adj,r6_adj];simp

lemma c_sq : coreC*coreC = (-3:ℂ) • coreP := by
  rw [coreC,coreP,Matrix.smul_mul,Matrix.mul_smul,←mat_mul,cc,mat_times]
  norm_num
  module

lemma z_sq : coreZ*coreZ = coreP := by
  rw [coreZ,coreP,Matrix.smul_mul,Matrix.mul_smul,←mat_mul,rr,mat_times]
  norm_num
  module

lemma z_anti : coreZ*coreC = -(coreC*coreZ) := by
  rw [coreZ,coreC,Matrix.smul_mul,Matrix.mul_smul,←mat_mul,rc,mat_times,mat_mul,
    Matrix.smul_mul,Matrix.mul_smul]
  norm_num
  module

lemma c_vac : coreC*coreP = coreC := by
  rw [coreC,coreP,Matrix.smul_mul,Matrix.mul_smul,←mat_mul,cp,mat_times]
  norm_num
  module

lemma vac_c : coreP*coreC = coreC := by
  have e := congrArg Matrix.conjTranspose c_vac
  rw [conjTranspose_mul,projP.herm.eq,c_skew,Matrix.mul_neg] at e
  exact neg_injective e

lemma z_vac : coreZ*coreP = coreZ := by
  rw [coreZ,coreP,Matrix.smul_mul,Matrix.mul_smul,←mat_mul,rp,mat_times]
  norm_num
  module

lemma vac_z : coreP*coreZ = coreZ := by
  have e := congrArg Matrix.conjTranspose z_vac
  simpa only [conjTranspose_mul,projP.herm.eq,z_self] using e

lemma c_plain : Lee.Plain coreC := by
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    using (mat_plain c2).scale (1/2)
lemma z_plain : Lee.Plain coreZ := by
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    using (mat_plain r6).scale (1/6)
lemma p_plain : Lee.Plain coreP := by
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    using (mat_plain p6).scale (1/6)

end Chiral.Tiny
end Magnets
