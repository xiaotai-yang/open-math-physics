import JointAreaLaws.Perturb.Flow

/-! Normalized complex evolution with a real partition scale. This convention keeps the thermal and Hamiltonian-time perturbations separate. -/
noncomputable section
namespace JointAreaLaws.Perturb
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {u t s r : ℝ} {E F : Energy X}

def gen (E : Energy X) (z : ℂ) := (-z) • E.mat +
  ((-(log E.Z * z.re):ℝ):ℂ) • (1:Op X)
def flow (E : Energy X) (z : ℂ) := NormedSpace.exp (gen E z)

omit [Nonempty X] in
theorem path_gen (E : Energy X) (z : ℂ) (t : ℝ) :
    path (gen E z) t = (exp (-(log E.Z * (t*z.re))):ℂ) • heat E (t*z) := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op X)
  let a := -(log E.Z * (t*z.re))
  let M := (-(t*z)) • E.mat
  have he : t • gen E z = M + (a:ℂ) • (1:Op X) := by
    rw [show t • gen E z = (t:ℂ) • gen E z by ext; simp [Complex.real_smul]]
    unfold gen M a
    rw [smul_add,smul_smul,smul_smul,mul_neg]
    push_cast
    congr 2;ring
  have hc : Commute M ((a:ℂ) • (1:Op X)) := by
    exact (Commute.one_right M).smul_right _
  have hv := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Op X) (a:ℂ)
  rw [← Complex.exp_eq_exp_ℂ,← Complex.ofReal_exp,Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one] at hv
  rw [path,he,NormedSpace.exp_add_of_commute hc]
  erw [← hv,Matrix.mul_smul,mul_one]
  rfl

omit [Nonempty X] in
theorem flow_eq (E : Energy X) (z : ℂ) :
    flow E z = (exp (-(log E.Z * z.re)):ℂ) • heat E z := by
  have he := path_gen E z 1
  unfold path at he
  erw [one_smul ℝ _] at he
  simpa [flow] using he

theorem flow_bound (E : Energy X) {z : ℂ} (hz : 0 ≤ z.re) (t : ℝ) (ht : 0 ≤ t) :
    sx (t*z.re) (path (gen E z) t) ≤ 1 := by
  have he := heat_bound E (z := t*z) (by simpa [Complex.mul_re] using mul_nonneg ht hz)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  rw [path_gen,sx_smul (by positivity),Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
    exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  exact he

theorem flow_half (E : Energy X) : flow E (1/2) = cp E.gibbs (1/2) := by
  rw [flow_eq,cp_from_heat,Complex.ofReal_exp]
  norm_num

theorem flow_word (E : Energy X) {z : ℂ} (hz : z.re = 1/4) (V : Op X) :
    flow E z * V * (flow E z)ᴴ = Rates.exactWord E z V := by
  rw [Rates.exactWord,cp_from_heat,Rates.phase_cancel E hz,flow_eq,hz,conjTranspose_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,
    Complex.conj_ofReal,← Complex.ofReal_mul,← exp_add,Rates.normed,Rates.scalar]
  rw [show -(log E.Z * (1/4)) + -(log E.Z * (1/4)) = -(log E.Z/2) by ring]

theorem quarter (E : Energy X) {z : ℂ} (hz : z.re = 1/4) : sx (1/4) (flow E z) ≤ 1 := by
  have he := flow_bound E (z := z) (by linarith) 1 zero_le_one
  unfold path at he
  erw [one_smul ℝ _] at he
  rw [one_mul,hz] at he
  exact he


end JointAreaLaws.Perturb
