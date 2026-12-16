import Gibbs.Regularization.Mixture

/-! # Two explicit columns give a coisometry without a minimality assumption -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
namespace Regularization

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}

def major (ε : ℝ) (Y : Op μ) := (sqrt (1-ε):ℂ) • Y
def minor (ε : ℝ) (τ : State μ) := (sqrt ε:ℂ) • τ.eval sqrt
def arm (ρ : State μ) (A : Op μ) := ρ.spectrumLog.power (-(1/2))*A

lemma unpack (p : ρ.Faithful) (A : Op μ) : ρ.eval sqrt * arm ρ A = A := by
  rw [arm,←Matrix.mul_assoc,root_inv p,one_mul]

lemma repack (p : ρ.Faithful) (A : Op μ) : (arm ρ A)ᴴ * ρ.eval sqrt = Aᴴ := by
  simpa only [conjTranspose_mul,ρ.sqrt_hermitian.eq] using congrArg Matrix.conjTranspose
    (unpack p A)

omit [DecidableEq μ] in
lemma scalar_both (h : 0 ≤ t) (A B : Op μ) :
    ((sqrt t:ℂ) • A) * B * ((sqrt t:ℂ) • A)ᴴ = (t:ℂ) • (A*B*Aᴴ) := by
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,←Complex.ofReal_mul,Real.mul_self_sqrt h]

lemma scalar_same (h : 0 ≤ t) (A : Op μ) :
    ((sqrt t:ℂ) • A) * ((sqrt t:ℂ) • A)ᴴ = (t:ℂ) • (A*Aᴴ) := by
  simpa only [mul_one] using scalar_both h A 1

lemma Mix.purification (m : Mix Y τ ρ ε) :
    major ε Y*(major ε Y)ᴴ + minor ε τ*(minor ε τ)ᴴ = ρ.mat := by
  rw [major,minor,scalar_same (sub_nonneg.mpr m.small),scalar_same m.pos.le,
    τ.sqrt_hermitian.eq,τ.sqrt_square,←m.eq]

lemma arm_square (ρ : State μ) (A : Op μ) :
    arm ρ A*(arm ρ A)ᴴ =
      ρ.spectrumLog.power (-(1/2)) * (A*Aᴴ) * (ρ.spectrumLog.power (-(1/2)))ᴴ := by
  rw [arm,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma Mix.frame (m : Mix Y τ ρ ε) :
    arm ρ (major ε Y) * (arm ρ (major ε Y))ᴴ +
      arm ρ (minor ε τ) * (arm ρ (minor ε τ))ᴴ = 1 := by
  rw [arm_square,arm_square,←Matrix.add_mul,←Matrix.mul_add,m.purification,whiten m.full]

lemma Mix.reverse (m : Mix Y τ ρ ε) :
    major ε Y * (arm ρ (major ε Y))ᴴ + minor ε τ * (arm ρ (minor ε τ))ᴴ = ρ.eval sqrt := by
  have e := congrArg (fun B => ρ.eval sqrt * B) m.frame
  dsimp only at e
  rwa [Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,unpack m.full,unpack m.full,mul_one] at e

end Regularization
end Gibbs
