import Gibbs.Rows.Balance

/-! # The adjoint square of a modular residual -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

def residual (ν : ℝ) (A Y : Op μ) := A*Y - half ν • (Y*A)
def adj (ν : ℝ) (A B : Op μ) := Aᴴ*B - half ν • (B*Aᴴ)

omit [DecidableEq μ] in
lemma adjoint (ν : ℝ) (A Y B : Op μ) :
    pairing (residual ν A Y) B = pairing Y (adj ν A B) := by
  simp only [pairing,residual,adj,conjTranspose_sub,conjTranspose_mul,conjTranspose_smul,
    half_star,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,trace_sub,
    trace_smul,Matrix.mul_assoc]
  rw [trace_mul_comm Aᴴ (Yᴴ * B),Matrix.mul_assoc]

def first (ν ω : ℝ) (A B Y : Op μ) :=
  kernelC ν ω • (Aᴴ*B*Y - half ω • (Aᴴ*Y*B))

def second (ν ω : ℝ) (A B Y : Op μ) :=
  kernelC ν ω • (half ν • (half ω • (Y*B*Aᴴ) - B*Y*Aᴴ))

def transformed (ν ω : ℝ) (A B Y : Op μ) :=
  kernelC ν ω • (Aᴴ*B*Y) + kernelC ν ω • (Y*(Aᴴ*B)) - gainC ν ω • (Aᴴ*Y*B)

omit [DecidableEq μ] in
lemma expand (ν ω : ℝ) (A B Y : Op μ) :
    kernelC ν ω • adj ν A (residual ω B Y) = first ν ω A B Y + second ν ω A B Y := by
  simp only [adj,residual,first,second,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_assoc,smul_sub]
  abel

omit [DecidableEq μ] in
lemma reflect_second (ν ω : ℝ) (A B Y : Op μ) :
    second (-ω) (-ν) Bᴴ Aᴴ Y =
      kernelC ν ω • (Y*(Aᴴ*B) - half ν • (Aᴴ*Y*B)) := by
  rw [second,reflect,conjTranspose_conjTranspose,Matrix.mul_assoc Y,smul_smul,
    mul_assoc _ (half ω) (half (-ω)),half_cancel,mul_one,smul_sub,smul_smul,
    mul_assoc,half_cancel,mul_one,smul_sub,smul_smul]

omit [DecidableEq μ] in
lemma assemble (ν ω : ℝ) (A B Y : Op μ) :
    first ν ω A B Y + second (-ω) (-ν) Bᴴ Aᴴ Y = transformed ν ω A B Y := by
  rw [reflect_second,transformed,first,←gain_from_pair,mul_add]
  simp only [smul_sub,add_smul,smul_smul]
  abel

end Rows
end Gibbs
