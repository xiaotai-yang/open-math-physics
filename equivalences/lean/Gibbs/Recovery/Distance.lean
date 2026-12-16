import Gibbs.Recovery.Subsystem

/-! # Trace distance from aligned rectangular amplitudes -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
open CkgGap
variable {U : Op μ} {A B : Matrix κ μ ℂ}

omit [DecidableEq μ] [DecidableEq κ] in
lemma hs_one (a : trace (Aᴴ*A) = 1) : matHsNorm A = 1 := by
  rw [matHsNorm,matHsNormSq,matInner,a,Complex.one_re,Real.sqrt_one]

omit [DecidableEq μ] [DecidableEq κ] in
lemma hs_distance (a : trace (Aᴴ*A) = 1) (b : trace (Bᴴ*B) = 1) :
    matHsNorm (A-B) = Real.sqrt (2-2*(trace (Aᴴ*B)).re) := by
  rw [matHsNorm,matHsNormSq,matInner,conjTranspose_sub,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub,a,b]
  have u : trace (Bᴴ*A) = star (trace (Aᴴ*B)) := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [u,Complex.star_def,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.conj_re,
    Complex.one_re]
  congr 1
  ring

omit [DecidableEq κ] in
lemma hs_test (u : U ∈ Matrix.unitaryGroup μ ℂ) (A B : Matrix κ μ ℂ) :
    ‖trace (U * (Aᴴ * B))‖ ≤ matHsNorm A * matHsNorm B := by
  rw [trace_mul_comm,Matrix.mul_assoc]
  exact (norm_trace_mul_le_hsNorm _ _).trans
    (le_of_eq (by rw [matHsNorm_conjTranspose,matHsNorm_mul_unitary_right u]))

omit [DecidableEq κ] in
theorem amplitude_distance [Nonempty μ] (a : trace (Aᴴ*A) = 1) (b : trace (Bᴴ*B) = 1) :
    trNorm (Aᴴ*A - Bᴴ*B) ≤ 2*Real.sqrt (2-2*(trace (Aᴴ*B)).re) := by
  apply trNorm_le_of_forall_unitary
  intro U u
  have q : Aᴴ*A - Bᴴ*B = (A-B)ᴴ * A + Bᴴ * (A-B) := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [q,Matrix.mul_add,trace_add]
  apply (norm_add_le _ _).trans
  exact (add_le_add (hs_test u _ _) (hs_test u _ _)).trans (by
    rw [hs_one a,hs_one b,hs_distance a b,one_mul,mul_one,← two_mul])

def stack (X Y : Op μ) := column (fun i : Bool => if i then Y else X)

omit [DecidableEq μ] in
lemma stack_product (X Y Z T : Op μ) :
    (stack X Y)ᴴ * stack Z T = Xᴴ * Z + Yᴴ * T := by
  rw [stack,stack,column_product]
  simp [add_comm]

end Gibbs.Recovery
