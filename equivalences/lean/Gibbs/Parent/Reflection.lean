import Gibbs.Parent.Matrix

/-! # The partner of each jump is the adjoint at the reflected frequency -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}

def evolved (D : Energy μ) (P : Op μ) (t u : ℝ) := D.rotate t (jump D P u)
def partner (D : Energy μ) (P : Op μ) (t u : ℝ) :=
  D.rotate t (D.slide (1/2) (jump D P u))

lemma jump_sum (D : Energy μ) (P : Op μ) (u : ℝ) :
    jump D P u = ∑ i, (amplitude u (D.freq i):ℂ) • D.piece i P := by
  simp only [jump,band,accepted,Finset.smul_sum,smul_smul,Complex.ofReal_mul]

lemma jump_slide (D : Energy μ) (P : Op μ) (u : ℝ) :
    D.slide (1/2) (jump D P u) =
      ∑ i, (amplitude u (D.freq i):ℂ) • (half (D.freq i) • D.piece i P) := by
  rw [jump_sum,Energy.slide_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Energy.slide,Matrix.mul_smul,Matrix.smul_mul,Energy.power_piece,
    show 1/2*D.freq i = D.freq i/2 by ring]
  rfl

lemma partner_eq (D : Energy μ) (p : P.IsHermitian) (t u : ℝ) :
    partner D P t u = (evolved D P t (-1-u))ᴴ := by
  rw [partner,evolved,Regularization.rotate_adj,jump_slide,jump_sum,conjTranspose_sum]
  congr 1
  rw [←(Equiv.prodComm μ μ).sum_comp
    (fun i => ((amplitude (-1-u) (D.freq i):ℂ) • D.piece i P)ᴴ)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.prodComm_apply,swap_piece D p,swap_freq,reflect_amplitude,conjTranspose_smul,
    Complex.star_def,map_mul,Complex.conj_ofReal,conjTranspose_conjTranspose,half,smul_smul,
    Complex.ofReal_mul,mul_comm]

lemma evolved_eq (D : Energy μ) (P : Op μ) (t u : ℝ) :
    evolved D P t u = vector D.freq (fun i => D.piece i P) t u := by
  rw [evolved,jump_sum,Energy.rotate_sum,vector]
  exact sum_congr rfl fun i _ => by rw [Energy.rotate_scalar,Energy.rotate_piece,smul_smul]

lemma partner_modes (D : Energy μ) (P : Op μ) (t u : ℝ) :
    partner D P t u = vector D.freq (fun i => half (D.freq i) • D.piece i P) t u := by
  rw [partner,jump_slide,Energy.rotate_sum,vector]
  exact sum_congr rfl fun i _ => by
    rw [Energy.rotate_scalar,Energy.rotate_scalar,Energy.rotate_piece,smul_smul,smul_smul,
      smul_smul,mul_assoc,mul_comm (half _),mul_assoc]

end Parent
end Gibbs
