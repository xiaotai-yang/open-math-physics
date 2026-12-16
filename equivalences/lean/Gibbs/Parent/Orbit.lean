import Gibbs.Parent.Comparison

/-! # Uniform comparison of a Gaussian-filtered orbit at every frequency -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {Q : Op κ} {r : ℝ}
open Alignment

def path (D : Energy μ) (P : Op μ) (t u s : ℝ) :=
  D.rotate t (integrandBand D P u s)

lemma path_int (D : Energy μ) (P : Op μ) (t u : ℝ) : Integrable (path D P t u) :=
  (flow (ham 1 D.mat) t).integrable_comp (band_int D P u)

lemma path_rep (D : Energy μ) (P : Op μ) (t u : ℝ) :
    evolved D P t u = (accept u:ℂ) • (base:ℂ) • ∫ s, path D P t u s := by
  rw [evolved,jump,band_formula,Energy.rotate_scalar,Energy.rotate_scalar]
  have g := (flow (ham 1 D.mat) t).integral_comp_comm (band_int D P u)
  exact congrArg (fun A => (accept u:ℂ) • (base:ℂ) • A) g.symm

lemma Orbit.path_close (a : Orbit F D P H Q b) (p : 0 ≤ b) (t u s : ℝ) :
    ‖F (path D P t u s)-path H Q t u s‖ ≤ b * exp |t| * gauss s := by
  rw [path,path,integrandBand,integrandBand,Energy.rotate_scalar,Energy.rotate_scalar,
    Energy.rotate_add,Energy.rotate_add,map_smul,←smul_sub,norm_smul,norm_mul,phase_norm,
    Complex.norm_real,Real.norm_of_nonneg (CKG.density_pos s).le,mul_one]
  apply (mul_le_mul_of_nonneg_left (a _) (CKG.density_pos _).le).trans
  rw [mul_left_comm, mul_assoc b]
  exact mul_le_mul_of_nonneg_left (weight_gauss s t) p

lemma accept_le (u : ℝ) : accept u ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_right _ _)) zero_le_two)

lemma Orbit.close (a : Orbit F D P H Q b) (p : 0 ≤ b) (t u : ℝ) :
    ‖F (evolved D P t u) - evolved H Q t u‖ ≤ multiplier * b * exp |t| := by
  rw [path_rep,path_rep,map_smul,map_smul,←smul_sub,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (accept_pos _).le]
  apply (mul_le_of_le_one_left (norm_nonneg _) (accept_le _)).trans
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg base_pos.le]
  refine (mul_le_mul_of_nonneg_left
    (compare_integrals F (path_int D P t u) (path_int H Q t u) gauss_int
      (a.path_close p t u)) base_pos.le).trans_eq ?_
  unfold multiplier
  ring

end Parent
end Gibbs
