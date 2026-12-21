import ThermalSeparability.Lattice.Volume
import Gibbs.Quantum.Numerical
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# The logarithmic Schatten objective

For a positive definite matrix X and t>0 this is t log Tr X^(1/t).
Only the continuous functional calculus is needed for the logarithm.
We derive first variation from supporting inequalities, with no
differentiation of spectral projections.
-/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A} {t : ℝ}

section
local instance : CStarAlgebra (Op A) where

def lg (X : Op A) : Op A := CFC.log X
def pw (s : ℝ) (X : Op A) := NormedSpace.exp ((s:ℂ) • lg X)
def mass (t : ℝ) (X : Op A) := (pw t⁻¹ X).trace.re
def fee (t : ℝ) (X : Op A) := if 0 < t then t * log (mass t X) else log ‖X‖
def density (t : ℝ) (X : Op A) := (((mass t X)⁻¹:ℝ):ℂ) • pw t⁻¹ X

theorem lg_spec (h : X.IsHermitian) : lg X = hermFn h log := h.cfc_eq _

theorem lg_herm (h : X.IsHermitian) : (lg X).IsHermitian := by
  rw [lg_spec h]
  exact hermFn_isHermitian _ _

theorem lg_cont : ContinuousOn (lg : Op A → Op A) {X | X.PosDef} := by
  have h : ContinuousOn (lg : Op A → Op A) {X | IsSelfAdjoint X ∧ IsUnit X} :=
    CFC.continuousOn_log
  exact h.mono fun _ hX => ⟨hX.1.isSelfAdjoint,hX.isUnit⟩
end

theorem pw_spec (h : X.PosDef) (s : ℝ) :
    pw s X = hermFn h.1 (fun x => x ^ s) := by
  have hs : (s:ℂ) • lg X = hermFn h.1 (fun x => s * log x) := by
    rw [lg_spec h.1,hermFn,hermFn,←Matrix.smul_mul,←Matrix.mul_smul,←diagonal_smul]
    simp only [Complex.ofReal_mul];rfl
  rw [pw,hs,hermFn_exp_eq_normedExp (hermFn_isHermitian _ _),hermFn_comp]
  unfold hermFn
  congr 2
  apply congrArg diagonal
  funext i
  simp only [Function.comp_apply,rpow_def_of_pos (h.eigenvalues_pos i),mul_comm s]

theorem pw_pd (h : X.PosDef) (s : ℝ) : (pw s X).PosDef := by
  rw [pw_spec h]
  exact hermFn_posDef _ fun i => rpow_pos_of_pos (h.eigenvalues_pos i) s

theorem pw_mul (h : X.PosDef) (s t : ℝ) : pw s X * pw t X = pw (s+t) X := by
  rw [pw_spec h,pw_spec h,pw_spec h,hermFn_mul]
  unfold hermFn
  congr 2
  apply congrArg diagonal
  exact funext fun i => congrArg Complex.ofReal (rpow_add (h.eigenvalues_pos i) s t).symm

@[simp] theorem pw_zero (X : Op A) : pw 0 X = 1 := by simp [pw]

theorem pw_one (h : X.PosDef) : pw 1 X = X := by
  simpa only [pw_spec h,rpow_one] using hermFn_eq_spectral h.1

theorem pw_scalar (h : X.PosDef) (s : ℝ) {c : ℝ} (hc : 0 < c) :
    pw s ((c:ℂ) • X) = ((c^s:ℝ):ℂ) • pw s X := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op A)
  have he : lg ((c:ℂ) • X) = lg X + (log c : ℂ) • 1 := by
    rw [lg_spec (posDef_smul_real h hc).1,lg_spec h.1, hermFn_log_smul_pos h hc]
  rw [pw,he,smul_add,smul_smul,add_comm,NormedSpace.exp_add_of_commute
    ((Commute.one_left _).smul_left _),pw]
  have hs (z : ℂ) : NormedSpace.exp (z • (1 : Op A)) = Complex.exp z • (1 : Op A) := by
    rw [←diagonal_one,←diagonal_smul,←diagonal_smul,Matrix.exp_diagonal]
    congr 1
    funext i
    simp [Pi.coe_exp,Complex.exp_eq_exp_ℂ]
  rw [hs,Matrix.smul_mul,one_mul,rpow_def_of_pos hc,Complex.ofReal_exp,Complex.ofReal_mul,
    mul_comm (s:ℂ)]

def frame (h : X.PosDef) (t : ℝ) : Energy A :=
  ⟨h.1.eigenvectorUnitary,h.1.eigenvectorUnitary.property, fun i => -t⁻¹*log (h.1.eigenvalues i)⟩

theorem frame_eq (h : X.PosDef) (t : ℝ) :
    (frame h t).mat = ((-t⁻¹:ℝ):ℂ) • lg X := by
  rw [lg_spec h.1,hermFn,← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]
  unfold Energy.mat frame
  simp only [Complex.ofReal_mul];rfl

theorem power_eq (h : X.PosDef) (t : ℝ) :
    pw t⁻¹ X = NormedSpace.exp (-(frame h t).mat) := by
  rw [frame_eq, Complex.ofReal_neg,neg_smul,pw]
  exact congrArg _ (neg_neg _).symm

theorem mass_eq (h : X.PosDef) (t : ℝ) : mass t X = (frame h t).Z := by
  rw [mass,power_eq h]
  exact congrArg Complex.re (frame h t).partition_mat

theorem fee_zero (X : Op A) : fee 0 X = log ‖X‖ := by simp [fee]

variable [Nonempty A]

def soft (h : X.PosDef) (t : ℝ) : State A := (frame h t).gibbs

theorem mass_pos (h : X.PosDef) (t : ℝ) : 0 < mass t X := by rw [mass_eq h];exact Energy.Z_pos _

theorem soft_mat (h : X.PosDef) (t : ℝ) : (soft h t).mat = density t X := by
  rw [soft,density,mass_eq h,power_eq h,← Energy.boltzmann,Complex.ofReal_inv,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (frame h t).Z_pos.ne')]

theorem soft_faithful (h : X.PosDef) (t : ℝ) : (soft h t).Faithful := (frame h t).faithful

theorem soft_log (h : X.PosDef) (t : ℝ) :
    (soft h t).eval log = (t⁻¹:ℂ) • lg X - (log (mass t X):ℂ) • 1 := by
  rw [soft,Energy.log_matrix, frame_eq, Complex.ofReal_neg,neg_smul,Complex.ofReal_inv,mass_eq h]
  erw [neg_neg]

theorem objective_identity (h : X.PosDef) (ht : 0 < t) (ρ : State A) :
    fee t X = (ρ.mean (lg X)).re + t * S ρ + t * ρ.entropy (soft h t) := by
  rw [fee,if_pos ht,mass_eq h,soft,Energy.entropy_formula,frame_eq,State.mean_smul,
    Complex.re_ofReal_mul,S]
  field_simp
  ring

theorem objective_le (h : X.PosDef) (ht : 0 < t) (ρ : State A) :
    (ρ.mean (lg X)).re + t * S ρ ≤ fee t X := by
  rw [objective_identity h ht ρ]
  exact le_add_of_nonneg_right (mul_nonneg ht.le (ρ.entropy_nonneg _ (soft_faithful _ _)))

theorem soft_objective (h : X.PosDef) (ht : 0 < t) :
    fee t X = ((soft h t).mean (lg X)).re + t * S (soft h t) := by
  rw [objective_identity h ht (soft h t),State.entropy_self,mul_zero,add_zero]

end ThermalSeparability.Powers
