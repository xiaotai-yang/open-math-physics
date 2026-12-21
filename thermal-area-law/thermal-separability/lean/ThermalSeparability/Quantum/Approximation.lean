import ThermalSeparability.Quantum.Processing
import JointAreaLaws.Regularize

/-!
# Faithful approximation in a fixed tensor product

The regularization mixes with the normalized identity. Each subsystem
has the same mixing parameter, which is important in limits of
information differences.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B]

theorem regular_faithful (ρ : State A) (n : ℕ) :
    (regular ρ n).Faithful := fun i => (mix_pd ρ n).eigenvalues_pos i

theorem regular_left (ρ : State (A × B)) (n : ℕ) :
    (left (regular ρ n)).mat = (regular (left ρ) n).mat := by
  rw [left_mat,regular_mat,regular_mat,mix,mix,left_mat,matPtrace2_add,
    matPtrace2_smul,matPtrace2_smul,matPtrace2_one,smul_smul,Fintype.card_prod]
  congr 2
  push_cast
  field_simp

theorem regular_right (ρ : State (A × B)) (n : ℕ) :
    (right (regular ρ n)).mat = (regular (right ρ) n).mat := by
  rw [right_mat,regular_mat,regular_mat,mix,mix,right_mat,matPtrace1_add,
    matPtrace1_smul,matPtrace1_smul,matPtrace1_one,smul_smul,Fintype.card_prod]
  congr 2
  push_cast
  field_simp

theorem regular_rename (ρ : State A) (e : B ≃ A) (n : ℕ) :
    ((regular ρ n).relabel e).mat = (regular (ρ.relabel e) n).mat := by
  simp only [State.relabel_mat,regular_mat,mix,submatrix_add,Pi.add_apply,
    submatrix_smul,Pi.smul_apply,submatrix_one_equiv,Fintype.card_congr e]

theorem regular_matrix (ρ : State A) :
    Tendsto (fun n => (regular ρ n).mat) atTop (𝓝 ρ.mat) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  have hc : Continuous (fun t : ℝ =>
      (((1-t:ℝ):ℂ) • ρ.mat + ((t / (Fintype.card A:ℝ):ℝ):ℂ) • (1:Op A))) := by
    fun_prop
  simpa [regular_mat,mix,Function.comp_def] using (hc.tendsto 0).comp h

theorem regular_info (ρ : State (A × B)) :
    Tendsto (fun n => mutualInfo (regular ρ n)) atTop (𝓝 (mutualInfo ρ)) := by
  have h₁ : Tendsto (fun n => S (left (regular ρ n))) atTop (𝓝 (S (left ρ))) :=
    (regular_entropy _).congr fun n => S_congr (regular_left ρ n).symm
  have h₂ : Tendsto (fun n => S (right (regular ρ n))) atTop (𝓝 (S (right ρ))) :=
    (regular_entropy _).congr fun n => S_congr (regular_right ρ n).symm
  exact (h₁.add h₂).sub (regular_entropy ρ)

theorem regular_test (ρ : State A) (f : Op A →ₗ[ℝ] ℝ) :
    Tendsto (fun n => f (regular ρ n).mat) atTop (𝓝 (f ρ.mat)) :=
  (f.continuous_of_finiteDimensional.tendsto _).comp (regular_matrix ρ)

end ThermalSeparability
