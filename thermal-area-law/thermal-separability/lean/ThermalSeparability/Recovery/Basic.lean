import ThermalSeparability.Recovery.Purification
import ThermalSeparability.Signed.Convert

/-!
# Trace distance under the operations used in recovery

We use the full trace norm, and all labels have explicit finite bases.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {A B G R W : Type} [Fintype A] [Fintype B] [Fintype G] [Fintype R] [Fintype W]
  [DecidableEq A] [DecidableEq B] [DecidableEq G] [DecidableEq R] [DecidableEq W]

def dist₁ (ρ σ : State A) := trNorm (ρ.mat - σ.mat)

namespace dist₁

@[simp] theorem self (ρ : State A) : dist₁ ρ ρ = 0 :=
  (trNorm_eq_zero_iff _).mpr (sub_self _)

theorem nonneg (ρ σ : State A) : 0 ≤ dist₁ ρ σ := trNorm_nonneg _
theorem symm (ρ σ : State A) : dist₁ ρ σ = dist₁ σ ρ := tr_reverse _ _
theorem triangle (ρ σ τ : State A) :
    dist₁ ρ τ ≤ dist₁ ρ σ + dist₁ σ τ := tr_triangle _ _ _

theorem relabel (ρ σ : State A) (e : B ≃ A) : dist₁ (ρ.relabel e) (σ.relabel e) = dist₁ ρ σ := by
  simp only [dist₁,State.relabel_mat]
  change trNorm ((ρ.mat-σ.mat).submatrix e e) = _
  rw [←sx_one,sx_relabel,sx_one]

theorem left_le (ρ σ : State (A × B)) : dist₁ (left ρ) (left σ) ≤ dist₁ ρ σ := by
  have h : (left ρ).mat - (left σ).mat = matPtrace2 (ρ.mat - σ.mat) := by
    rw [left_mat,left_mat]
    ext i j : 1
    simp [matPtrace2,Finset.sum_sub_distrib]
  rw [dist₁,h]
  exact ptr2_trace_bound (ρ.psd.1.sub σ.psd.1)

theorem right_le (ρ σ : State (A × B)) : dist₁ (right ρ) (right σ) ≤ dist₁ ρ σ := by
  rw [dist₁,right_mat,right_mat,←ptr_sub]
  exact ptr_trace_bound (ρ.psd.1.sub σ.psd.1)

theorem pairLeft_le (ρ σ : State (A × B × G)) :
    dist₁ (pairLeft ρ) (pairLeft σ) ≤ dist₁ ρ σ :=
  (left_le _ _).trans_eq (relabel _ _ _)

theorem pairRight_le (ρ σ : State (A × B × G)) :
    dist₁ (pairRight ρ) (pairRight σ) ≤ dist₁ ρ σ :=
  (pairLeft_le _ _).trans_eq (relabel _ _ _)

theorem rim_le (ρ σ : State ((A × B) × G)) :
    dist₁ (rimState ρ) (rimState σ) ≤ dist₁ ρ σ :=
  (left_le _ _).trans_eq (relabel _ _ _)

theorem via_le (ρ σ : State A) {V : Matrix B A ℂ} (hv : Vᴴ*V = 1) :
    dist₁ (via ρ hv) (via σ hv) ≤ dist₁ ρ σ := by
  have e : Vᴴ * Vᴴᴴ ≤ 1 := by rw [conjTranspose_conjTranspose,hv]
  have he := compress_contraction e (ρ.psd.1.sub σ.psd.1)
  rwa [conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,
    ←via_mat ρ hv,←via_mat σ hv] at he

theorem mean (ρ σ : State A) {M : Op A} (hm : ‖M‖ ≤ 1) :
    (ρ.mean M).re - (σ.mean M).re ≤ dist₁ ρ σ := by
  letI := nonempty_state ρ
  rw [← eval_mean,←eval_mean,← map_sub]
  exact (abs_le.mp (tr_pair_le _ hm)).2

end dist₁

theorem hs_triangle {I J : Type} [Fintype I] [Fintype J]
    (X Y Z : Matrix I J ℂ) :
    matHsNorm (X-Z) ≤ matHsNorm (X-Y) + matHsNorm (Y-Z) := by
  apply le_of_sq_le_sq _ (add_nonneg (matHsNorm_nonneg _) (matHsNorm_nonneg _))
  have h := norm_trace_mul_le_hsNorm (X-Y)ᴴ (Z-Y)
  rw [matHsNorm_conjTranspose] at h
  have he : matHsNorm (Z-Y) = matHsNorm (Y-Z) := by
    simp only [matHsNorm,matHsNormSq_eq_sum,Matrix.sub_apply,norm_sub_rev (Z _ _) (Y _ _)]
  rw [show X-Z = (X-Y)-(Z-Y) by abel,hs_diff,he]
  rw [he] at h
  nlinarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1]

end ThermalSeparability
