import Gibbs.Remote.Coefficient
import Gibbs.Quantum.Numerical

/-! # Varying the filling state at the exact trace-norm cost -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable (e : Op ι →⋆ₐ[ℂ] Op μ) (ρ : State μ) (σ τ : State ι) (A : Op μ)

lemma sum_mean {α : Type*} {s : Finset α} (X : α → Op μ) :
    ρ.mean (∑ i ∈ s, X i) = ∑ i ∈ s, ρ.mean (X i) := map_sum ρ.meanMap X s

def slice : Op ι := Matrix.of fun i j => ρ.mean (entry e A i j)

lemma slice_eq :
    slice e ρ A = ∑ i, ∑ j, ρ.mean (entry e A i j) • Matrix.single i j 1 := by
  conv => lhs; rw [matrix_eq_sum_single (slice e ρ A)]
  simp only [Matrix.smul_single,smul_eq_mul,mul_one]
  rfl

lemma reset_slice : ρ.mean (reset e σ A) = σ.mean (slice e ρ A) := by
  conv => lhs; rw [entries e A]
  simp only [reset_sum,reset_product _ _ _ (entry_commutes _ _ _ _),slice_eq,sum_mean,
    State.mean_smul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

lemma slice_hermitian {A : Op μ} (h : A.IsHermitian) : (slice e ρ A).IsHermitian := by
  ext i j : 1
  simp only [slice,conjTranspose_apply,of_apply,← State.mean_star,entry_star,h.eq]

lemma slice_norm {A : Op μ} (h : A.IsHermitian) : ‖slice e ρ A‖ ≤ ‖A‖ := by
  letI := ρ.has_index
  apply norm_of_hermitian_tests (slice_hermitian e ρ h) (norm_nonneg _)
  intro σ
  rw [← reset_slice]
  exact (ρ.mean_bound _).trans (reset_norm e σ _)

lemma reset_change {A : Op μ} {δ : ℝ} (h : A.IsHermitian)
    (p : CkgGap.trNorm (σ.mat - τ.mat) ≤ δ) :
    ‖ρ.mean (reset e σ A) - ρ.mean (reset e τ A)‖ ≤ δ * ‖A‖ := by
  rw [reset_slice,reset_slice]
  exact ((σ.tests_iff τ).mpr p _).trans
    (mul_le_mul_of_nonneg_left (slice_norm e ρ h) ((CkgGap.trNorm_nonneg _).trans p))

lemma reset_hermitian {A : Op μ} (h : A.IsHermitian) : (reset e σ A).IsHermitian := by
  simp only [IsHermitian,reset,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
    h.eq,Matrix.mul_assoc]

lemma reset_embed (f : Op μ →⋆ₐ[ℂ] Op κ) :
    reset (f.comp e) σ (f A) = f (reset e σ A) := by
  simp only [reset,map_sum,map_mul,embed_star,StarAlgHom.comp_apply]

end Remote
end Gibbs
