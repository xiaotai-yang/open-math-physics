import Gibbs.Recovery.Contraction

/-! # Trace distance on possibly singular systems, with all dimension factors explicit -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open CkgGap
namespace Double
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ τ : State μ} {δ ε : ℝ}

def Within (ρ σ : State μ) (δ : ℝ) : Prop :=
  trNorm (ρ.mat - σ.mat) ≤ δ

lemma Within.symm (h : Within ρ σ δ) : Within σ ρ δ := by
  simp only [Within,← State.tests_iff] at *
  intro X
  rw [norm_sub_rev]
  exact h _

lemma Within.trans (h : Within ρ σ δ) (p : Within σ τ ε) : Within ρ τ (δ+ε) := by
  simp only [Within,← State.tests_iff] at *
  intro X
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (σ.mean X) _).trans (add_le_add (h X) (p X))

lemma Within.relax (h : Within ρ σ δ) (p : δ ≤ ε) : Within ρ σ ε := le_trans h p

lemma Within.restrict (h : Within ρ σ δ) (e : Op κ →⋆ₐ[ℂ] Op μ) :
    Within (ρ.onAlgebra e) (σ.onAlgebra e) δ :=
  (state_contraction (T := fun ω => ω.onAlgebra e)
    (fun A => ⟨e A,fun ω => ω.onAlgebra_mean e A⟩) ρ σ).trans h

lemma Within.tests (h : Within ρ σ δ) (A : Op μ) :
    ‖ρ.mean A - σ.mean A‖ ≤ δ * ‖A‖ := (ρ.tests_iff σ).mpr h A

lemma Within.root (h : Within ρ σ δ) :
    matHsNorm (ρ.eval Real.sqrt - σ.eval Real.sqrt) ≤ Real.sqrt δ :=
  Real.sqrt_le_sqrt (ρ.sqrt_distance σ h.tests)

lemma Within.refl (ρ : State μ) : Within ρ ρ 0 := by
  rw [Within,← State.tests_iff]
  simp

lemma within_of (v : ∀ A, ρ.mean A = σ.mean A) : Within ρ σ 0 := by
  rw [Within,← State.tests_iff]
  simp [v]

lemma Within.nonneg (h : Within ρ σ δ) : 0 ≤ δ :=
  (trNorm_nonneg _).trans h

end Double
end Gibbs
