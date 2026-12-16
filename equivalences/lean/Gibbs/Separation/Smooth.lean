import Gibbs.Contraction.Theorem
import Gibbs.Planar.Witness

/-! # A regularized score replaces spectral truncation and two cutoff tests -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Separation
open Contraction Recovery Planar
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ : ℝ}

/-- P is δ/(1+δ−X) on the full spectrum, even when 1 is an eigenvalue. -/
lemma smooth (h : X.IsHermitian) (b : ‖X‖ ≤ 1) (p : 0 < δ) :
    ∃ P : Op μ, Effect P ∧ Commute P X ∧ P - X*P = (δ:ℂ) • (1-P) := by
  let D := Energy.ofHermitian X h
  have e : D.mat = X := Energy.ofHermitian_mat _ _
  have lo (i : μ) : D.E i ≤ 1 :=
    (le_abs_self _).trans ((D.energy_bound i).trans (e ▸ b : ‖D.mat‖ ≤ 1))
  let y := fun i => δ/(δ+(1-D.E i))
  have q (i) := add_pos_of_pos_of_nonneg p (sub_nonneg.mpr (lo i))
  have w (i) : 0 ≤ y i := div_nonneg p.le (q i).le
  have g (i) : |y i| ≤ 1 := by
    rw [abs_of_nonneg (w i)]
    exact (div_le_one (q i)).mpr (by linarith [lo i])
  have l (i) : y i - D.E i*y i = δ*(1-y i) := by
    have z := q i
    unfold y
    field_simp
    ring
  rw [← e]
  refine ⟨diagTest D y,⟨diag_psd D y w,diag_bound D y g⟩,diag_comm D y,?_⟩
  apply D.toBasis_injective
  rw [Energy.toBasis_sub,Energy.toBasis_mul,Energy.toBasis_mat,basis_test,
    diagonal_mul_diagonal,Energy.toBasis_smul,Energy.toBasis_sub,basis_test,
    Energy.toBasis_one,diagonal_sub,← diagonal_one,diagonal_sub,← diagonal_smul]
  congr 1
  funext i
  simpa [smul_eq_mul] using congrArg Complex.ofReal (l i)

end Gibbs.Separation
