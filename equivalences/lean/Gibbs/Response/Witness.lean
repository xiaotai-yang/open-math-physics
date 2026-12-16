import Gibbs.Response.Line
import Gibbs.Interfaces.Trace

/-! # Hermitian contractions attaining the full trace discrepancy -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Response
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ W t : ℝ} {D K : Energy μ}
variable [Nonempty μ]
variable {x y : Site d} {U V : Region d} {i : I ⊆ Λ}
variable {Y : Fields Λ I ℓ}

open CkgGap

lemma witness (ρ σ : State μ) :
    ∃ X : Op μ, X.IsHermitian ∧ ‖X‖ ≤ 1 ∧
      (ρ.mean X).re - (σ.mean X).re = trNorm (ρ.mat-σ.mat) := by
  let A := ρ.mat-σ.mat
  have a : A.IsHermitian := ρ.psd.isHermitian.sub σ.psd.isHermitian
  obtain ⟨U,u,_,p⟩ := exists_polar_decomp A
  have w : ‖U‖ = 1 := opNorm_unitary u
  have v : ‖Uᴴ‖ = 1 := (norm_star U).trans w
  have g : trace (Uᴴ*A) = (trNorm A:ℂ) := by rw [← p,trNorm_eq_trace_matAbs]
  have l : trace (U*A) = (trNorm A:ℂ) := by
    have b := congrArg star g
    rw [← trace_conjTranspose,conjTranspose_mul,a.eq,conjTranspose_conjTranspose,
      trace_mul_comm,Complex.star_def,Complex.conj_ofReal] at b
    exact b
  refine ⟨(2:ℂ)⁻¹ • (U+Uᴴ), by simp [IsHermitian,add_comm],?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_ofNat]
    linarith [norm_add_le U Uᴴ]
  rw [← Complex.sub_re,State.mean_sub_eq,Matrix.smul_mul,Matrix.add_mul,trace_smul,
    trace_add,smul_eq_mul,l,g,← two_mul,
    inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0),Complex.ofReal_re]

end Gibbs.Response
