import Gibbs.Recovery.Layer
import Gibbs.Quantum.Numerical

/-! # Contractivity and localization of recovered tests -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
open CkgGap

lemma state_contraction {T : State κ → State μ}
    (h : ∀ A : Op μ, ∃ B : Op κ, ∀ σ, (T σ).mean A = σ.mean B)
    (ρ σ : State κ) : trNorm ((T ρ).mat - (T σ).mat) ≤ trNorm (ρ.mat-σ.mat) := by
  apply distance_tests
  intro A a p
  obtain ⟨B,b⟩ := h A
  have e : B.IsHermitian := by
    apply State.separates
    intro τ
    rw [State.mean_star,← b,← State.mean_star,a.eq]
  have k := norm_of_hermitian_tests e zero_le_one fun τ => by
    rw [← b]
    exact ((T τ).mean_bound A).trans p
  rw [b,b]
  exact ((ρ.tests_iff σ).mpr le_rfl B).trans
    (mul_le_of_le_one_right (trNorm_nonneg _) k)

namespace Channel
variable {f : Op κ →⋆ₐ[ℂ] Op μ} {j : Op ι →⋆ₐ[ℂ] Op κ}
  {X Y W : Op μ} {σ : State κ}
variable (P : Channel j f)

def pull (B : Op μ) :=
  compress f (P.W * B * P.Wᴴ + P.V * B * P.Vᴴ)

lemma adjoint (A : Op κ) (B : Op μ) :
    trace (A * P.pull B) = trace (P.map A * B) := by
  rw [trace_mul_comm,pull,compress_trace,formula,Matrix.add_mul,Matrix.add_mul,trace_add,trace_add]
  have q (W : Op μ) : trace (W * B * Wᴴ * f A) = trace (Wᴴ * f A * W * B) := by
    rw [Matrix.mul_assoc (W*B),trace_mul_comm (W*B),Matrix.mul_assoc _ W B]
  rw [q,q]

lemma send_mean (σ : State κ) (B : Op μ) :
    (P.send σ).mean B = σ.mean (P.pull B) := by rw [State.mean,State.mean,adjoint,sent]

theorem contract (ρ σ : State κ) :
    trNorm ((P.send ρ).mat - (P.send σ).mat) ≤ trNorm (ρ.mat-σ.mat) :=
  state_contraction (fun A => ⟨P.pull A,fun τ => P.send_mean τ A⟩) ρ σ

lemma pull_commutes {B : Op μ} {A : Op ι} (e : Commute B (f (j A))) :
    Commute (P.pull B) (j A) :=
  compress_commutes f ((((P.first A).mul_left e).mul_left (P.first.star A)).add_left
    (((P.second A).mul_left e).mul_left (P.second.star A)))

lemma pull_kept (A : Op ι) : P.pull (f (j A)) = j A := by
  apply trace_identifies
  intro B
  rw [trace_mul_comm,adjoint,preserves,trace_mul_comm]

end Channel
end Gibbs.Recovery
