import Gibbs.Transport.Signal

/-! # Spectator tests with unrestricted norm -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
lemma Moves.product (p : Moves (H := H) j T ρ σ) (a : ρ.Faithful)
    (z : 0 ≤ δ) (q : Precise (H := H) j ρ T U δ) {P B : Op H.Space}
    (x : Letter X P) (i : X ⊆ I) (w : X ⊆ U)
    (v : B.IsHermitian) (c : ∀ Y, Commute B (localOp j Y)) :
    (σ.mean (P*B)).re - (ρ.mean (P*B)).re ≤ δ * ‖B‖ := by
  by_cases h : B = 0
  · simp [h]
  have y : IsSelfAdjoint ((‖B‖:ℂ)⁻¹) := by simp [IsSelfAdjoint]
  have k : ‖(‖B‖:ℂ)⁻¹ • B‖ ≤ 1 := (norm_smul_inv_norm h).le
  have r := p.signal a z q x i w (v.smul y) k (fun A => (c A).smul_left _)
  rw [Matrix.mul_smul,State.mean_smul,State.mean_smul,←Complex.ofReal_inv,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,←mul_sub,inv_mul_le_iff₀ (norm_pos_iff.mpr h),
    mul_comm ‖B‖] at r
  exact r

end Gibbs.Transport
