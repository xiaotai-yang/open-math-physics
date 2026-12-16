import Gibbs.Detector.Separate

/-! # A local estimate linear in the residual norm -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Detector
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op ι →⋆ₐ[ℂ] Op μ}
  {a b c x y δ ε : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}

def Controls (H : Op μ) (σ : State μ) (f : Op ι →⋆ₐ[ℂ] Op μ) (δ : ℝ) :=
  ∀ τ : State μ, wt τ H ≤ δ → ∀ Q : Op ι, Projection Q → wt τ (f Q) ≤ wt σ (f Q) + 1/4

def Approx (f : Op ι →⋆ₐ[ℂ] Op μ) (A : Op μ) (ε : ℝ) :=
  ∃ D : Op ι, D.IsHermitian ∧ ‖f D-A‖ ≤ ε

lemma Controls.local_bound (h : Controls H σ f δ) (p : 0 < δ) (e : Approx f A ε) (ρ : State μ) :
    amp ρ A ≤ δ⁻¹ * amp ρ (H*A) + 8*(amp σ A + ε) := by
  obtain ⟨D,d,u⟩ := e
  have a := (norm_nonneg _).trans u
  have b := nn σ A
  have y := mul_nonneg (inv_pos.mpr p).le (nn ρ (H*A))
  by_contra! n
  have k : 8*(amp σ A + ε) < amp ρ A := by linarith only [n,y]
  have g : 0 < amp ρ A := by linarith only [k,a,b]
  obtain ⟨τ,q⟩ := select g
  have t : amp ρ (H*A) ≤ δ * amp ρ A := (inv_mul_le_iff₀ p).mp (by linarith only [n,a,b])
  obtain ⟨Q,j,z,l⟩ := split_test f d u q k
  linarith only [z,l,h τ (q.energy g t) Q j]

end Gibbs.Detector
