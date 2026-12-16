import Gibbs.Separation.Slope

/-! # Joint agreement from a small entropy extension of the shell -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Separation
open Contraction Recovery Planar
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ : ℝ}
variable {ω : State κ} {M : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {G P : Op ι}
variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {j : Op ι₁ →⋆ₐ[ℂ] Op ι₂} {k : Op ι₂ →⋆ₐ[ℂ] Op κ}

theorem local_bound (h : Pair ω M f ν ρ) (x : ω.Faithful)
    (q : Layer j k (f.comp g)) (L : Channel j k)
    (rec : CkgGap.trNorm (ω.mat - (L.send (ω.onAlgebra k)).mat) ≤ ε)
    (z : ∃ V, M = k (j V)) (b : M.IsHermitian) (w : ‖M‖ ≤ 1)
    (l : Signal g X) (t : Contraction.Remote j k (f X))
    (m : ∀ P, Effect P → ‖covariance ρ X (g P)‖ ≤ u)
    (p : 0 < δ) (a₁ : 0 < -log δ)
    (hs : σ.Covered ρ) (e : ∀ Y, σ.mean (g Y) = ν.mean (g Y))
    (j₁ : σ.entropy ρ + 2 ≤ a*(-log δ)) :
    ‖ν.mean X - ρ.mean X‖ ≤ 2*((u+4*√ε)/δ+a+δ) := by
  obtain ⟨G,d,y,o,n⟩ := q.estimator L rec x b w z
  obtain ⟨P,s,c,r⟩ := smooth d y p
  have i := response h n q z b d c r s l t
  refine weighted h o l c r s p ?_ (m P s) i
  have u₀ := (small_mass h o c r p s).2
  exact (compression hs e p a₁ s u₀).trans ((div_le_iff₀ a₁).mpr j₁)

end Gibbs.Separation
