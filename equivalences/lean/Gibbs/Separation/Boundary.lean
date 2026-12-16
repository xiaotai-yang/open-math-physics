import Gibbs.Separation.Threshold
import Gibbs.Upgrade.Theorem

/-! # Sublinear shell extension cost and ordinary clustering imply boundary insensitivity -/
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

open Filter

/-- A shell of thickness r is tested inside an exterior buffer of size K*r.
Only cofinally many r and the one aspect used in the initial test are needed. -/
def Sublinear (F : Family d) :=
  ∃ K : ℕ, 4 ≤ K ∧ ∀ β : ℝ, 0 < β → ∃ᶠ r : ℕ in atTop,
    ∀ H ∈ F, ∀ I : Region d, I ⊆ H.sites → I.Nonempty →
    Small I (Scale.need d * K * r) → Budget H I r (K*r) β

theorem Sublinear.boundary (l : Sublinear F) (u : Regular F) (k : Clusters F) :
    Boundary F := by
  obtain ⟨K,h,w⟩ := l
  obtain ⟨R,J,b⟩ := u
  obtain ⟨N,ε,_,_,p,t⟩ := single_radius_boundary d R b.nonneg
  obtain ⟨β,v,x⟩ := threshold b k (Scale.need d*K) p
  obtain ⟨r,o,a₁,a₂⟩ := ((w β v).and_eventually (x.and (eventually_ge_atTop N))).exists
  apply (t F b).mpr
  refine ⟨K*r,a₂.trans (Nat.le_mul_of_pos_left r (by omega)),?_⟩
  intro H m I i n y
  rw [← mul_assoc] at y
  exact a₁ H m I i n y _ (Nat.mul_le_mul_right _ h) (o H m I i n y)

end Gibbs.Separation
