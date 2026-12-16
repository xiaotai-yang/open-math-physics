import Gibbs.Separation.Local

/-! # Covariance vanishes for the empty shell -/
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

lemma empty_covariance (h : Fintype.card ι = 1) (g : Op ι →⋆ₐ[ℂ] Op μ)
    (ρ : State μ) (A : Op μ) (P : Op ι) :
    covariance ρ A (g P) = 0 := by
  obtain ⟨i,w⟩ := Fintype.card_eq_one_iff.mp h
  have s : P = P i i • (1 : Op ι) := by
    ext j k
    rw [w j,w k]
    simp
  rw [covariance,s,map_smul,map_one,Matrix.mul_smul,Matrix.mul_one,State.mean_smul,
    State.mean_smul,State.mean_one]
  simp [mul_comm]

/-- The prefactor on both supports is allowed to be polynomial. -/
def Covariant (F : Family d) (C c : ℝ) :=
  ∀ S ∈ F, ∀ (X Y : Region d) (hx : X ⊆ S.sites) (hy : Y ⊆ S.sites),
    X.Nonempty → ∀ r : ℕ, Apart r X Y →
    ∀ (A : Op (Bits X)) (B : Op (Bits Y)),
      ‖covariance S.target (localOp hx A) (localOp hy B)‖ ≤
        C * X.card * Y.card * exp (-c*r) * ‖A‖ * ‖B‖

lemma covariant (b : Clusters F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Covariant F C c := by
  obtain ⟨C,c,u,v,m⟩ := b
  refine ⟨C,c,u,v,?_⟩
  intro H k X Y i j n r t A B
  rcases Y.eq_empty_or_nonempty with a|a
  · have h : Fintype.card (Bits Y) = 1 := by rw [card_bits,a,card_empty,pow_zero]
    rw [empty_covariance h,norm_zero]
    positivity
  exact m H k X Y i j n a r t A B

end Gibbs.Separation
