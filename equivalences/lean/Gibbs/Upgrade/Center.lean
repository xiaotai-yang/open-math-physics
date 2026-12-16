import Gibbs.Changed.Patch
import Gibbs.Shell.Tests
import Gibbs.Detector.Signal

/-! # Centering a Hermitian local contraction on the doubled system -/
noncomputable section
open Real Finset Matrix Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Upgrade
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Detector Interior
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {ρ σ : State μ} {A B : Op μ} {Y : Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {a b c C D L T δ ε η : ℝ}
  {d R r s n m α : ℕ} {Λ I W S : Region d} {Z : Sample d} {J : ℝ} {F : Family d}
  {i : I ⊆ Z.sites}

def center (σ : State μ) (A : Op μ) := A - σ.mean A • (1 : Op μ)

lemma center_mean (ρ σ : State μ) (A : Op μ) :
    ρ.mean (center σ A) = ρ.mean A - σ.mean A := by
  rw [center,State.mean_diff,State.mean_smul,State.mean_one,mul_one]

lemma center_norm (σ : State μ) (l : ‖A‖ ≤ 1) : ‖center σ A‖ ≤ 2 := by
  letI := σ.has_index
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_one,mul_one]
  linarith only [l,σ.mean_bound A]

lemma center_herm (σ : State μ) (g : A.IsHermitian) : (center σ A).IsHermitian := by
  have b : IsSelfAdjoint (σ.mean A) := by
    change star (σ.mean A) = _
    rw [←State.mean_star,g.eq]
  exact g.sub (isHermitian_one.smul b)

lemma center_local (σ : State μ) (h : ∃ Y, f Y = A) : ∃ Y, f Y = center σ A := by
  obtain ⟨Y,rfl⟩ := h
  exact ⟨Y-σ.mean (f Y) • 1,by rw [map_sub,map_smul,map_one,center]⟩

lemma first (i : I ⊆ Z.sites) (O : Op (Bits I)) :
    Local (Layout.data d) i (leftOp Z.Space Z.Space (localOp i O)) := by
  refine ⟨leftOp (Bits I) (Bits I) O,?_⟩
  change both (localOp i) _ = _
  rw [left_test,both,tensor_test,map_one,left_test]

end Gibbs.Upgrade
