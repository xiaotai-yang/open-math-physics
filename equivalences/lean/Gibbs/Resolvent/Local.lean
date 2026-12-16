import Gibbs.Resolvent.Difference
import Gibbs.Patch.Realization

/-! # A local positive operator has a local resolvent -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Resolvent
open Direct Purity Register Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {K D L P Q X Y : Op μ} {a b c t ε δ : ℝ}


lemma restrict [Nonempty κ] (f : Op μ →⋆ₐ[ℂ] Op κ) (k : (f K).PosSemidef)
    (p : 0 ≤ b) : ∃ X : Op μ, f X = low (f K) b := by
  let U := 1 + (b:ℂ) • K
  have g : f U = 1 + (b:ℂ) • f K := by unfold U; rw [map_add,map_one,map_smul]
  have v : Function.Injective (LinearMap.mulLeft ℂ U) := by
    intro X Y h
    apply Remote.injective f
    exact (good k p).isUnit.mul_left_cancel
      (by rw [←g,←map_mul,←map_mul]; exact congrArg f (show U*X = U*Y from h))
  obtain ⟨X,h⟩ := LinearMap.injective_iff_surjective.mp v (1:Op μ)
  refine ⟨X,(good k p).isUnit.mul_left_cancel ?_⟩
  rw [right k p,←g,←map_mul,show U*X = 1 from h,map_one]

lemma on_support {d : ℕ} {D : Layout d} {Λ I : Region d} {i : I ⊆ Λ} {A : Op (D.V Λ)}
    (k : A.PosSemidef) (l : Local D i A) (p : 0 ≤ b) :
    Local D i (low A b) := by
  obtain ⟨X,rfl⟩ := l
  exact restrict _ k p

end Gibbs.Resolvent
