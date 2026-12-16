import Gibbs.Crossing.Reference

/-! # Restoring the original exterior after installing the new marginal -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Crossing
open Contraction Recovery Separation
variable {d R r s m n α ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C b u v ε δ W t : ℝ}

lemma entropy_replace (H : Sample d) (i : I ⊆ H.sites) (ρ : State (Bits I)) :
    (H.replace i ρ).entropy H.target ≤ ρ.entropy (H.piece i).gibbs + 2*cutMass H.sites I H.D := by
  apply ((H.sever i).entropy_change H.energy _).trans
  rw [norm_sub_rev]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (sever_norm H i) zero_le_two)
  rw [Sample.replace,Sample.sever,Energy.relabel_gibbs,State.relabel_entropy,
    Energy.entropy_prod_fixed]

theorem extension (H : Sample d) (i : I ⊆ H.sites) (v : I ⊆ S) (s : S ⊆ H.sites)
    (E : Exterior H.sites S) :
    ∃ σ : State H.Space, Extends H E i σ ∧ σ.entropy H.target ≤ 4*cutMass H.sites I H.D := by
  let B := E.shrink v s
  let ρ := B.reduced H.energy i
  refine ⟨H.replace i ρ,?_,(entropy_replace H i ρ).trans ?_⟩
  · intro A
    exact (H.replace_mean i ρ A).trans
      ((B.reduced_mean H.energy i A).trans (E.shrink_value H.energy v s _))
  have q := marginal_cost (H:=H) i B
  unfold ρ
  linarith only [q]

end Gibbs.Crossing
