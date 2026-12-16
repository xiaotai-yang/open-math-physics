import Gibbs.Response.Witness

/-! # One field encodes all patch discrepancies with the same sign -/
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
def discrepancy (ℓ : ℕ) (ρ σ : State (Bits Λ)) (x : Site d) :=
  let j := (hood_sub : patch Λ ℓ x ⊆ Λ)
  trNorm ((reduce j ρ).mat - (reduce j σ).mat)

lemma discrepancy_nonneg (ℓ : ℕ) (ρ σ : State (Bits Λ)) (x : Site d) :
    0 ≤ discrepancy ℓ ρ σ x := trNorm_nonneg _

lemma simultaneous (I : Region d) (ℓ : ℕ) (ρ σ : State (Bits Λ)) :
    ∃ Y : Fields Λ I ℓ, Tests Y ∧
      ∑ x ∈ I, discrepancy ℓ ρ σ x =
        (ρ.mean (combined Y)).re - (σ.mean (combined Y)).re := by
  have g (x : I) := witness
    (reduce (hood_sub : patch Λ ℓ x.val ⊆ Λ) ρ)
    (reduce (hood_sub : patch Λ ℓ x.val ⊆ Λ) σ)
  choose Y a b m using g
  refine ⟨Y,⟨a,b⟩,?_⟩
  have f (ν : State (Bits Λ)) :
      (ν.mean (combined Y)).re = ∑ x : I, (ν.mean (embed Λ ℓ x.val (Y x))).re := by
    unfold combined
    rw [← State.meanMap_apply, map_sum,Complex.re_sum]
    rfl
  rw [f,f,← sum_sub_distrib,← sum_attach I,attach_eq_univ]
  refine sum_congr rfl fun x _ => ?_
  simpa only [discrepancy,embed,reduce_mean] using (m x).symm

end Gibbs.Response
