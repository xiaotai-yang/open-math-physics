import Gibbs.Crossing.Average
import Gibbs.Response.Field

/-! # Arbitrary patch tests are reproduced exactly by a state of controlled cost -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Crossing
open Contraction Recovery Separation
variable {d R r s m n α ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C b u v ε δ W t : ℝ}

open Response

lemma local_patch {z : Site d} (h : z ∈ I) (u : ℓ ≤ r) :
    patch Λ ℓ z ⊆ hood Λ I r := by
  intro x a
  obtain ⟨l,k⟩ := near_patch.mp a
  exact mem_hood.mpr ⟨l,z,h,k.mono u⟩

lemma agrees {E : Exterior H.sites S} {σ : State H.Space} (k : ℓ ≤ r)
    (m : Extends H E (hood_sub : hood H.sites I r ⊆ H.sites) σ) (x : Site d) (p : x ∈ I) :
    discrepancy ℓ (changed H E) H.target x = discrepancy ℓ σ H.target x := by
  have s := m.smaller (local_patch p k)
  let j := (hood_sub : patch H.sites ℓ x ⊆ H.sites)
  have e : (reduce j (changed H E)).mat = (reduce j σ).mat := by
    apply State.mat_ext
    intro A
    rw [reduce_mean,reduce_mean,changed_mean]
    exact (s A).symm
  unfold discrepancy
  dsimp only
  rw [e]

lemma buffer (b : Bounds F R J) (m : H ∈ F) (p : 0 < n)
    (v : hood H.sites I (ℓ+n*R) ⊆ S) (s : S ⊆ H.sites) (E : Exterior H.sites S) :
    ∃ σ : State H.Space,
      (∀ x ∈ I, discrepancy ℓ (changed H E) H.target x = discrepancy ℓ σ H.target x) ∧
      σ.entropy H.target ≤ 4*(J*((S.card:ℝ)/n)) := by
  obtain ⟨k,z,a,f⟩ := select (b.range H m) (b.incident H m) b.nonneg p I ℓ
  obtain ⟨σ,w,t⟩ := extension H hood_sub ((hood_mono a).trans v) s E
  refine ⟨σ,agrees z w,t.trans (mul_le_mul_of_nonneg_left (f.trans ?_) (by norm_num))⟩
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card v)) (by positivity)) b.nonneg

end Gibbs.Crossing
