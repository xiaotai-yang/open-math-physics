import Gibbs.Crossing.Uniform

/-! # Uniform vanishing after division by the volume scale -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Crossing
open Contraction Recovery Separation
variable {d R r s m n α ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C b u v ε δ W t : ℝ}

open Filter

def MeanAgreement (F : Family d) :=
  ∀ (α ℓ : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ r : ℕ in atTop,
    ∀ H ∈ F, ∀ I : Region d, I ⊆ H.sites → I.Nonempty → Small I (α*r) →
    ∀ E : Exterior H.sites (hood H.sites I r),
    totalError H I r ℓ E ≤ ε*(r:ℝ)^d

theorem Average.vanishing (g : Average F) : MeanAgreement F := by
  intro α ℓ ε h
  obtain ⟨K,p,y⟩ := g α ℓ
  obtain ⟨M,q⟩ := exists_nat_gt ((K/ε)^2)
  filter_upwards [y,eventually_ge_atTop M,eventually_gt_atTop 0] with r w z l H m I i n j E
  have s : K/ε ≤ √(r:ℝ) :=
    le_sqrt_of_sq_le (q.le.trans (Nat.cast_le.mpr z))
  apply le_of_mul_le_mul_right _ (show 0 < √(r:ℝ) by positivity)
  rw [mul_right_comm ε]
  exact (w H m I i n j E).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀' h).mp s) (by positivity))

theorem _root_.Gibbs.Robust.mean_agreement (g : Robust F) (k : Regular F) : MeanAgreement F :=
  (g.average k).vanishing

end Gibbs.Crossing
