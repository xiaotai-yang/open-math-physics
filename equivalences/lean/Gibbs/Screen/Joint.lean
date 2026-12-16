import Gibbs.Screen.Covariance

/-! # Decoupling from one complete collar with cost exponential only in the smaller region -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
def corr (I T : Region d) (r : ℕ) (C c : ℝ) :=
  4^I.card * bound I T r C c

lemma Decays.joint (k : Decays H C c) (p : 0 < C) (w : I ∪ T ⊆ H.sites)
    (n : I.Nonempty) (v : Apart r I T) (A : Op (Bits (I ∪ T))) :
    ProductTest (reduce w H.target) (localOp (subset_union_left : I ⊆ I ∪ T))
      (reduce (Subset.trans subset_union_left w) H.target) (corr I T r C c) A := by
  let i : I ⊆ I ∪ T := subset_union_left
  have o : Disjoint I T := disjoint_left.mpr fun x a b => v x a x b (near_self x _)
  obtain ⟨P,B,h,g,u,e⟩ := Transport.decompose i o (Supported.full A)
  let ρ := reduce w H.target
  let σ := reduce (i.trans w) H.target
  have test (j) : ρ.mean (P j * B j) - ρ.mean (reset (localOp i) σ (P j * B j)) =
      covariance ρ (P j) (B j) := by
    obtain ⟨X,x⟩ := Central.support (h j).supp i
    rw [←x,reset_product _ _ _ (Pieces.central_off (g j) i o),State.mean_smul,covariance]
    simp only [ρ,σ,reduce_mean,localOp_trans]
  rw [ProductTest,e,reset_sum,sum_mean,sum_mean,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin (4^I.card), bound I T r C c * ‖A‖ := by
      apply sum_le_sum
      intro j _
      rw [test j]
      exact (k.estimate p w i subset_union_right n v (h j) (g j)).trans
        (mul_le_mul_of_nonneg_left (u j) (by unfold bound; positivity))
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
        corr,mul_assoc,←e]

end Gibbs.Screen
