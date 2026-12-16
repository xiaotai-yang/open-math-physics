import Gibbs.Screen.Joint

/-! # Transferring a product test from the original state by local comparison -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
def Close (H : Sample d) (E : Exterior H.sites S) (Q : Region d) (δ : ℝ) :=
  ∀ {U : Region d}, U ⊆ Q → ∀ u : U ⊆ H.sites, ∀ A,
    ‖E.value H.energy (localOp u A) - H.target.mean (localOp u A)‖ ≤ δ * ‖A‖

lemma compare (ρ σ : State (Bits Λ)) (j : U ⊆ V) (w : V ⊆ Λ)
    (p : CkgGap.trNorm ((reduce w ρ).mat - (reduce w σ).mat) ≤ δ) (A : Op (Bits U)) :
    ‖ρ.mean (localOp (j.trans w) A) - σ.mean (localOp (j.trans w) A)‖ ≤ δ * ‖A‖ := by
  have h := (State.tests_iff _ _).mpr p (localOp j A)
  rw [reduce_mean,reduce_mean,localOp_trans] at h
  exact h.trans (mul_le_mul_of_nonneg_left (localOp_norm _ _) ((CkgGap.trNorm_nonneg _).trans p))

lemma close (E : Exterior H.sites S) (w : Q ⊆ patch H.sites ℓ x)
    (p : discrepancy ℓ (changed H E) H.target x ≤ δ) :
    Close H E Q δ := by
  intro U b u A
  rw [←changed_mean]
  exact compare (changed H E) H.target (b.trans w) hood_sub p A

lemma Decays.transfer (k : Decays H C c) (p : 0 < C) (w : I ∪ T ⊆ H.sites)
    (n : I.Nonempty) (v : Apart r I T) (A : Op (Bits (I ∪ T)))
    {E : Exterior H.sites S} (f : Close H E Q δ) (u : I ∪ T ⊆ Q) (z : 0 ≤ δ) :
    ProductTest (physical H E w) (localOp (subset_union_left : I ⊆ I ∪ T))
      (reduce (Subset.trans subset_union_left w) H.target) (corr I T r C c + 2*δ) A := by
  have g (B) : ‖(physical H E w).mean B - (reduce w H.target).mean B‖ ≤ δ * ‖B‖ := by
    rw [physical_mean,reduce_mean]
    exact f u w B
  rw [ProductTest,add_mul,mul_assoc 2]
  exact pay_three (g _) (k.joint p w n v A) ((g _).trans
    (mul_le_mul_of_nonneg_left (reset_norm _ _ _) z))

end Gibbs.Screen

