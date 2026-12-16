import Gibbs.Upgrade.Center

/-! # Centered observables on the double give the original trace-distance conclusion -/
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

def Tested (Z : Sample d) (i : I ⊆ Z.sites) (r : ℕ) (ε : ℝ) :=
  ∀ (E : Exterior Z.sites (hood Z.sites I r)) (A : Op (Block Z)),
    A.IsHermitian → Local (Layout.data d) i A → ‖A‖ ≤ 2 →
    (reference Z).mean A = 0 → ‖(Changed.altered Z E).mean A‖ ≤ ε

lemma Tested.boundary (k : Tested Z i r ε) : InsensitiveAt Z I i r ε := by
  rw [insensitive_iff_trace]
  intro E
  apply Recovery.distance_tests
  intro O g p
  rw [Exterior.reduced_mean,reduce_mean]
  let X := leftOp Z.Space Z.Space (localOp i O)
  have u : X.IsHermitian := embed_hermitian _ (embed_hermitian _ g)
  have v : ‖X‖ ≤ 1 := (embed_norm _ _).trans ((localOp_norm i O).trans p)
  have m := k E (center (reference Z) X) (center_herm _ u)
    (center_local _ (first i O)) (center_norm _ v) (by rw [center_mean,sub_self])
  rw [center_mean] at m
  unfold X at m
  rw [Changed.left,reference,purification_left] at m
  exact m

end Gibbs.Upgrade
