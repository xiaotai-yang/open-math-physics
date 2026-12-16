import Gibbs.Upgrade.Losses

/-! # The common error is exponentially small at each fixed aspect ratio -/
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

lemma Covers.relax {x : ℝ} (w : Covers Λ I r T L b D a C c ε) (m : ε ≤ x) :
    Covers Λ I r T L b D a C c x :=
  ⟨w.1.trans m,w.2.1.trans m,w.2.2.trans m⟩

lemma cost (d α : ℕ) (t : 0 < T) (l : 0 < L) (u : 0 < D) (j : 0 < C)
    (p : 0 < a) (q : 0 < b) (e : 0 < c) :
    ∃ K v : ℝ, 0 < K ∧ 0 < v ∧ ∀ {Λ I : Region d}, I ⊆ Λ → I.Nonempty →
      ∀ r : ℕ, Small I (α*r) → Covers Λ I r T L b D a C c (K * exp (-v*r)) := by
  have y : 0 < price T L D C := by unfold price; positivity
  let η := min a (min b c)
  have m : 0 < η := lt_min p (lt_min q e)
  obtain ⟨K,z,k⟩ := bound_from_card (d := d) y m (α+12)
  refine ⟨K,η/2,z,half_pos m,?_⟩
  intro Λ I i h r g
  exact (covers i r t l u j (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))).relax (k r _ (patch_card h g i))

end Gibbs.Upgrade
