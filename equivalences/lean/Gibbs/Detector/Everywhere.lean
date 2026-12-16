import Gibbs.Detector.Controls
import Gibbs.Detector.Pure

/-! # The local estimate also yields global coercivity -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Detector
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op ι →⋆ₐ[ℂ] Op μ}
  {a b c x y δ ε : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}
open Interior Filter
variable {d k α m : ℕ} {M : Sample d} {I : Region d} {F : Family d}
    {i : I ⊆ M.sites} {T : Op (Block M)}

lemma controls (u : Protected M α m δ) (i : I ⊆ M.sites) (j : I.Nonempty)
    (l : Small I (span α m)) :
    Controls (Parent.region M.energy (hood M.sites I (4*m^2))) (reference M)
      ((Layout.data d).incl i) δ := by
  intro τ x Q p
  exact u I i j l τ x _ (Local.at _ _ _) (p.embed _).bound

lemma everywhere (h : ∀ α : ℕ, ∀ᶠ m : ℕ in atTop, ∀ M ∈ F, Protected M α m δ)
    (u : M ∈ F) (τ : State (Block M)) (k : wt τ (Parent.region M.energy M.sites) ≤ δ)
    (L : Op (Block M)) (t : ‖L‖ ≤ 1) : wt τ L ≤ wt (reference M) L + 1/4 := by
  obtain ⟨a,r,w⟩ := M.cube
  obtain ⟨m,z,g⟩ := ((h r).and (eventually_ge_atTop 1)).exists
  have j : Small M.sites (span r m) := by
    rw [w]
    intro x v y b
    exact (cube_small a r x v y b).mono (Nat.le_mul_of_pos_right r (by positivity))
  have l : hood M.sites M.sites (4*m^2) = M.sites :=
    Subset.antisymm hood_sub (sub_hood (Subset.refl _))
  exact z M u _ (Subset.refl _) M.cube.nonempty j τ (by rw [l];exact k)
    L (LocalTest.full _ _) t

lemma global_bound (h : ∀ α : ℕ, ∀ᶠ m : ℕ in atTop, ∀ M ∈ F, Protected M α m δ)
    (u : M ∈ F) (p : 0 < δ) (q : (reference M).mean T = 0) :
    amp (reference M) T ≤ δ⁻¹ * amp (reference M) (Parent.region M.energy M.sites*T) := by
  have a : Pure (reference M) := pure_purification M.target
  exact pure_bound p a q fun τ k => everywhere h u τ k _ (proj a).other.bound

end Gibbs.Detector
