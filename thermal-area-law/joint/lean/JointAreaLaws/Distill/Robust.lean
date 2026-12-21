import JointAreaLaws.Distill.Perturbation

/-! Every state within trace distance 1/5 of a certified state has
the same lower bound on the achievable distillation rate. The argument
allows arbitrary correlated perturbations of all rows. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open Gibbs CkgGap
variable {A B U V I X L : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  [Fintype I] [DecidableEq I] [Fintype X] [Fintype L] [DecidableEq L]

variable [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]

theorem Decoder.good_pattern
    (D : Decoder A B U V I) (M : Mix A B X) (N : Mix A B (A × B))
    (hk : 100000000000 ≤ Fintype.card I)
    (h : (Fintype.card I:ℝ)*(6/25) < D.mean M)
    (ht : trNorm (M.mat - N.mat)/2 ≤ 1/5) :
    ∃ a,(Fintype.card I:ℝ)/64 < D.screened N a := by
  apply D.choose_pattern N hk
  have hh := D.expected_continuity M N hk
  have hl := D.expected_bound M hk
  have h₁ : (100000000000:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ (Fintype.card I:ℝ) by positivity)
  linarith

omit [Nonempty A] [Nonempty B] in
theorem present_self (ρ : State (A × B)) :
    (present ρ (Equiv.refl _)).mat = ρ.mat := by
  rw [present_mat,State.relabel_mat];rfl

theorem Supply.robust {ρ : Op (A × B)} {r : ℝ} (h : Supply ρ r) (σ : State (A × B))
    (ht : trNorm (ρ-σ.mat)/2 ≤ 1/5) : Achieves σ.mat r := by
  cases h with
  | mk M D hk hR hr =>
    rw [← present_self σ] at ht ⊢
    obtain ⟨a,ha⟩ := D.good_pattern M _ hk hR ht
    exact (D.screened_rate _ a ha).weaken hr

theorem onCut_distance {d D : ℕ} (Λ : Box D d) (A : Λ.Region) (ρ σ : State Λ.Config) :
    trNorm ((Λ.onCut A ρ).mat - (Λ.onCut A σ).mat) = trNorm (ρ.mat - σ.mat) := by
  rw [Box.onCut,Box.onCut,State.relabel_mat,State.relabel_mat]
  change trNorm ((ρ.mat - σ.mat).submatrix (Λ.split A) (Λ.split A)) = _
  simpa only [sx_one] using sx_relabel 1 (ρ.mat-σ.mat) (Λ.split A)

end JointAreaLaws.Distill
