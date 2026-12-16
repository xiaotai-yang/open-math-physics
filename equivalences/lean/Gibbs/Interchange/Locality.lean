import Gibbs.Interchange.Approximate
import Gibbs.Direct.Frame

/-! # The error profile depends only on the preparation constants -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interchange
open Register Purity Alignment Double Remote Refinement
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]
  {A B : Op μ} {W V : Op (μ × κ)} {X : Op (μ × μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d}
  {U U₀ : Op (G.V Λ)} {v : Vacuum G} {W₀ : Op (D.V Λ × G.V Λ)}
  {L M : Op (D.V Λ × G.V Λ)}
variable {V₀ : Op (D.V Λ × G.V Λ)} {X₀ : Op (D.V Λ × D.V Λ × G.V Λ)}


def decay (d n r : ℕ) (C c : ℝ) := loss d n r (Direct.profile d C c r)

theorem localized (g : W₀ ∈ unitary _) (q : QuasiLocal (D.pair G) W₀ C c)
    (l : Local (D.pair (D.pair G)) i X₀) (h : Small I n) (r : ℕ) :
    ∃ Y : Op (D.V Λ × D.V Λ × G.V Λ), Local (D.pair (D.pair G)) (hood_sub : hood Λ I (r+r) ⊆ Λ) Y ∧
      ‖Y‖ = ‖X₀‖ ∧ ‖Y-act (change W₀) X₀‖ ≤ decay d n r C c * ‖X₀‖ := by
  obtain ⟨V,k,p⟩ := q r
  refine ⟨_,transport k l,act_norm (unit k.unit) _,?_⟩
  rw [norm_sub_rev,←dist_eq_norm]
  exact approximate g k p l h

lemma decay_nonneg (d n r : ℕ) (h : 0 < C) (c : ℝ) :
    0 ≤ decay d n r C c := by
  unfold decay loss Direct.profile
  positivity

end Gibbs.Interchange
