import Gibbs.Interchange.Spectator

/-! # The exchange has twice the propagation radius -/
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


lemma reverse_right (k : Range G U r) (l : Local (D.pair G) i L) :
    Local (D.pair G) (hood_sub : hood Λ I r ⊆ Λ)
      (act (rightOp (D.V Λ) (G.V Λ) U) L) := by
  have y := travels_right k.push l
  erw [back,embed_star,conjTranspose_conjTranspose] at y
  exact y

lemma transport {X : Op (D.V Λ × D.V Λ × G.V Λ)}
    (k : Range (D.pair G) W₀ r) (l : Local (D.pair (D.pair G)) i X) :
    Local (D.pair (D.pair G)) (hood_sub : hood Λ I (r+r) ⊆ Λ)
      (act (change W₀) X) := by
  erw [formula]
  exact (travels_right k.pull (trans_local (reverse_right k l))).up (double_hood le_rfl) _

end Gibbs.Interchange
