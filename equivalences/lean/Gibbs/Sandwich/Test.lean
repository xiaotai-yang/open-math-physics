import Gibbs.Sandwich.Localized
import Gibbs.Interchange.Locality

/-! # The conjugated one-site test has the original compressed readout -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Sandwich
open Register Purity Alignment Double Remote Refinement Register.Vacuum
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {A B K R : Op μ} {P Q : Op κ} {ω : State κ}
  {X Y : Op (μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d} {v : Vacuum G}
  {L M : Op (D.V Λ × G.V Λ)} {O : Op (D.V Λ)}
open Interchange CompactChange
variable {w : Vacuum (D.pair G)} {ψ : State (D.V Λ)} {τ : State (G.V Λ)}


def gate (w : Vacuum (D.pair G)) (L : Op (D.V Λ × G.V Λ)) (x : Site d) :=
  act (change L) (mounted (miss w Λ {x}))

lemma gate_proj (f : Direct.Frame w L ψ τ C c) (x : Site d) :
    Projection (gate w L x) := by
  have p := (miss_proj w Λ {x}).embed (rightOp (D.V Λ) (D.V Λ × G.V Λ))
  exact Direct.act_project (unit f.unit) p

lemma readout (f : Direct.Frame w L ψ τ C c) (t : Direct.Readout w L τ x O) :
    Patch.Slice (w.state Λ) (gate w L x) O := by
  intro A
  erw [gate,read f.out A (miss w Λ {x}),ψ.trace_mat,one_mul,t A]

lemma near_gate (f : Direct.Frame w L ψ τ C c) (j : x ∈ Λ) (r : ℕ) :
    ∃ Y : Op (D.V Λ × D.V Λ × G.V Λ),
      Local (D.pair (D.pair G)) (hood_sub : Direct.each Λ (r+r) x ⊆ Λ) Y ∧
      ‖Y-gate w L x‖ ≤ Interchange.decay d 0 r C c := by
  have p := miss_local w (singleton_subset_iff.mpr j)
  obtain ⟨Y,t,_,l⟩ := localized f.unit f.quasi (p.right D) (Direct.one_site x) r
  exact ⟨Y,t,l.trans (mul_le_of_le_one_right (Interchange.decay_nonneg _ _ _ f.coeff _)
    ((embed_norm _ _).trans (miss_proj w Λ {x}).bound))⟩

end Gibbs.Sandwich
