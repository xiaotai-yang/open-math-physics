import Gibbs.Interchange.Accuracy

/-! # Quantitative locality with arbitrary auxiliary registers -/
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


def loss (d n r : ℕ) (δ : ℝ) :=
  δ*(1+(n:ℝ))^d + δ*(1+((r+n+r:ℕ):ℝ))^d

lemma approximate (g : W₀ ∈ unitary _) (k : Range (D.pair G) V₀ r)
    (p : Truncates (D.pair G) W₀ V₀ δ)
    (l : Local (D.pair (D.pair G)) i X₀) (h : Small I n) :
    dist (act (change W₀) X₀) (act (change V₀) X₀) ≤ loss d n r δ * ‖X₀‖ := by
  have m : Local (D.pair (D.pair G)) (hood_sub : hood Λ I r ⊆ Λ) (middle V₀ X₀) :=
    trans_local (reverse_right k l)
  let j := rightOp (D.V Λ) (D.V Λ × G.V Λ)
  have y := (p j (placed_right l) h).1
  have z := (p j (placed_right m) (small_hood h Λ r)).2
  rw [mid_norm k.unit] at z
  rw [loss,add_mul]
  exact accuracy g y z

end Gibbs.Interchange
