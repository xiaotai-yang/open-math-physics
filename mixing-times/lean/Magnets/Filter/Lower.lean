import Magnets.Filter.Cut
import Magnets.Filter.Estimate

/-! # The ordered interaction pays for a macroscopic cut -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable [Nonempty Λ] {c : Cells Λ Q} {K ε : ℝ} {h R : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {s₀ t₀ : Bits Λ}

namespace Normal
variable (g : Normal D c h R V₀ K ε r M)

include g

lemma same_aux (i : I ⊆ Q) (j : Joined (c.blocks I) ω ω σ) (u : x ∈ Q) :
    avg σ (h x) = avg ω (h x) := by
  by_cases t : x ∈ I
  · rw [avg,avg,j.inside ((g.local_support u).weaken (c.of_mem t))]
  rw [avg,avg,j.outside ((g.local_support u).weaken (c.away i u t))]

lemma cross_change (j : Joined (c.blocks (shore Q τ₀)) ω ω σ) :
    avg σ (onsiteSum R Q)-avg ω (onsiteSum R Q) ≤
      rate ε M * load h ω (hood Q (zone Q (Contour.walls Q τ₀) r) r) := by
  apply g.change hood_sub _ (fun x m => (g.same_aux shore_sub j m).le)
  intro x t u
  exact same_side j patch_sub (fun _ m => (constant_off g.cube t u m).symm)
    (g.residual _ t)

theorem cost_lower (p : EvenLaw ω) (k : ω.Faithful) (τ₀ : Site d → Bool) :
    K * ((Contour.walls Q τ₀).card-2*satisfied ω c (Contour.walls Q τ₀)) ≤
      ω.entropy D.gibbs + rate ε M * load h ω (hood Q (zone Q (Contour.walls Q τ₀) r) r) := by
  obtain ⟨σ,j,t⟩ := decorrelate k (c.inside (shore_sub (τ₀:=τ₀)))
  have l : avg σ (onsiteSum h Q) = avg ω (onsiteSum h Q) := by
    rw [onsiteSum,avg_sum,avg_sum]
    exact sum_congr rfl fun _ m => g.same_aux shore_sub j m
  have m := g.comparison ω σ shore_sub j
  rw [←cut_gain j p]
  linarith only [m,l,t,g.cross_change j]

end Normal
end Chiral
end Magnets
