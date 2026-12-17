import Magnets.Barrier.Cooling

/-! # An energy bound proportional to the number of tested blocks plus the total entropy -/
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


def tax (K : ℝ) (M : ℕ) := 1+M+2*K*M
def rate (ε : ℝ) (M : ℕ) := 4*ε*M

lemma tax_nn (M : ℕ) (k : 0 ≤ K) : 0 ≤ tax K M := by unfold tax;positivity
lemma rate_nn (M : ℕ) (k : 0 ≤ ε) : 0 ≤ rate ε M := by unfold rate;positivity

include g

lemma reset_bound (ω : State (Bits Λ)) (i : I ⊆ Q) :
    load h ω I ≤ ω.entropy D.gibbs + tax K M*I.card +
      rate ε M * load h ω (hood Q (hood Q I r) r) := by
  obtain ⟨ρ,p⟩ := g.ground
  obtain ⟨σ,j,v⟩ := change_region ρ ω (c.inside i)
  have e := g.comparison ω σ i j
  obtain ⟨k,d⟩ := g.reset_bill i j p
  rw [k] at e
  have u : ((c.blocks I).card:ℝ) ≤ I.card*(M:ℝ) := by exact_mod_cast c.size g.size i
  rw [load,tax,rate]
  linarith only [e,v,u,d,g.reset_reference i j]

theorem local_energy (ω : State (Bits Λ)) (i : I ⊆ Q)
    (l : rate ε M ≤ 1/2) (t : rate ε M*(M:ℝ)^2 ≤ 1/2) :
    load h ω I ≤ 2*ω.entropy D.gibbs + 2*tax K M*I.card := by
  refine absorb (tax_nn M g.hot) (rate_nn M g.small) l t ?_
    (ω.entropy_nonneg _ D.faithful) i
  intro J j
  refine ⟨_,hood_sub,?_,g.reset_bound ω j⟩
  have r := (g.space.bound Q (hood Q J r)).trans
    (Nat.mul_le_mul_right _ (g.space.bound Q J))
  rw [mul_assoc,←sq,mul_comm] at r
  exact_mod_cast r

end Normal
end Chiral
end Magnets
