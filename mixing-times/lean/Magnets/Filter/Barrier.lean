import Magnets.Filter.Suppress
import Magnets.AxisOrder.Window

/-! # Minority-volume barrier for a real, weakly perturbed encoded Ising interaction -/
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

open Contour AxisOrder

lemma Cells.side_image (c : Cells Λ Q) (s : Bits Λ) (b : Bool) :
    side c.pins (spin s) b = (side Q (c.readout s) b).image c.key := by
  ext x
  simp only [side,pins,mem_filter,mem_image,readout]
  exact ⟨fun ⟨⟨y,p,e⟩,i⟩ => ⟨y,⟨p,by rwa [e]⟩,e⟩,fun ⟨y,⟨p,i⟩,e⟩ =>
    ⟨⟨y,p,e⟩,by rwa [←e]⟩⟩

lemma Cells.balance (c : Cells Λ Q) (s : Bits Λ) :
    balanced c.pins (spin s) ↔ balanced Q (c.readout s) := by
  have h (b) : (side c.pins (spin s) b).card = (side Q (c.readout s) b).card := by
    rw [c.side_image,card_image_of_injOn]
    exact c.inj.mono (show (side Q (c.readout s) b : Set (Site d)) ⊆ Q from
      fun _ a => (mem_filter.mp a).1)
  rw [balanced,balanced,c.count,minority,minority,h,h]

theorem Normal.barrier {c : Cells Λ (Gibbs.cube a₀ n)} (g : Normal D c h R V₀ K ε r M)
    (u : 2 ≤ d) (s : EvenLaw D.gibbs) (p : Normal.Accurate K ε M)
    (v : Normal.strength d ≤ K) :
    centralMass D c.pins ≤ exp (-(area d n)/8) := by
  have k := (g.suppress s p v).barrier u (prob_pos _)
  simp only [centralMass,c.balance]
  exact k

end Chiral
end Magnets
