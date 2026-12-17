import Magnets.Tile.Edges

/-! # Simulating all crossing pairs of wires with a planar network -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open Remote Double Tiny
variable {S T₀ J₀' : Finset Λ} {p₀ : Site d → Two → Λ}
  {F₀ : Site d → Embed Λ Four}

open Purity
variable {P D₀ L₀ : Op (Bits Λ)} {m₀ : Bool}

namespace Tile
variable {ι : Type} {T : Finset ι} {l l' : ι}

variable {z : Sites Λ} {Z : ι → Sites Λ} {x₀ y₀ : Slot} {t₀ : Bool} {a₁' : ℝ}

namespace Weave
variable (p : Weave c T Z r)
include p

lemma correction (k : ∀ x ∈ Q, (c.part x).card ≤ M) (g : ∀ i ∈ T, Diagram (Z i) G) (h : ℝ) :
    Stock c G r (M*(h^2*12)) (∑ i ∈ T, adjust (Z i) h) :=
  (p.cap k).stock (fun _ t => p.maps t) (by positivity)
    fun _ t => (g _ t).correction (p.fits t) _

lemma newStock (k : ∀ x ∈ Q, (c.part x).card ≤ M) (g : ∀ i ∈ T, Diagram (Z i) G)
    (h : ℝ) (u : 0 ≤ δ) (a : ℝ) :
    Stock c G r (M*(a^2*(1/4+δ*(|h| * 4))))
      (∑ i ∈ T, Second.physical (core (Z i)) (field (Z i) h) δ a) :=
  (p.cap k).stock (fun _ t => p.maps t) (by positivity)
    fun _ t => (g _ t).energy (p.fits t) h u a

theorem replace (k : ∀ x ∈ Q, (c.part x).card ≤ M) (g : ∀ i ∈ T, Diagram (Z i) G)
    (h a₂' : ℝ) (s : a₂'^2=2*h^2) (l : 0 ≤ ε)
    (q : Second.Tuned M (Cross.bound h) (b+M*(h^2*12)) ε δ a)
    (t : Stock c G r b A) :
    ∃ B, Step c (live c (six T Z)) (live c (all T Z))
        (A + (↑(a₂'^2):ℂ) • ∑ i ∈ T, rods (Z i)) B (r+(r+r)) ε ∧
      Stock c G r (b+M*(h^2*12)+M*(a^2*(1/4+δ*(|h| * 4)))) B := by
  have w := t.add (p.correction k g h)
  have u := (p.devices h).step (p.cap k) (Cross.bound_nn _) l q w
  have e : (A + ∑ i ∈ T, adjust (Z i) h) + ∑ i ∈ T, native (Z i) h =
      A + (↑(a₂'^2):ℂ) • ∑ i ∈ T, rods (Z i) := by
    rw [add_assoc,←sum_add_distrib,Finset.smul_sum]
    exact congrArg (A+·) (sum_congr rfl (fun _ _ => correct _ _ _ s))
  rw [e] at u
  exact ⟨_,u,w.add (p.newStock k g h q.nn _)⟩

end Weave
end Tile
end Chiral
end Magnets
