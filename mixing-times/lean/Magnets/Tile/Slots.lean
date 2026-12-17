import Magnets.Cross.Bounds
import Magnets.Load.Transform

/-! # A square tile with two three-site wires and a mediating singlet

The first coordinate gives horizontal (false) or vertical (true).
The second selects the input, opposite terminal, outgoing relay or
one of the two mediator sites, in that order.
-/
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

abbrev Slot := Bool × Fin 4
abbrev Sites (Λ : Region d) := Slot → Λ
def west : Slot := (false,0)
def south : Slot := (true,0)
def east : Slot := (false,1)
def north : Slot := (true,1)
def right : Slot := (false,2)
def upper : Slot := (true,2)
def pivot : Slot := (false,3)
def mate : Slot := (true,3)

def outer (z : Sites Λ) (x : Two) := z (x.2,if x.1 then 1 else 0)
def med (z : Sites Λ) (b : Bool) := z (b,3)
def pads (z : Sites Λ) := univ.image z
def traceSet (z : Sites Λ) (b : Bool) : Finset Λ := {z (b,0),z (b,1),z (b,2)}
def roots (T : Finset ι) (Z : ι → Sites Λ) :=
  (T ×ˢ (univ : Finset Bool)).image fun p => Z p.1 (p.2,0)
def six (T : Finset ι) (Z : ι → Sites Λ) :=
  (T ×ˢ (univ : Finset Bool)).biUnion fun p => traceSet (Z p.1) p.2
def all (T : Finset ι) (Z : ι → Sites Λ) := T.biUnion fun i => pads (Z i)

def core (z : Sites Λ) := Cross.ground (med z)
def field (z : Sites Λ) (h : ℝ) := Cross.force (outer z) (med z) h
def native (z : Sites Λ) (h : ℝ) := Cross.induced (outer z) h
def axisRod (z : Sites Λ) (b : Bool) := rod (z (b,0)) (z (b,1)) (z (b,2)) false
def rods (z : Sites Λ) := axisRod z false + axisRod z true

def adjust (z : Sites Λ) (h : ℝ) : Op (Bits Λ) :=
  (↑(h^2):ℂ) • ((28:ℂ) • 1 +
    (2:ℂ) • (Cross.sides (outer z) + (Lee.dot (z east) (z right) + Lee.dot (z north) (z upper))))

lemma correct (z : Sites Λ) (h a : ℝ) (p : a^2 = 2*h^2) :
    adjust z h + native z h = (↑(a^2):ℂ) • rods z := by
  rw [native,Cross.induced,Cross.effect,adjust,Cross.through,rods,axisRod,axisRod,rod,rod,p,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  simp only [outer,east,north,right,upper,if_true,Bool.false_eq_true,if_false]
  module

end Tile
end Chiral
end Magnets
