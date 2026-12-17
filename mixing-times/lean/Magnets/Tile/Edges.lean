import Magnets.Tile.Device

/-! # The eleven edges inside the planar tile -/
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

structure Diagram (z : Sites Λ) (G : Λ → Λ → Prop) : Prop where
  wu : G (z west) (z pivot)
  su : G (z south) (z pivot)
  ev : G (z east) (z mate)
  nv : G (z north) (z mate)
  uv : G (z pivot) (z mate)
  ws : G (z west) (z south)
  en : G (z east) (z north)
  wn : G (z west) (z north)
  se : G (z south) (z east)
  er : G (z east) (z right)
  nt : G (z north) (z upper)

namespace Diagram
variable (p : Diagram z G)
include p

lemma correction (i : ∀ x, (z x).val ∈ X) (h : ℝ) :
    Bonds G X (h^2*12) (adjust z h) := by
  have q (x y : Slot) (u : G (z x) (z y)) := Bonds.contact _ _ u (i x) (i y)
  have k := ((q _ _ p.ws).add (q _ _ p.en)).add (((q _ _ p.wn).add (q _ _ p.se)).scale (-1))
  have t := ((Bonds.constant (G:=G) (I:=X) 28).add
    ((k.add ((q _ _ p.er).add (q _ _ p.nt))).scale 2)).scale (h^2)
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,←sub_eq_add_neg,
    Complex.ofReal_ofNat] at t
  apply Bonds.loosen t
  norm_num

lemma energy (i : ∀ x, (z x).val ∈ X) (h : ℝ) (o : 0 ≤ δ) (a : ℝ) :
    Bonds G X (a^2*(1/4+δ*(|h| * 4))) (Second.physical (core z) (field z h) δ a) := by
  have q (x y : Slot) (u : G (z x) (z y)) := Bonds.contact _ _ u (i x) (i y)
  have t : Bonds G X (1/4) (1 - core z) := by
    have r := ((Bonds.constant (G:=G) (I:=X) 3).add (q _ _ p.uv)).scale (1/4)
    rw [core,Cross.ground,show med z false = z pivot from rfl,show med z true = z mate from rfl,
      show 1 - (1/4:ℂ) • (1 - Lee.dot (z pivot) (z mate)) =
        (1/4:ℂ) • ((3:ℂ) • 1 + Lee.dot (z pivot) (z mate)) by module]
    simpa only [smul_add] using (by norm_num at r;exact r : Bonds G X (1/4)
      ((1/4:ℂ) • (3:ℂ) • 1 + (1/4:ℂ) • Lee.dot (z pivot) (z mate)))
  have f := (((q _ _ p.wu).add (q _ _ p.su)).add ((q _ _ p.ev).add (q _ _ p.nv))).scale h
  have b := (t.add (f.scale δ)).scale (a^2)
  apply Bonds.loosen b
  rw [abs_of_nonneg (sq_nonneg a),abs_of_nonneg o]
  norm_num

end Diagram
end Tile
end Chiral
end Magnets
