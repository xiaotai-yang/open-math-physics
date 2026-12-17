import Magnets.Tile.Pair

/-! # The tile family meets the hypotheses of the quadratic simulation -/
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

lemma pad_dot (z : Sites Λ) (x y : Slot) :
    Supported (names (pads z)) (Lee.dot (z x) (z y)) :=
  dot_local (named (pad _ _)) (named (pad _ _))

lemma core_local (z : Sites Λ) : Supported (names (pads z)) (core z) :=
  ((Supported.one _).sub (pad_dot z pivot mate)).scale _

lemma field_local (z : Sites Λ) (h : ℝ) : Supported (names (pads z)) (field z h) :=
  (((pad_dot z west pivot).add (pad_dot z south pivot)).add
    ((pad_dot z east mate).add (pad_dot z north mate))).scale _

lemma native_local (z : Sites Λ) (h : ℝ) : Supported (names (pads z)) (native z h) := by
  have e := ((pad_dot z west south).add (pad_dot z east north)).sub
    ((pad_dot z west north).add (pad_dot z south east))
  exact (((Supported.one _).scale (-12)).add
    ((((pad_dot z west east).add (pad_dot z south north)).sub e).scale 2)).scale _

theorem Weave.devices (p : Weave c T Z r) (h : ℝ) :
    Second.Boxes c (live c (six T Z)) (live c (all T Z)) T (centerOf c Z)
      (fun i => names (pads (Z i))) (fun i => core (Z i))
      (fun i => field (Z i) h) (fun i => native (Z i) h) r (Cross.bound h) := by
  refine ⟨live_mono _ six_sub,p.placed.live,fun _ i => p.maps i,p.separate,?_,
    fun _ i => p.parts i,fun _ i => (p.singlets i).supp.weaken (p.fresh i),
    fun _ _ => core_local _,fun _ _ => field_local _ _,fun _ _ => native_local _ _,
    fun _ i => (p.singlets i).ne,fun _ i => Cross.data (p.singlets i) (p.far i) _⟩
  intro j t
  exact (names_mono (show pads (Z j) ⊆ all T Z from
    fun _ g => mem_biUnion.mpr ⟨_,t,g⟩)).trans subset_union_right

end Tile
end Chiral
end Magnets
