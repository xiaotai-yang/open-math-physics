import Magnets.Tile.Triples
import Magnets.Routes.Step

/-! # Eliminating a full array of wire crossings in two steps -/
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

theorem Weave.triples (p : Weave c T Z r)
    (u : Respects (roots T Z) G₀) (v : Covers T Z G₀ G)
    (x : 0 < a) (e : 0 ≤ ε) (q : 60*b ≤ ε*a) (t : Stock c G₀ r b A) :
    ∃ B, Stock c G r (9*b) B ∧
      Step c (live c (roots T Z)) (live c (six T Z)) A
        (B + (↑(a^2):ℂ) • ∑ i ∈ T, rods (Z i)) r ε := by
  obtain ⟨U,y⟩ := p.label (run Z)
  obtain ⟨L,h⟩ := p.label (fun l => axisRod (Z l.1) l.2)
  obtain ⟨B,m,k⟩ := sprout_step (p.bundles y) (p.sprout y h) u (contacts y u v) x e q t
  rw [expand_traces y,p.price h] at k
  exact ⟨B,m,k⟩

def Crossing (ι : Type) (d M r : ℕ) (b ε w : ℝ) :=
  ∀ {Λ Q : Region d} {c : Cells Λ Q} {T : Finset ι} {Z : ι → Sites Λ}
    {G₀ G : Λ → Λ → Prop} {A : Op (Bits Λ)},
    (∀ x ∈ Q, (c.part x).card ≤ M) → Weave c T Z r →
    Respects (roots T Z) G₀ → Covers T Z G₀ G → (∀ i ∈ T, Diagram (Z i) G) →
    Stock c G₀ r b A → ∃ B, Step c (live c (roots T Z)) (live c (all T Z)) A B (4*r) ε ∧
      Stock c G r w B

theorem crossing (ι : Type) (d M r : ℕ) (o : 0 ≤ b) (e : 0 < ε) :
    ∃ w, 0 ≤ w ∧ Crossing ι d M r b ε w := by
  have g : 0 < ε/2 := by positivity
  obtain ⟨a,k,h⟩ := choose_amp b o g
  let y := Real.sqrt (a^2/2)
  have s : a^2 = 2*y^2 := by unfold y;rw [sq_sqrt (by positivity)];ring
  obtain ⟨δ,l,m⟩ := Second.tune M (Cross.bound y) (9*b+M*(y^2*12)) g
  have j := m.nn
  refine ⟨9*b+M*(y^2*12)+M*(l^2*(1/4+δ*(|y| * 4))),by positivity,?_⟩
  intro Λ Q c T Z G₀ G A t p u v w q
  obtain ⟨B,f,z⟩ := p.triples u v k g.le h q
  obtain ⟨C,n,i⟩ := p.replace t w y a s g.le m f
  exact ⟨C,(z.trans n).loosen (by omega) (by linarith),i⟩

end Tile
end Chiral
end Magnets
