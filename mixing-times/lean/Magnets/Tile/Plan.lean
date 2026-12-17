import Magnets.Tile.Crossing
import Magnets.Routes.Theorem
import Magnets.Stock.Synthesis
import Magnets.Stock.Source

/-! # Putting the deterministic reductions in order

The remaining hypotheses of a Plan involve only finite graphs and
lattice coordinates. No thermal or operator inequality remains in them.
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

variable {z : Sites Λ} {Z : ι → Sites Λ} {x₀ y₀ : Slot} {t₀ : Bool} {a₁' : ℝ}

lemma roots_sub : roots T Z ⊆ all T Z := by
  intro i h
  obtain ⟨l,k,b,rfl⟩ := get_root h
  exact used k _

def RoutesTo (c : Cells Λ Q) (S T : Finset Λ) (G G' : Λ → Λ → Prop) :=
  ∃ U : Λ → Finset Λ, Bundles c S U ∧ (∀ i ∈ S, Tract G' i (U i)) ∧
    Reaches U G G' ∧ expand S U ⊆ T

def Fills (c : Cells Λ Q) (T : Finset ι) (Z : ι → Sites Λ) (G : Λ → Λ → Prop) :=
  ∃ S D p, Layout c S D p ∧ Respects S D ∧ RoutesTo c S (roots T Z) D G

def Drawn (c : Cells Λ Q) (T : Finset ι) (Z : ι → Sites Λ) (G : Λ → Λ → Prop) :=
  Respects (all T Z) G ∧ (∀ i ∈ T, Diagram (Z i) G) ∧
    ∃ U, Bundles c (all T Z) U ∧ (∀ i ∈ all T Z, Tract Adjacent i (U i)) ∧
      Reaches U G Adjacent

def Plan (ι : Type) (c : Cells Λ Q) (r : ℕ) :=
  ∃ (T : Finset ι) (Z : ι → Sites Λ) (G₀ G : Λ → Λ → Prop),
    Weave c T Z r ∧ Fills c T Z G₀ ∧ Respects (roots T Z) G₀ ∧ Covers T Z G₀ G ∧ Drawn c T Z G

def span (d M r : ℕ) := ArrayModel.rangeCap d + M*r + 4*r + M*r

theorem compile (ι : Type) (d M : ℕ) (v : 1 ≤ r) (k : 0 < K) (e : 0 < ε) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ {Λ Q : Region d} [Nonempty Λ] {c : Cells Λ Q},
      Q.Nonempty → (∀ x ∈ Q, (c.part x).card ≤ M) → Plan ι c r →
      ∃ X A, Step c c.pins X (model c K) A (span d M r) ε ∧ Stock c Adjacent r b A := by
  have t : 0 < ε/4 := by positivity
  obtain ⟨b₀,e₀,j⟩ := initial d k t
  obtain ⟨b₁,e₁,l⟩ := route d M M r e₀ t
  obtain ⟨b₂,e₂,q⟩ := crossing ι d M r e₁ t
  obtain ⟨b₃,e₃,n⟩ := route d M M r e₂ t
  refine ⟨_,e₃,?_⟩
  intro Λ Q o c h u p
  obtain ⟨T,Z,G₀,G,w,f,g,y,a,s,U,m₀,r₀,i⟩ := p
  obtain ⟨S,D,p₀,p₁,g₁,U₁,m₁,r₁,v₁,x⟩ := f
  obtain ⟨A₀,k₀,t₀⟩ := j h p₁
  obtain ⟨A₁,k₁,t₁⟩ := l.realize u m₁ r₁ g₁ v₁ (t₀.up v le_rfl) x (w.placed.sub roots_sub)
  obtain ⟨A₂,k₂,t₂⟩ := q u w g y s t₁
  obtain ⟨A₃,k₃,t₃⟩ := n u m₀ (fun i t => ⟨r₀ i t,m₀.bounded u t⟩) a i t₂
  exact ⟨_,A₃,(((k₀.trans k₁).trans k₂).trans k₃).loosen le_rfl (by linarith),t₃⟩

def Blueprint (ι : Type) (L M r : ℕ) :=
  ∀ n k : ℕ, L*(n+1) ≤ k → ∀ (N : ℕ) (a : Site 2), cube a k ⊆ box 2 N →
    ∃ c : Cells (box 2 N) (box 2 n), Buffered (c.blocks (box 2 n)) (cube a k) ∧
      (∀ x ∈ box 2 n, (c.part x).card ≤ M) ∧ Plan ι c r

attribute [local instance] box_nonempty

theorem conclusion (p : Blueprint ι L M r) (l : 0 < L) (t : 1 ≤ r) :
    SubcriticalHeisenberg := by
  apply of_synthesis (M:=M) (s:=span 2 M r) (r:=r) l
  intro K k ε e
  obtain ⟨b,y,w⟩ := compile ι 2 M t k e
  refine ⟨b,y,fun n k v N a g => ?_⟩
  obtain ⟨c,u,h,m⟩ := p _ _ v _ _ g
  obtain ⟨X,A,z,j⟩ := w (box_cube _ _).nonempty h m
  exact ⟨c,X,A,u,h,z,j⟩

end Tile
end Chiral
end Magnets
