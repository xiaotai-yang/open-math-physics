import Magnets.Stock.Tetra

/-! # Four exchange spins in each cell and their required edges -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open Remote Double Tiny
variable {S T₀ J₀' : Finset Λ} {p₀ : Site d → Two → Λ}
  {F₀ : Site d → Embed Λ Four}


structure Placed (c : Cells Λ Q) (S : Finset Λ) : Prop where
  free : ∀ i ∈ S, i.val ∉ c.pins
  inside : ∀ i ∈ S, i.val ∈ c.blocks Q

lemma Placed.live (t : Placed c S) : live c S ⊆ c.blocks Q := live_sub t.inside

def Respects (S : Finset Λ) (G : Λ → Λ → Prop) :=
  ∀ i j, G i j → i ∈ S ∧ j ∈ S ∧ i ≠ j

def Layout (c : Cells Λ Q) (S : Finset Λ) (G : Λ → Λ → Prop)
    (p : Site d → Two → Λ) :=
  Placed c S ∧
  (∀ x ∈ Q, Function.Injective (p x)) ∧
  (∀ x ∈ Q, ∀ i, p x i ∈ S ∧ (p x i).val ∈ c.part x) ∧
  (∀ x ∈ Q, ∀ i j, i ≠ j → G (p x i) (p x j)) ∧
  (∀ e ∈ axial Q, ∀ i j, G (p e.1 i) (p e.2 j))

namespace Layout
variable (p : Layout c S G p₀)
include p

lemma fit (i : x ∈ Q) : ∀ j, (p₀ x j).val ∈ c.part x := fun j => (p.2.2.1 _ i j).2

lemma ports (h : Q.Nonempty) :
    ∃ F : Site d → Embed Λ Four, Core.Physical c (live c S) F ∧
      ∀ x ∈ Q, QuadPort (p₀ x) (F x) := by
  have r (x : Site d) (i : x ∈ Q) :
      ∃ F : Embed Λ Four, Register (c.part x ∩ (live c S \ c.pins)) F ∧
        QuadPort (p₀ x) F := by
    apply four_inside (p.2.1 x i)
    intro j
    obtain ⟨a,b⟩ := p.2.2.1 x i j
    exact mem_inter.mpr ⟨b,mem_sdiff.mpr ⟨live_in _ a,p.1.free _ a⟩⟩
  obtain ⟨x,i⟩ := h
  obtain ⟨v,_,_⟩ := r _ i
  letI : Nonempty (Embed Λ Four) := ⟨v⟩
  choose! F m k using r
  exact ⟨F,⟨live_pins _ _,p.1.live,m⟩,k⟩

lemma cores (q : ∀ x ∈ Q, QuadPort (p₀ x) (F₀ x)) :
    Stock c G 1 2 (onsiteSum (Core.atCore F₀ coreD) Q) :=
  ⟨_,rfl,fun _ i => ((q _ i).tetra_price (p.fit i) (p.2.2.2.1 _ i)).widen
    (c.of_mem (center i))⟩

lemma transfers (l : Core.Physical c (live c S) F₀)
    (q : ∀ x ∈ Q, QuadPort (p₀ x) (F₀ x)) (f : Two → Two → ℤ) (w : ℝ) :
    Stock c G 1 (AxisOrder.degreeBound d * (|w| * fee f))
      (∑ e ∈ axial Q, Core.jointOf F₀ ((w:ℂ) • transfer f) e) := by
  refine Stock.edges (mul_nonneg (abs_nonneg _) (fee_nn f)) ?_
  intro e i
  obtain ⟨a,b⟩ := (mem_axial.mp i).1
  have t := Core.together (fun _ i => l.main i) i
  rw [Core.joint_eq t,map_smul]
  exact (joint_fee t (q _ a) (q _ b) f (fun _ => c.of_mem (left_in _) (p.fit a _))
    (fun _ => c.of_mem (right_in _) (p.fit b _)) (p.2.2.2.2 _ i)).scale _

end Layout
end Chiral
end Magnets
