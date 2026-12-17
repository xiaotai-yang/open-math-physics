import Magnets.Array.Simulate
import Magnets.Device.Socket
import Magnets.Tiny.Decode
import Magnets.Tiny.Splitting

/-! # Registers for the encoded square -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity Remote Tiny ArrayModel
open scoped Kronecker
namespace Core
variable {F₀ F₁ : Site d → Embed Λ Four} {i j₀ : Λ}
  {a₁ : Op Four} {A₀ : Op Eight} {δ m : ℝ}


def pinsIn (c : Cells Λ Q) (X : Region d) (x : Site d) := c.part x ∩ X

structure Physical (c : Cells Λ Q) (X : Region d) (F : Site d → Embed Λ Four) : Prop where
  pins : c.pins ⊆ X
  sub : X ⊆ c.blocks Q
  reg : ∀ x ∈ Q, Register (c.part x ∩ (X \ c.pins)) (F x)

structure Prepared [Nonempty Λ] (c : Cells Λ Q) (X : Region d)
    (F : Site d → Embed Λ Four) : Prop where
  pins : c.pins ⊆ X
  sub : X ⊆ c.blocks Q
  reg : ∀ x ∈ Q, Register (pinsIn c X x) (F x)
  aux : ∀ x ∈ Q, Supported (c.part x ∩ (X \ c.pins)) (F x coreD)
  sign : ∀ x ∈ Q, F x orient = F x coreP * (Complex.I • bar c x)

lemma ap (c : Cells Λ Q) (X : Region d) : Apart Q (pinsIn c X) :=
  fun i a j b e => (c.disjoint i a j b e).mono inter_subset_left inter_subset_left

lemma part_subset (x : Site d) (c : Cells Λ Q) (X : Region d) :
    c.part x ∩ (X \ c.pins) ⊆ pinsIn c X x :=
  inter_subset_inter (Subset.refl _) sdiff_subset

lemma unit_step (g : Circuit c X 0 u) (A : Op (Bits Λ)) :
    Step c X X (turn u A) A 0 0 := by
  refine ⟨Subset.refl _,le_rfl,u,0,0,0,g,Supply.zero _ _,
    ⟨fun _ _ => local_zero _,fun _ _ => relative_norm
      (onsite_pos patch_sub (Supply.zero c X).pos) norm_zero.le⟩,?_⟩
  simp [onsiteSum]

lemma keep_step (p : Step c I X A (turn u B) r ε) (g : Circuit c X 0 u) :
    Step c I X A B r ε := by
  simpa only [Nat.add_zero,add_zero] using p.trans (unit_step g B)

variable [Nonempty Λ]
def key (c : Cells Λ Q) (x : Site d) : Λ := AxisOrder.pt Λ (c.key x)

lemma key_pin (c : Cells Λ Q) (k : x ∈ Q) : (key c x).val ∈ c.pins := by
  rw [key,AxisOrder.pt_val (c.key_in k)]
  exact mem_image_of_mem _ k

lemma key_local (c : Cells Λ Q) (k : x ∈ Q) : (key c x).val ∈ c.part x := by
  rw [key,AxisOrder.pt_val (c.key_in k)]
  exact c.loc x k

lemma pin_slot (c : Cells Λ Q) (x : Site d) :
    atSite (key c x) (mat Tiny.j) = Complex.I • bar c x := by
  rw [mat_j,map_smul];rfl

end Core
end Chiral
end Magnets
