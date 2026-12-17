import Magnets.Stock.Group

/-! # Physical names of the vertices of a device graph -/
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

def names (S : Finset Λ) : Region d := S.image Subtype.val
def live (c : Cells Λ Q) (S : Finset Λ) := c.pins ∪ names S

lemma named (p : i ∈ S) : i.val ∈ names S := mem_image_of_mem _ p

lemma mem_names : i.val ∈ names S ↔ i ∈ S := by
  refine ⟨fun t => ?_,named⟩
  obtain ⟨u,h,g⟩ := mem_image.mp t
  exact Subtype.ext g ▸ h

lemma names_sub (S : Finset Λ) : names S ⊆ Λ := by
  intro _ t
  obtain ⟨v,_,rfl⟩ := mem_image.mp t
  exact v.property

lemma names_mono (t : S ⊆ T₀) : names S ⊆ names T₀ := image_mono _ t

lemma names_disjoint (t : Disjoint S T₀) : Disjoint (names S) (names T₀) := by
  refine disjoint_left.mpr fun _ m k => ?_
  obtain ⟨i,j,rfl⟩ := mem_image.mp m
  exact disjoint_left.mp t j (mem_names.mp k)

lemma names_size (S : Finset Λ) : (names S).card = S.card :=
  card_image_of_injective _ Subtype.val_injective

lemma live_pins (c : Cells Λ Q) (S : Finset Λ) : c.pins ⊆ live c S := subset_union_left
lemma live_mono (c : Cells Λ Q) (t : S ⊆ T₀) : live c S ⊆ live c T₀ :=
  union_subset_union (Subset.refl _) (names_mono t)

lemma live_in (c : Cells Λ Q) (m : i ∈ S) : i.val ∈ live c S :=
  mem_union_right _ (named m)

lemma names_subset (p : ∀ i ∈ S, i.val ∈ X) : names S ⊆ X := by
  intro _ t
  obtain ⟨i,m,rfl⟩ := mem_image.mp t
  exact p i m

lemma live_sub (p : ∀ i ∈ S, i.val ∈ c.blocks Q) : live c S ⊆ c.blocks Q :=
  union_subset c.pins_sub (names_subset p)

lemma stock_local (p : Bonds G X a A) (m : ∀ i j, G i j → i ∈ S ∧ j ∈ S) :
    Supported (names S) A := by
  induction p with
  | constant => exact (Supported.one _).scale _
  | contact _ _ g _ _ => exact dot_local (named (m _ _ g).1) (named (m _ _ g).2)
  | add _ _ h y => exact h.add y
  | scale _ _ h => exact h.scale _
  | loosen _ _ h => exact h

lemma Step.more (p : Step c I X A B r ε) (l : X ⊆ Y) (t : Y ⊆ c.blocks Q) :
    Step c I Y A B r ε := by
  obtain ⟨u,h,R,w,k,m,n,g⟩ := p.data
  have z : X \ I ⊆ Y \ I := sdiff_subset_sdiff l (Subset.refl _)
  exact ⟨p.grow.trans l,p.nn,u,h,R,w,k.up l t le_rfl,
    ⟨m.pos,fun _ i => (m.supp _ i).weaken (inter_subset_inter (Subset.refl _) z),m.ground⟩,
    n,g⟩

end Chiral
end Magnets
