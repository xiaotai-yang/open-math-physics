import Magnets.Array.Colors

/-! # A real dressing circuit of depth 2d -/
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

open Purity
namespace ArrayModel
variable {e₁ e₂ e₃ : Edge d} {P D₁ : Site d → Op (Bits Λ)}
  {V₁ V₂ C₀ S₁ L₁ : Edge d → Op (Bits Λ)} {δ m : ℝ}

open Dress
variable {u₀ : Edge d → Gate (Bits Λ)}


def depth (d : ℕ) := Fintype.card (Hue d)

lemma depth_eq (d : ℕ) : depth d = 2*d := by
  simp [depth,Hue,mul_comm]

lemma assemble (b : X ⊆ c.blocks Q)
    (p : ∀ e ∈ axial Q, Supported (region c X e) (u₀ e).val)
    (z : ∀ e ∈ axial Q, Lee.Plain (u₀ e).val)
    (t : ∀ e ∈ axial Q, Tangent (u₀ e) (S₁ e) δ m) (o : 0 ≤ δ) :
    ∃ u, Sweep c X S₁ (axial Q) δ m (depth d) u := by
  suffices g : ∀ T : Finset (Hue d), ∃ u, Sweep c X S₁ (hueEdges Q T) δ m T.card u by
    simpa only [colored,card_univ,depth] using g univ
  intro T
  induction T using Finset.induction_on with
  | empty =>
    rw [show hueEdges Q ∅ = ∅ by ext; simp [hueEdges],card_empty]
    exact ⟨_,Sweep.empty b⟩
  | @insert i T n ih =>
    obtain ⟨v,l⟩ := ih
    have g : Layer (hueEdges Q {i}) (region c X) u₀ :=
      ⟨hue_apart c X i,fun _ h => p _ (hue_sub h),fun _ h => z _ (hue_sub h)⟩
    have h := Sweep.matching hue_sub b g (fun _ k => t _ (hue_sub k)) o
    rw [(hue_insert Q n).1,card_insert_of_notMem n]
    exact ⟨_,l.mul h (hue_insert Q n).2 o⟩

def rangeCap (d : ℕ) := 1+depth d
def localEdges (d : ℕ) := ((2*rangeCap d+1)^d)^2

lemma edge_count (t : Internal (patch Q (rangeCap d) x) E) :
    E.card ≤ localEdges d := by
  let J := patch Q (rangeCap d) x
  have j : J.card ≤ (2*rangeCap d+1)^d := by
    simpa only [card_singleton,one_mul] using hood_card Q {x} (rangeCap d)
  have g : E ⊆ J ×ˢ J := fun _ k => mem_product.mpr
    ⟨t _ k (left_in _),t _ k (right_in _)⟩
  rw [localEdges,sq]
  exact (card_le_card g).trans (by rw [card_product];exact Nat.mul_le_mul j j)

end ArrayModel
end Chiral
end Magnets
