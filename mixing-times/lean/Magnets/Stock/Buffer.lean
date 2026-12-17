import Magnets.Stock.Margin

/-! # Insulation from the exterior of a trial square -/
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

open AxisOrder
variable [Nonempty Λ] {w₀ w₁ : Edge d → ℝ} {z₀ : ℂ}

def Buffered (I T : Region d) := ∀ x ∈ I, ∀ y, Near 1 x y → y ∈ T

lemma Buffered.sub (p : Buffered I T) : I ⊆ T := fun _ h => p _ h _ (near_self _ _)

omit [Nonempty Λ] in
lemma Buffered.away (p : Buffered I T) (t : W ⊆ axial Λ) (h : W ∩ axial T = E) :
    Internal (Λ \ I) (W \ E) := by
  intro e k y m
  obtain ⟨l,n⟩ := mem_sdiff.mp k
  have q := t l
  refine mem_sdiff.mpr ⟨axial_internal _ _ q m,fun i => n ?_⟩
  rw [←h]
  refine mem_inter.mpr ⟨l,mem_axial.mpr ⟨?_,(mem_axial.mp q).2⟩⟩
  rcases mem_ends.mp m with rfl|rfl
  · exact ⟨p.sub i,p _ i _ (axial_short Λ e q)⟩
  exact ⟨p _ i _ (axial_short Λ e q).symm,p.sub i⟩

lemma Buffered.split (p : Buffered I T) (t : W ⊆ axial Λ) (h : W ∩ axial T = E)
    (w : Edge d → ℝ) :
    ∃ V : Op (Bits Λ), net Λ W w = net Λ E w + V ∧ Supported (Λ \ I) V := by
  have m : E ⊆ W := h ▸ inter_subset_left
  exact ⟨net Λ (W \ E) w,by unfold net;rw [add_comm,sum_sdiff m],
    net_local sdiff_subset (p.away t h)⟩

end Chiral
end Magnets
