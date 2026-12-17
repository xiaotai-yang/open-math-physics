import Magnets.Array.Sweep

/-! # Two matchings per coordinate direction -/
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


abbrev Hue (d : ℕ) := Fin d × Bool

noncomputable def tone (Q : Region d) (e : Edge d) : Option (Hue d) :=
  if h : e ∈ axial Q then some (Classical.choose (mem_axial.mp h).2,even e.1) else none

lemma same_direction (a : e ∈ axial Q) (b : e₁ ∈ axial Q)
    (h : tone Q e = tone Q e₁) :
    ∃ i, e.2 = step e.1 i ∧ e₁.2 = step e₁.1 i ∧ even e.1 = even e₁.1 := by
  rw [tone,tone,dif_pos a,dif_pos b] at h
  obtain ⟨u,v⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨_,Classical.choose_spec (mem_axial.mp a).2,by rw [u];exact Classical.choose_spec (mem_axial.mp b).2,v⟩

lemma apart_tone (a : e ∈ axial Q) (b : e₁ ∈ axial Q)
    (h : tone Q e = tone Q e₁) (n : e ≠ e₁) : Disjoint (ends e) (ends e₁) := by
  obtain ⟨i,u,v,w⟩ := same_direction a b h
  have j : e.1 ≠ e₁.1 := fun z => n (Prod.ext z (by rw [u,z,v]))
  refine disjoint_left.mpr fun x g t => ?_
  rcases mem_ends.mp g with rfl|rfl <;> rcases mem_ends.mp t with k|k
  · exact j k
  · rw [k] at w;exact opposite b w.symm
  · rw [←k] at w;exact opposite a w
  rw [u,v] at k
  exact j (funext fun l => add_right_cancel (congrFun k l))

def hueEdges (Q : Region d) (T : Finset (Hue d)) :=
  (axial Q).filter fun e => ∃ t ∈ T, tone Q e = some t

lemma colored (Q : Region d) : hueEdges Q univ = axial Q := by
  refine filter_true_of_mem (fun e m => ?_)
  rw [tone,dif_pos m]
  exact ⟨_,mem_univ _,rfl⟩

lemma hue_sub {T : Finset (Hue d)} : hueEdges Q T ⊆ axial Q := filter_subset _ _

lemma hue_apart (c : Cells Λ Q) (X : Region d) (z : Hue d) :
    Apart (hueEdges Q {z}) (region c X) := by
  intro e i f j n
  have a := hue_sub i
  have b := hue_sub j
  obtain ⟨u,h,t⟩ := (mem_filter.mp i).2
  obtain ⟨v,k,s⟩ := (mem_filter.mp j).2
  rw [mem_singleton.mp h] at t
  rw [mem_singleton.mp k] at s
  exact (subset_sdiff.mp (c.outside (axial_internal _ _ a)
    (axial_internal _ _ b) (apart_tone a b (t.trans s.symm) n))).2.mono
      inter_subset_left inter_subset_left

lemma hue_insert (Q : Region d) {T : Finset (Hue d)} {z : Hue d} (h : z ∉ T) :
    hueEdges Q (insert z T) = hueEdges Q T ∪ hueEdges Q {z} ∧
      Disjoint (hueEdges Q T) (hueEdges Q {z}) := by
  constructor
  · ext e
    simp only [hueEdges,mem_filter,mem_union,mem_insert,mem_singleton]
    aesop
  refine disjoint_left.mpr fun e t k => ?_
  obtain ⟨a,i,r⟩ := (mem_filter.mp t).2
  obtain ⟨b,u,l⟩ := (mem_filter.mp k).2
  exact h ((Option.some.inj (r.symm.trans l)).trans (mem_singleton.mp u) ▸ i)

end ArrayModel
end Chiral
end Magnets
