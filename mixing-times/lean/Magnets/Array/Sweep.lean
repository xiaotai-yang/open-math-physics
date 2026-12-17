import Magnets.Array.Algebra

/-! # A short product of matching layers

The same large circuit acts on every term. On each given term its
action is exactly that of a bounded number of gates in a patch.
-/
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


structure Sweep (c : Cells Λ Q) (X : Region d) (S : Edge d → Op (Bits Λ))
    (E : Finset (Edge d)) (δ m : ℝ) (r : ℕ) (u : Gate (Bits Λ)) : Prop where
  cir : Circuit c X r u
  effect : ∀ x ∈ Q, ∀ k A, Supported (c.blocks (patch Q k x)) A →
    ∃ J ⊆ E, (∀ e ∈ E, x ∈ ends e → e ∈ J) ∧ Internal (patch Q (k+r) x) J ∧
      ∃ v : Gate (Bits Λ), Tangent v (∑ e ∈ J, S e) δ (envelope m J.card) ∧
        turn u A = turn v A

lemma Sweep.empty (h : X ⊆ c.blocks Q) : Sweep c X S₁ ∅ δ m 0 1 := by
  refine ⟨Circuit.one h,?_⟩
  intro x t k A i
  refine ⟨∅,Subset.refl _,fun _ j _ => j,by simp [Internal],1,?_,rfl⟩
  simpa only [sum_empty,card_empty,envelope,pow_zero,sub_self] using
    (Tangent.one (μ:=Bits Λ) δ)

lemma Sweep.mul (p : Sweep c X S₁ E δ m r u) (q : Sweep c X S₁ W δ m s v)
    (d : Disjoint E W) (o : 0 ≤ δ) : Sweep c X S₁ (E ∪ W) δ m (r+s) (u*v) := by
  refine ⟨p.cir.mul q.cir (Subset.refl _) (Subset.refl _) p.cir.inside,?_⟩
  intro x t k A i
  obtain ⟨J,j,cj,ij,w,a,g⟩ := q.effect x t k A i
  obtain ⟨I,l,ci,ii,z,b,h⟩ := p.effect x t (k+s) (turn v A)
    ((q.cir.spread patch_sub i).weaken (c.mono (double_hood le_rfl)))
  have y := d.mono l j
  refine ⟨I ∪ J,union_subset_union l j,?_,?_,z*w,?_,?_⟩
  · intro e t g
    exact mem_union.mpr ((mem_union.mp t).imp (fun r => ci _ r g) (fun r => cj _ r g))
  · intro e t
    rcases mem_union.mp t with g|g
    · exact (ii e g).trans (hood_mono (by omega))
    exact (ij e g).trans (hood_mono (by omega))
  · rw [card_union_of_disjoint y,sum_union y,←envelope_add]
    exact b.mul a o
  rw [turn_mul,turn_mul,h,g]

lemma Sweep.matching (b : W ⊆ axial Q) (l : X ⊆ c.blocks Q)
    (p : Layer W (region c X) u₀)
    (t : ∀ e ∈ W, Tangent (u₀ e) (S₁ e) δ m) (o : 0 ≤ δ) :
    Sweep c X S₁ W δ m 1 p.gate := by
  have w : Short 1 W := fun _ t => axial_short _ _ (b t)
  refine ⟨p.circuit l (fun _ _ => inter_subset_right)
    (fun e t _ h k => c.spread (axial_internal _ _ (b t)) (w.small ⟨e,t⟩)
      inter_subset_left h k),?_⟩
  intro x i k A q
  let J := crossEdges W (patch Q k x)
  have j : J ⊆ W := filter_subset _ _
  refine ⟨J,j,fun _ h g => mem_filter.mpr ⟨h,not_disjoint_iff.mpr ⟨x,center i,g⟩⟩,
    ?_,(p.sub j).gate,(p.sub j).tangent (fun _ h => t _ (j h)) o,p.restrict j q ?_⟩
  · intro e g y h
    obtain ⟨z,m,n⟩ := not_disjoint_iff.mp (mem_filter.mp g).2
    exact mem_patch.mpr ⟨axial_internal _ _ (b (j g)) h,
      (mem_patch.mp m).2.trans (w.small ⟨e,j g⟩ z n y h)⟩
  intro e g u
  have y : Disjoint (patch Q k x) (ends e) :=
    Classical.byContradiction fun n => u (mem_filter.mpr ⟨g,n⟩)
  exact ((subset_sdiff.mp (c.outside (axial_internal _ _ (b g)) patch_sub y.symm)).2).mono_left
    inter_subset_left

end ArrayModel
end Chiral
end Magnets
