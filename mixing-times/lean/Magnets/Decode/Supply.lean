import Magnets.Decode.Local
import Magnets.Barrier.Form
import Magnets.Block.Cost
import Gibbs.Small.Uncoupled

/-! # Positive penalties on fresh spins

Each circuit step introduces auxiliary Hamiltonians on unused spins.
Their joint ground states can be combined exactly.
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


structure Supply (c : Cells Λ Q) (X : Region d) (h : Site d → Op (Bits Λ)) : Prop where
  pos : ∀ x ∈ Q, (h x).PosSemidef
  supp : ∀ x ∈ Q, Supported (c.part x ∩ X) (h x)
  ground : ∃ ρ : State (Bits Λ), ∀ x ∈ Q, avg ρ (h x) = 0

lemma onsite_add (h f : Site d → Op (Bits Λ)) (I : Region d) :
    onsiteSum (h+f) I = onsiteSum h I + onsiteSum f I := by
  simp only [onsiteSum,Pi.add_apply,sum_add_distrib]

lemma onsite_turn (u : Gate (Bits Λ)) (h : Site d → Op (Bits Λ)) (I : Region d) :
    turn u (onsiteSum h I) = onsiteSum (turn u ∘ h) I := by
  simp only [onsiteSum,Function.comp_apply,map_sum]

lemma onsite_pos (i : I ⊆ Q) (p : ∀ x ∈ Q, (h x).PosSemidef) :
    (onsiteSum h I).PosSemidef := posSemidef_sum _ fun _ t => p _ (i t)

lemma onsite_mono (i : I ⊆ J) (j : J ⊆ Q) (p : ∀ x ∈ Q, (h x).PosSemidef) :
    (onsiteSum h J - onsiteSum h I).PosSemidef := by
  rw [onsiteSum,onsiteSum,←sum_sdiff_eq_sub i]
  exact onsite_pos (sdiff_subset.trans j) p

theorem join_grounds {ι : Type*} {s : Finset ι} {a : ι → Op (Bits Λ)}
    {z : ι → Region d} (i : ∀ x ∈ s, z x ⊆ Λ)
    (d : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (z x) (z y))
    (p : ∀ x ∈ s, Supported (z x) (a x))
    (g : ∀ x ∈ s, ∃ ρ : State (Bits Λ), avg ρ (a x) = 0) :
    ∃ ρ : State (Bits Λ), ∀ x ∈ s, avg ρ (a x) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(CKG.flat _).gibbs,by simp⟩
  | @insert x s m ih =>
    have l : s ⊆ insert x s := subset_insert _ _
    have k := mem_insert_self x s
    obtain ⟨ρ,r⟩ := ih (fun _ t => i _ (l t))
      (fun _ t _ u => d _ (l t) _ (l u)) (fun _ t => p _ (l t)) (fun _ t => g _ (l t))
    obtain ⟨ω,w⟩ := g x k
    obtain ⟨σ,j,_⟩ := join_exists ω ρ (i x k)
    refine ⟨σ,?_⟩
    intro y t
    rcases mem_insert.mp t with rfl|b
    · rw [avg,j.inside (p _ k)];exact w
    have a : z y ⊆ Λ \ z x := subset_sdiff.mpr ⟨i y t,d y t x k (by rintro rfl;contradiction)⟩
    rw [avg,j.outside ((p y t).weaken a)];exact r y b

namespace Supply

lemma zero (c : Cells Λ Q) (X : Region d) : Supply c X 0 :=
  ⟨fun _ _ => PosSemidef.zero,fun _ _ => local_zero _,(CKG.flat _).gibbs,
    fun _ _ => avg_zero _⟩

lemma add (a : Supply c X h) (b : Supply c Y f) (i : X ⊆ Λ) (m : Disjoint X Y)
    (t : X ⊆ Z) (l : Y ⊆ Z) : Supply c Z (h+f) := by
  refine ⟨fun _ j => (a.pos _ j).add (b.pos _ j),fun _ j =>
    ((a.supp _ j).weaken (inter_subset_inter (Subset.refl _) t)).add
      ((b.supp _ j).weaken (inter_subset_inter (Subset.refl _) l)),?_⟩
  obtain ⟨ρ,r⟩ := a.ground
  obtain ⟨ω,w⟩ := b.ground
  obtain ⟨σ,j,_⟩ := join_exists ρ ω i
  refine ⟨σ,fun x k => ?_⟩
  have u : c.part x ∩ Y ⊆ Λ \ X :=
    subset_sdiff.mpr ⟨inter_subset_left.trans (c.sub _ k),m.symm.mono_left inter_subset_right⟩
  rw [Pi.add_apply,avg_add,avg,avg,j.inside ((a.supp x k).weaken inter_subset_right),
    j.outside ((b.supp x k).weaken u)]
  exact (congrArg₂ (· + ·) (r x k) (w x k)).trans (add_zero _)

end Supply
end Chiral
end Magnets
