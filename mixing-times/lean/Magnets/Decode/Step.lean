import Magnets.Decode.Circuit
import Magnets.Decode.Supply

/-! # Composable simulations with cellwise control

A step expresses the new Hamiltonian B in the frame of A. A shift
of the energy origin is free. The circuit never touches the exterior.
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


structure ErrorTerms (c : Cells Λ Q) (h R : Site d → Op (Bits Λ)) (r : ℕ) (ε : ℝ) : Prop where
  loc : ∀ x ∈ Q, Supported (c.blocks (patch Q r x)) (R x)
  rel : ∀ x ∈ Q, Relative (onsiteSum h (patch Q r x)) (R x) ε

structure Step (c : Cells Λ Q) (X Y : Region d) (A B : Op (Bits Λ))
    (r : ℕ) (ε : ℝ) : Prop where
  grow : X ⊆ Y
  nn : 0 ≤ ε
  data : ∃ (u : Gate (Bits Λ)) (h R : Site d → Op (Bits Λ)) (w : ℂ),
    Circuit c Y r u ∧ Supply c (Y \ X) h ∧ ErrorTerms c h R r ε ∧
    turn u B = w • (1 : Op (Bits Λ)) + onsiteSum h Q + A + onsiteSum R Q

lemma ErrorTerms.weaken (p : ErrorTerms c h R r ε) (e : 0 ≤ ε)
    (a : ∀ x ∈ Q, (h x).PosSemidef) (l : r ≤ s) (o : ε ≤ η) : ErrorTerms c h R s η :=
  ⟨fun _ i => (p.loc _ i).weaken (c.mono (hood_mono l)),fun _ i =>
    ((p.rel _ i).up e (onsite_mono (hood_mono l) patch_sub a)).mono
      (onsite_pos patch_sub a) o⟩

lemma ErrorTerms.combine (p : ErrorTerms c h R r ε) (q : ErrorTerms c f g s η)
    (e : 0 ≤ ε) (o : 0 ≤ η) (z : Circuit c X r u) (t : Supply c Y f)
    (a : ∀ x ∈ Q, (h x).PosSemidef) (d : Disjoint X Y) :
    ErrorTerms c (h+f) (R+turn u ∘ g) (r+s) (ε+η) := by
  have v : ∀ x ∈ Q, (turn u ∘ f) x = f x := fun _ m =>
    turn_away z.supp ((t.supp _ m).weaken inter_subset_right) d
  constructor
  · intro x i
    exact ((p.loc x i).weaken (c.mono (hood_mono (Nat.le_add_right _ _)))).add
      ((z.spread patch_sub (q.loc x i)).weaken (c.mono (double_hood (le_of_eq (add_comm _ _)))))
  intro x i
  rw [onsite_add]
  apply Relative.add
  · apply (p.rel _ i).up e
    rw [add_sub_right_comm]
    exact (onsite_mono (hood_mono (Nat.le_add_right _ _)) patch_sub a).add
      (onsite_pos patch_sub t.pos)
  have b := (q.rel x i).turn u
  rw [onsite_turn,show onsiteSum (turn u ∘ f) (patch Q s x) = onsiteSum f (patch Q s x) from
    sum_congr rfl (fun _ m => v _ (patch_sub m))] at b
  apply b.up o
  rw [add_sub_assoc]
  exact (onsite_pos patch_sub a).add
    (onsite_mono (hood_mono (Nat.le_add_left _ _)) patch_sub t.pos)

namespace Step

lemma inside (p : Step c X Y A B r ε) : Y ⊆ c.blocks Q := by
  obtain ⟨_,_,_,_,k,_⟩ := p.data
  exact k.inside

lemma loosen (p : Step c X Y A B r ε) (l : r ≤ s) (o : ε ≤ η) : Step c X Y A B s η := by
  obtain ⟨u,h,R,w,k,m,n,d⟩ := p.data
  exact ⟨p.grow,p.nn.trans o,u,h,R,w,k.up (Subset.refl _) k.inside l,m,n.weaken p.nn m.pos l o,d⟩

lemma trans (p : Step c X Y A B r ε) (q : Step c Y Z B F s η) :
    Step c X Z A F (r+s) (ε+η) := by
  obtain ⟨u,h,R,w,k,m,n,d⟩ := p.data
  obtain ⟨v,f,g,b,t,a,l,e⟩ := q.data
  have i : Y ⊆ Λ := k.inside.trans (c.inside (Subset.refl _))
  have j : Disjoint Y (Z \ Y) := disjoint_left.mpr fun _ h y => (mem_sdiff.mp y).2 h
  refine ⟨p.grow.trans q.grow,add_nonneg p.nn q.nn,u*v,h+f,R+turn u ∘ g,w+b,
    k.mul t q.grow (Subset.refl _) t.inside,
    m.add a (sdiff_subset.trans i) (j.mono_left sdiff_subset)
      (sdiff_subset_sdiff q.grow (Subset.refl _)) (sdiff_subset_sdiff (Subset.refl _) p.grow),
    n.combine l p.nn q.nn k a m.pos j,?_⟩
  have z : turn u (onsiteSum f Q) = onsiteSum f Q := turn_away k.supp
    (local_sum (fun _ u => (a.supp _ u).weaken inter_subset_right)) j
  rw [turn_mul,e,map_add,map_add,map_add,map_smul,map_one,z,d,onsite_turn,onsite_add,
    onsite_add,add_smul]
  abel

end Step
end Chiral
end Magnets
