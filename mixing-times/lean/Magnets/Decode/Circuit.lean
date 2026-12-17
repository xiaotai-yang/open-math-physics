import Magnets.Decode.Local
import Magnets.Decode.Real

/-! # Local real circuits on blocks

It is enough to check backwards propagation of a single Pauli test.
All distances here are in the logical square, even in intermediate devices.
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

structure Circuit (c : Cells Λ Q) (X : Region d) (r : ℕ) (u : Gate (Bits Λ)) : Prop where
  real : Lee.Plain u.val
  inside : X ⊆ c.blocks Q
  supp : Supported X u.val
  light : ∀ x ∈ Q, ∀ i : Λ, i.val ∈ c.part x → ∀ a : Axis,
    Supported (c.blocks (patch Q r x)) (turn u⁻¹ (onsite Λ (i,a)))

namespace Circuit
variable (p : Circuit c X r u)

lemma one (h : X ⊆ c.blocks Q) : Circuit c X 0 1 := by
  refine ⟨Lee.Plain.one,h,Supported.one _,?_⟩
  intro x t i m a
  rw [inv_one,turn_one]
  exact Supported.onsite _ (c.of_mem (center t) m) _

include p

lemma preserves : Preserves u (c.blocks Q) := preserves_of_support (p.supp.weaken p.inside)

lemma up (i : X ⊆ Y) (j : Y ⊆ c.blocks Q) (l : r ≤ s) : Circuit c Y s u :=
  ⟨p.real,j,p.supp.weaken i,fun _ m _ h a =>
    (p.light _ m _ h a).weaken (c.mono (hood_mono l))⟩

lemma growth (h : Supported I A) (k : ∀ x ∈ Q, ¬Disjoint I (c.part x) → x ∈ J) :
    Supported (I ∪ c.blocks (hood Q J r)) (turn u A) := by
  intro i m
  obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp m).2)
  by_cases t : i.val ∈ X
  · obtain ⟨x,e,w⟩ := mem_biUnion.mp (p.inside t)
    have f : Disjoint I (c.blocks (patch Q r x)) := by
      refine (disjoint_biUnion_right ..).mpr fun y z => ?_
      by_contra g
      exact b (c.of_mem (mem_hood.mpr ⟨e,y,k y (patch_sub z) g,(mem_patch.mp z).2.symm⟩) w)
    exact turn_local (local_commute h (p.light _ e i w _) f)
      (local_commute h (p.light _ e i w _) f)
  exact turn_far p.supp t (h.off _ a)

lemma spread (i : I ⊆ Q) (h : Supported (c.blocks I) A) :
    Supported (c.blocks (hood Q I r)) (turn u A) := by
  refine (p.growth h (J:=I) ?_).weaken (union_subset (c.mono (sub_hood i)) (Subset.refl _))
  intro x t g
  exact Classical.byContradiction fun n => g ((subset_sdiff.mp (c.away i t n)).2.symm)

lemma inverse (i : I ⊆ Q) (h : Supported (c.blocks I) A) :
    Supported (c.blocks (hood Q I r)) (turn u⁻¹ A) := by
  have l : Supported X (u⁻¹).val := supported_star p.supp
  intro j m
  have a := (mem_sdiff.mp m).2
  by_cases t : j.val ∈ X
  · obtain ⟨x,e,w⟩ := mem_biUnion.mp (p.inside t)
    have y : Disjoint (c.blocks I) (c.blocks (patch Q r x)) :=
      (subset_sdiff.mp (c.outside patch_sub i (misses_patch
        (fun o => a (c.of_mem o w)) e))).2.symm
    have f (b : Axis) : Commute A (turn (u⁻¹)⁻¹ (onsite Λ (j,b))) := by
      rw [inv_inv]
      have v := p.spread (singleton_subset_iff.mpr e)
        (Supported.onsite j (c.of_mem (mem_singleton_self x) w) b)
      exact local_commute h v y
    exact turn_local (f _) (f _)
  exact turn_far l t (h.off _ (fun z => a (c.mono (sub_hood i) z)))

lemma mul (q : Circuit c Y s v) (x : X ⊆ Z) (y : Y ⊆ Z) (z : Z ⊆ c.blocks Q) :
    Circuit c Z (r+s) (u*v) := by
  refine ⟨p.real.mul q.real,z,(p.supp.weaken x).mul (q.supp.weaken y),?_⟩
  intro a t i h j
  rw [_root_.mul_inv_rev,turn_mul]
  exact (q.inverse patch_sub (p.light a t i h j)).weaken (c.mono (double_hood le_rfl))

end Circuit
end Chiral
end Magnets
