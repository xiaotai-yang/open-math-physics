import Gibbs.Blocks.Schedule

/-! # Counting active intervals and the sites left for the last substitution -/
noncomputable section
open Finset Real
namespace Gibbs.Blocks
open Exchange

variable {R s k w n : ℕ} {Λ G X Y : Region 2} {K c : ℝ}
  {B C E M N : Finset (Region 2)} {m L : Finset ℤ}
  {f : Finset (Region 2) → ℂ}

namespace Chart
variable {q : Chart}

def band (m : Finset ℤ) (s : ℕ) :=
  m.biUnion (fun z => Icc (z-500*s:ℤ) (z+500*s))

lemma band_size (m : Finset ℤ) (h : 1 ≤ s) :
    (band m s).card ≤ m.card*(1001*s) := by
  apply card_biUnion_le.trans
  rw [← smul_eq_mul m.card,← sum_const]
  exact sum_le_sum fun z _ => by rw [Int.card_Icc]; omega

lemma in_band (h : 0 < s) (v : leave m s (q.along X)) :
    q.along X ∈ band m s := by
  obtain ⟨z,t,k⟩ := near_mark h v
  exact mem_biUnion.mpr ⟨z,t,mem_Icc.mpr k.symm⟩

def addresses (m L : Finset ℤ) : Finset Label := univ ×ˢ (m ×ˢ L)

lemma address_size (m L : Finset ℤ) : (addresses m L).card = 2*(m.card*L.card) := by
  simp [addresses]

lemma labeled (a : q.normal X ∈ m) (b : q.along X ∈ L) (s : ℕ) :
    q.label s X ∈ addresses m (L.image (slot s)) :=
  mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨a,mem_image_of_mem _ b⟩⟩

def location (l : Label) : Site 2 := fun i => if i = l.1 then l.2.1 else l.2.2

def setOfSites (m L : Finset ℤ) := (addresses m L).image location

lemma located (a : q.normal X ∈ m) (b : q.along X ∈ L) :
    q.point X ∈ setOfSites m L := by
  refine mem_image.mpr ⟨(q.axis X,q.normal X,q.along X),
    mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨a,b⟩⟩,?_⟩
  funext i
  change (if i = q.axis X then q.normal X else q.along X) = _
  split
  · subst i
    rfl
  · rename_i h
    rw [(axis_or i (q.axis X)).resolve_left h]
    rfl

end Chart

end Gibbs.Blocks
