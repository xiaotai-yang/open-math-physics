import Gibbs.Grid.Zone

/-! # The same collar works for every layer, including the first -/
noncomputable section
open Finset
namespace Gibbs
namespace Grid
variable {d r s z k M : ℕ} {Λ X Y I S P Q : Region d} {x y p q : Site d}

def ringBox (Λ : Region d) (z : ℕ) (p : Site d) := wide Λ z p \ box Λ z p

def retain (Λ : Region d) (z r : ℕ) (X : Region d) (p : Site d) :=
  ringBox Λ z p ∩ trim Λ X r

def missing (Λ : Region d) (z : ℕ) (X : Region d) (p : Site d) :=
  ringBox Λ z p \ X

def area (Λ : Region d) (z r : ℕ) (X : Region d) (p : Site d) :=
  (Λ \ wide Λ z p) ∪ retain Λ z r X p ∪ box Λ z p

def before (Λ : Region d) (z : ℕ) (X : Region d) (p : Site d) (Y : Region d) :=
  (Y \ wide Λ z p) ∪ (wide Λ z p ∩ X)

lemma area_sub : area Λ z r X p ⊆ Λ :=
  union_subset (union_subset sdiff_subset
    (inter_subset_left.trans (sdiff_subset.trans wide_sub))) (box_sub.trans wide_sub)

lemma missing_sub : missing Λ z X p ⊆ Λ :=
  sdiff_subset.trans (sdiff_subset.trans wide_sub)

lemma spare : (Λ \ wide Λ z p) ∪ missing Λ z X p ∪ box Λ z p ⊆ Λ :=
  union_subset (union_subset sdiff_subset missing_sub) (box_sub.trans wide_sub)

lemma band_away : Apart r (retain Λ z r X p) (missing Λ z X p) := by
  intro x i y j a
  exact (mem_sdiff.mp j).2 ((trim_mem.mp (mem_inter.mp i).2).2 y (missing_sub j) a)

lemma before_sub (y : Y ⊆ Λ) : before Λ z X p Y ⊆ Λ :=
  union_subset (sdiff_subset.trans y) (inter_subset_left.trans wide_sub)

lemma before_union : before Λ z X p Y ⊆ Y ∪ wide Λ z p :=
  union_subset_union sdiff_subset inter_subset_left

lemma before_cover : Λ \ before Λ z X p Y ⊆
    ((Λ \ wide Λ z p) \ Y) ∪ box Λ z p ∪ missing Λ z X p := by
  intro x i
  obtain ⟨u,v⟩ := mem_sdiff.mp i
  by_cases b : x ∈ wide Λ z p
  · by_cases f : x ∈ box Λ z p
    · exact mem_union_left _ (mem_union_right _ f)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨b,f⟩,
      fun l => v (mem_union_right _ (mem_inter.mpr ⟨b,l⟩))⟩)
  exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨u,b⟩,fun g => v (mem_union_left _ (mem_sdiff.mpr ⟨g,b⟩))⟩))

lemma Tracks.output (t : Tracks Λ z r X P Y) (b : p ∈ P) (y : Y ⊆ Λ) :
    Y ⊆ area Λ z r X p ∧ Disjoint Y (missing Λ z X p) := by
  constructor
  · intro x i
    by_cases a : x ∈ wide Λ z p
    · by_cases g : x ∈ box Λ z p
      · exact mem_union_right _ g
      exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
        ⟨mem_sdiff.mpr ⟨a,g⟩,(t.keep p b x i a).resolve_right g⟩))
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨y i,a⟩))
  · apply disjoint_left.mpr
    intro x i m
    obtain ⟨u,v⟩ := mem_sdiff.mp m
    obtain ⟨j,k⟩ := mem_sdiff.mp u
    exact v (trim_sub ((t.keep p b x i j).resolve_right k))

end Grid
end Gibbs
