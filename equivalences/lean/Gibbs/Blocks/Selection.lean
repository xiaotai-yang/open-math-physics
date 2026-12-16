import Gibbs.Blocks.Contact

/-! # What is left after two passes on the same set of lines -/
noncomputable section
open Finset Real
namespace Gibbs.Blocks
open Exchange

variable {R s k w n : ℕ} {Λ G X Y : Region 2} {K c : ℝ}
  {B C E M N : Finset (Region 2)} {m L : Finset ℤ}
  {f : Finset (Region 2) → ℂ}

namespace Chart
variable {q : Chart}

open scoped Classical in
def evenSet (q : Chart) (E B : Finset (Region 2)) (m : Finset ℤ) (s : ℕ) :=
  (E\B).filter fun X => early m s (q.along X)

open scoped Classical in
def oddSet (q : Chart) (E B : Finset (Region 2)) (m : Finset ℤ) (s : ℕ) :=
  (E\B).filter fun X => late m s (q.along X)

def processed (q : Chart) (E B : Finset (Region 2)) (m : Finset ℤ) (s : ℕ) :=
  after B (q.evenSet E B m s) (q.oddSet E B m s)

lemma mem_even :
    X ∈ q.evenSet E B m s ↔ (X ∈ E ∧ X ∉ B) ∧ early m s (q.along X) :=
  by classical exact mem_filter.trans (and_congr_left' mem_sdiff)

lemma mem_odd :
    X ∈ q.oddSet E B m s ↔ (X ∈ E ∧ X ∉ B) ∧ late m s (q.along X) :=
  by classical exact mem_filter.trans (and_congr_left' mem_sdiff)

lemma processed_sub (b : B ⊆ E) : q.processed E B m s ⊆ E :=
  union_subset (union_subset b (fun _ a => (mem_even.mp a).1.1)) (fun _ a => (mem_odd.mp a).1.1)

lemma left_over :
    X ∈ E \ q.processed E B m s ↔ (X ∈ E ∧ X ∉ B) ∧ leave m s (q.along X) := by
  simp only [processed,after,mem_sdiff,mem_union,mem_even,mem_odd,leave]
  tauto

lemma disjoint_colors : Disjoint (B ∪ q.evenSet E B m s) (q.oddSet E B m s) := by
  apply disjoint_left.mpr
  intro X u v
  have b := mem_odd.mp v
  exact b.2.1 (mem_even.mp ((mem_union.mp u).resolve_left b.1.2)).2.1

end Chart

end Gibbs.Blocks
