import Gibbs.Blocks.Batches

/-! # Two passes at either scale, with earlier changes outside every fine block -/
noncomputable section
open Finset Real
namespace Gibbs.Blocks
open Exchange

variable {R s k w n : ℕ} {Λ G X Y : Region 2} {K c : ℝ}
  {B C E M N : Finset (Region 2)} {m L : Finset ℤ}
  {f : Finset (Region 2) → ℂ}

namespace Chart
variable {q : Chart}

def coarse (q : Chart) (E : Finset (Region 2)) (m : Finset ℤ) (w : ℕ) :=
  q.processed E ∅ m w

def fine (q : Chart) (E : Finset (Region 2)) (m : Finset ℤ) (w s : ℕ) :=
  q.processed E (q.coarse E m w) (refineMarks m w) s

lemma Fits.refined (e : q.Fits Λ G E m R w) (h : 0 < s) (u : R ≤ s) (v : s ≤ w) :
    q.Avoids Λ E (q.coarse E m w) (refineMarks m w) s := by
  intro X a p Y b
  by_contra k
  have z : Y ∈ E := processed_sub (empty_subset E) b
  have g : far m (100*s) (q.along X) := fun _ l => p _ (original_marks l)
  have y := e.contact u v (mem_sdiff.mp a).1 z g k
  have l := still_inside (h.trans_le v) (left_over.mp a).2 p y.2.2
  exact (mem_sdiff.mp (left_over.mpr ⟨⟨z,notMem_empty _⟩,l⟩)).2 b

lemma Fits.iterate (e : q.Fits Λ G E m R w) (h : 0 < s) (u : R ≤ s) (v : s ≤ w)
    (t : m ⊆ L) (b : B ⊆ E) (a : q.Avoids Λ E B L s) (p : Prices Λ G E R K c f)
    {U : Finset Label} (k : ∀ X ∈ E\B, q.label s X ∈ U) :
    ‖f (q.processed E B L s)-f B‖ ≤ 2*(U.card:ℝ)*(K*exp (-c*s)) :=
  two_pass p u b (fun _ x => (mem_even.mp x).1.1) (fun _ x => (mem_odd.mp x).1.1)
    disjoint_colors (e.left h u v t a) (e.right h u v t B)
    (fun X x => k X (mem_sdiff.mpr (mem_even.mp x).1))
    (fun X x => k X (mem_sdiff.mpr (mem_odd.mp x).1))

end Chart

end Gibbs.Blocks
