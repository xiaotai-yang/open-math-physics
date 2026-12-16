import Gibbs.Blocks.Selection

/-! # The two batches have the necessary clean margins -/
noncomputable section
open Finset Real
namespace Gibbs.Blocks
open Exchange

variable {R s k w n : ℕ} {Λ G X Y : Region 2} {K c : ℝ}
  {B C E M N : Finset (Region 2)} {m L : Finset ℤ}
  {f : Finset (Region 2) → ℂ}

namespace Chart
variable {q : Chart}

def Avoids (q : Chart) (Λ : Region 2) (E B : Finset (Region 2))
    (L : Finset ℤ) (s : ℕ) : Prop :=
  ∀ X ∈ E\B, far L (100*s) (q.along X) → ∀ Y ∈ B, Disjoint Y (hood Λ X (15*s))

lemma Fits.left (e : q.Fits Λ G E m R w) (h : 0 < s) (u : R ≤ s) (v : s ≤ w)
    (t : m ⊆ L) (a : q.Avoids Λ E B L s) :
    Batch Λ G s B (q.evenSet E B L s) (q.label s) := by
  have z {X} (x : X ∈ q.evenSet E B L s) := clear_point h (.inl (mem_even.mp x).2)
  have y {X} (x : X ∈ q.evenSet E B L s) : far m (100*s) (q.along X) :=
    fun _ l => z x _ (t l)
  refine ⟨fun _ x _ b => e.same h u (mem_even.mp x).1.1 (mem_even.mp b).1.1,
    fun _ x => e.inside _ (mem_even.mp x).1.1 s u v (y x),
    fun _ x => a _ (mem_sdiff.mpr (mem_even.mp x).1) (z x),?_⟩
  intro X x Y b
  exact e.disjoint u v (mem_even.mp x).1.1 (mem_even.mp b).1.1 (y x) h
    (iff_of_true (mem_even.mp x).2.1 (mem_even.mp b).2.1)

lemma Fits.right (e : q.Fits Λ G E m R w) (h : 0 < s) (u : R ≤ s) (v : s ≤ w)
    (t : m ⊆ L) (B : Finset (Region 2)) :
    Batch Λ G s (E\q.processed E B L s) (q.oddSet E B L s) (q.label s) := by
  have y {X} (x : X ∈ q.oddSet E B L s) : far m (100*s) (q.along X) :=
    fun _ l => clear_point h (.inr (mem_odd.mp x).2) _ (t l)
  refine ⟨fun _ x _ b => e.same h u (mem_odd.mp x).1.1 (mem_odd.mp b).1.1,
    fun _ x => e.inside _ (mem_odd.mp x).1.1 s u v (y x),?_,?_⟩
  · intro X x Y b
    by_contra k
    exact late_away h (mem_odd.mp x).2 (left_over.mp b).2
      (e.contact u v (mem_odd.mp x).1.1 (mem_sdiff.mp b).1 (y x) k).2.2
  intro X x Y b
  exact e.disjoint u v (mem_odd.mp x).1.1 (mem_odd.mp b).1.1 (y x) h
    (iff_of_false (mem_odd.mp x).2.1 (mem_odd.mp b).2.1)

end Chart

end Gibbs.Blocks
