import Gibbs.Circuit.Propagation

/-! # Discard only the rows touched by faults -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {D : Finset Pt} {R : Dir → Prop}

lemma rows_used (t : Test) : (rows t).Nonempty := by
  rcases t with ⟨p,i,j⟩|⟨f,i⟩ <;> exact ⟨i,by simp [rows]⟩
lemma source_used (s : Source) : (affected s).Nonempty := by
  rcases s with ⟨p,i,j⟩|⟨p,t,j⟩
  · exact singleton_nonempty _
  · exact rows_used t

lemma no_mark (h : Disjoint (affected s) (spoiled w D)) : s ∉ mark w D := by
  obtain ⟨i,l⟩ := source_used s
  exact fun j => disjoint_left.mp h l (mem_union_left _ (mem_biUnion.mpr ⟨_,j,l⟩))

lemma no_test (h : Disjoint (rows t) (spoiled w D)) : t ∉ disturbed D := by
  obtain ⟨i,l⟩ := rows_used t
  exact fun j => disjoint_left.mp h l (mem_union_right _ (mem_biUnion.mpr ⟨_,j,l⟩))

lemma Seen.extract (h : Seen w g R D f) : Checks g (middle w f) (spoiled w D) := by
  intro t j
  refine reconstruct j (h.loop (no_test j)).check
    (fun s v u => h.crossing v (no_mark u) t) ?_
  intro s i k
  have v := no_mark k
  rw [← h.start (pin_used g i) v (Or.inl i),inlet_guard w i,h.pins s i v]

lemma Seen.data (h : Seen w g R D f) (e : g.live p) (m : R p)
    {i : Row} (v : i ∉ spoiled w D) (j : Share) :
    f (rim N p (site w p (i,j))) = middle w f (Relay.data p i j) := by
  have u : Disjoint (affected (Relay.data p i j)) (spoiled w D) :=
    disjoint_singleton_left.mpr v
  rw [← inlet_data]
  exact h.start e (no_mark u) (Or.inr m)

def label (w : Style) (g : Gate) (f : Canvas) := result g (middle w f)
def output (w : Style) (f : Canvas) (p : Dir) : Shares :=
  fun i => f (rim N p (site w p i))

lemma Seen.label_ok (h : Seen w g R D f) (b : D.card ≤ 4) : g.ok (label w g f) :=
  h.extract.valid (spoiled_count _ b)

theorem Seen.decode (h : Seen w g R D f) (b : D.card ≤ 4) (e : g.live p) (m : R p) :
    vote (fun i => ∑ j, output w f p (i,j)) = label w g f p :=
  h.extract.out (spoiled_count _ b) e _ (fun _ u => h.data e m u)


end Gibbs.Circuit
