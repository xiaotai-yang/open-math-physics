import Gibbs.Votes.Witness

/-! # A reading is correct in the absence of two independent kinds of witness -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
namespace Gibbs.Votes
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => Gibbs.Parity.combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}

def clean (n : ℕ) (M T : Pt → Region 2) (X Y : Region 2) (w : Style) (g : Gate) (f : Canvas) :=
  ∀ z, Rect 0 (length n) z → Disjoint (M z) X → Disjoint (T z) Y →
    (board n w g z).ok (ports f z)

lemma clean.step (h : clean (n+1) M T X Y w g f) (i : c ∈ positions) :
    clean n (route n M c) (route n T c) X Y (style c) (device w g c)
      (restrict (length n) f c) := by
  intro z j v u
  rw [restrict_at,← child _ _ _ j]
  exact h _ (by rw [next];exact sub _ j (placed.mp i)) v u

lemma not_hit (_k : ¬ Hit (n+1) M X) (i : c ∈ positions) (v : c ∉ Black n M X) :
    ¬ Hit n (route n M c) X := fun h => v (mem_filter.mpr ⟨i,h⟩)

theorem clean.recover (h : clean n M T X Y w g f) (i : ¬Hit n M X) (j : ¬Hit n T Y) :
    g.ok (Tiles.read n w f) := by
  induction n generalizing M T w g f with
  | zero =>
    rw [level0]
    exact h _ (by rw [len_zero];unfold Rect;dsimp;omega)
      (disjoint_left.mpr fun _ m a => i (Hit.start m a))
      (disjoint_left.mpr fun _ m a => j (Hit.start m a))
  | succ n ih =>
    rw [read_step]
    apply Circuit.Correct.majority_ok (D := Black n M X ∪ Black n T Y)
    · intro c k v
      rw [← read_child]
      have l := placed.mpr k
      exact ih (h.step l) (not_hit i l fun t => v (mem_union_left _ t))
        (not_hit j l fun t => v (mem_union_right _ t))
    · have := card_union_le (Black n M X) (Black n T Y)
      have := rare i
      have := rare j
      omega

end Gibbs.Votes
