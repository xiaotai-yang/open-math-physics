import Gibbs.Pruning.Selection

/-! # Control all boundary bits of the marked children -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
namespace Gibbs.Pruning
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}

structure Avoids (n : ℕ) (w : Style) (D : Finset Pt) (p : Dir) (v : Tape) : Prop where
  entries : ∀ i j, data p i j ∈ mark w D → shares n (color w p) v (i,j) = 0
  vacant : ∀ x, face N p x ∈ D → On (length n) (piece n v x) 0

def Blanked (n : ℕ) (D : Finset Pt) (f : Canvas) :=
  ∀ c ∈ D, ∀ z, Rect 0 (length n) z → ports f (tile (length n) c z) = 0

lemma automatic (n : ℕ) (w : Style) (p : Dir) (v : Tape) : Avoids n w ∅ p v := by
  constructor
  · simp [mark]
  · simp

lemma Internal.zero (a : Internal n w Q g f K)
    (l : Filling w g (prescribed n w T) (Released n w Q) D f)
    (b : ∀ p, Avoids n w D p (T p)) (i : Rect 0 N c) (j : c ∈ D) :
    Fits (length n) (patch n T K) c 0 := by
  intro p
  by_cases v : Outer N (tap c p)
  · rw [is_rim i v,patch_rim]
    exact ((b p).vacant _ (by rw [← rim_of_outer i v];exact j)).symm
  rw [patch,if_neg v,a.off _ (l.hide c j p)]
  exact fun _ _ _ => rfl

lemma Internal.pin (a : Internal n w Q g f K) (h : guard s)
    (r : Released n w Q (fromSide s)) (T : Dir → Tape) :
    ∃ u, Good n (style (tip w s)) (device w g (tip w s))
      (viewAt (length n) (tip w s) Q) u ∧ Fits (length n) (patch n T K) (tip w s) u := by
  obtain ⟨v,b,o⟩ := a.pass _ s h r rfl
  let U := atCell (patch n T K) (tip w s)
  rw [at_tip h]
  refine ⟨_,b.adjust (T := U) ?_,inject_exact _ _ _⟩
  intro p i
  change p = opposite (fromSide s) at i
  subst p
  change On _ _ (patch n T K (entry w s))
  rw [patch,if_neg (entry_inside w s)]
  exact o

end Gibbs.Pruning
