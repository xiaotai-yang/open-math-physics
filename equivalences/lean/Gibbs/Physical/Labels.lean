import Gibbs.Physical.Clear

/-! # One term per equation, with a fixed incident count -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Placement
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
namespace Gibbs.Physical
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ} {P : Pruning.Pane}
  {X Y Λ : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
variable {q₀ : Site 2} {o : ℕ}

abbrev Label (k : ℕ) := ↥(grid k) × Rule

def cell (l : Label k) : Pt := l.1.val
def tagAt (l : Label k) : Site 2 := socket (cell l) l.2
def support (l : Label k) : Region 2 := foot (cell l)
def count : ℕ := (2*stride+1)^2

lemma tag_inj (k : ℕ) : Function.Injective (tagAt (k := k)) := by
  intro l v h
  obtain ⟨x,y⟩ := socket_inj h
  exact Prod.ext (Subtype.ext x) y

lemma counted (k : ℕ) (m : Site 2) :
    (univ.filter fun l : Label k => m ∈ support l).card ≤ count := by
  have h : (univ.filter fun l : Label k => m ∈ support l).card ≤ (ball m stride).card :=
    card_le_card_of_injOn tagAt (fun l x => mem_ball.mpr
      (foot_size _ _ (mem_filter.mp x).2 _ (socket_mem _ _))) (tag_inj k).injOn
  rw [ball_card] at h
  exact h

def bad (k : ℕ) (G : Pt → Gate) (s : Bits Λ) : Finset (Label k) :=
  univ.filter fun l => tagAt l ∈ (code G Λ).read s

lemma defects (h : Λ ⊆ padded k) (G : Pt → Gate) (s : Bits Λ) :
    (bad k G s).image tagAt = (code G Λ).read s := by
  ext x
  constructor
  · intro i
    obtain ⟨l,j,rfl⟩ := mem_image.mp i
    exact (mem_filter.mp j).2
  intro i
  obtain ⟨c,R,rfl,a,b⟩ := fault.mp i
  let l : Label k := (⟨c,original (a.trans h)⟩,R)
  exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,i⟩,rfl⟩

lemma size (h : Λ ⊆ padded k) (G : Pt → Gate) (s : Bits Λ) :
    (bad k G s).card = ((code G Λ).read s).card := by
  rw [← defects h,card_image_of_injective _ (tag_inj _)]

end Gibbs.Physical
