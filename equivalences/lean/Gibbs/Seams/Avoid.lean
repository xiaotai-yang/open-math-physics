import Gibbs.Pruning.Interface

/-! # A tape can avoid the damaged rows on both sides of a seam -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
open Gibbs.Pruning
namespace Gibbs.Seams
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}
variable {P : Pane}
variable {E : Finset Pt} {U : Pane} {b₀ : Canvas} {g₀ : Gate} {w₀ : Style}

def forbidden (w : Style) (p : Dir) (D : Finset Pt) : Finset Index :=
  (listed Index).val.filter fun i => (.inl (p,i) : Source) ∈ mark w D

lemma few (w : Style) (p : Dir) (d : Pruning.Small D) : (forbidden w p D).card ≤ 8 := by
  have i : (forbidden w p D).card ≤ (mark w D).card :=
    card_le_card_of_injOn (fun i => (.inl (p,i) : Source)) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2)
  exact i.trans ((mark_count _ _).trans (Nat.mul_le_mul_left _ d.1))

def writeTape (n : ℕ) (p : Dir) (a : Shares) : Tape :=
  assemble n p fun i => regular n (nextTag p) (a i)

lemma write_word {a : Shares} {x : 𝔹} (n : ℕ) (p : Dir) (h : Encodes a x) :
    Word (n+1) p (writeTape n p a) x := from_tapes h fun _ => regular_word _ _ _

lemma write_avoids {a : Shares} (n : ℕ)
    (h : ∀ i ∈ forbidden w p D, a i = 0) : Avoids n w D p (writeTape n (color w p) a) := by
  constructor
  · intro i j m
    have k : Word n (nextTag (color w p))
        (batch n (color w p) (writeTape n (color w p) a) (i,j)) (a (i,j)) :=
      (regular_word _ _ _).change (project n (color w p) (fun i => regular n (nextTag (color w p)) (a i)) (i,j)).symm
    exact k.value.trans (h _ (mem_filter.mpr ⟨(listed _).property _,m⟩))
  intro x i y l r
  rw [piece,writeTape,assemble]
  split
  · rename_i t
    have s : site w p t.choose = x := t.choose_spec.trans (divide _ _ l r)
    have u : Feed w (.inl (p,t.choose)) (tap (face N p x) p) := by
      rw [to_face]
      exact reach_side.mpr ⟨rfl,s.symm,fun v => v⟩
    rw [h t.choose (mem_filter.mpr ⟨(listed _).property _,marked i u⟩),regular_zero]
    rfl
  · rfl

end Gibbs.Seams
