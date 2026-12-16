import Gibbs.Tracks.Grid

/-! # A common scale and distinct lanes for all possible inputs -/
noncomputable section
open Finset Gibbs.Relay
open scoped Classical
namespace Gibbs.Tracks
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {a b : Bool} {e : Edge}

/-- The gate itself has no influence on the locations of the tracks. -/
structure Slots where
  scale : ℤ
  ample : 100 ≤ scale
  lane : Source → ℤ
  indexed : Function.Injective lane
  center : ∀ s, 40*scale ≤ lane s ∧ lane s ≤ 42*scale
  even : ∀ s, lane s % 2 = 0
  col : Test → ℤ
  separated : ∀ i j, col i ≤ col j + 4 → col j ≤ col i + 4 → i = j
  right : ∀ i, 56*scale ≤ col i ∧ col i + 4 ≤ 66*scale

theorem slots_exist : Nonempty Slots := by
  let m := Fintype.card Source
  let n := Fintype.card Test
  let r := Fintype.equivFin Source
  let f := Fintype.equivFin Test
  let B : ℤ := 100 + (m:ℤ) + n
  have hi (s) : ((r s).val:ℤ) < m := Int.ofNat_lt.mpr (r s).isLt
  have hj (t) : ((f t).val:ℤ) < n := Int.ofNat_lt.mpr (f t).isLt
  refine ⟨⟨B,by unfold B;omega,fun s => 40*B + 2*((r s).val:ℤ),?_,?_,?_,
    fun t => 56*B + 10*((f t).val:ℤ),?_,?_⟩⟩
  · intro x y h
    apply r.injective
    apply Fin.ext
    dsimp only at h
    omega
  · intro x
    have := hi x
    dsimp only [B]
    omega
  · intro s; dsimp only; omega
  · intro i j h g
    dsimp only at h g
    apply f.injective
    apply Fin.ext
    omega
  · intro i
    have := hj i
    dsimp only [B]
    omega

def slots : Slots := slots_exist.some
def B := slots.scale
def N := 100 * B
def col := slots.col
lemma plenty : 100 ≤ B := slots.ample
lemma columns (t : Test) : 56*B ≤ col t ∧ col t + 4 ≤ 66*B := slots.right t
lemma different {i j : Test} (h : col i ≤ col j + 4) (e : col j ≤ col i + 4) : i = j :=
  slots.separated i j h e


end Gibbs.Tracks
