import Gibbs.Seams.Common

/-! # The two parents incident to a common seam -/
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

def endAt (e : Edge) (b : Bool) := point e.1 (e.2.2 - up b) e.2.1
def side (e : Edge) (b : Bool) : Dir := (e.1,b)

@[simp] lemma back_end (c : Pt) (p : Dir) : endAt (tap c p) p.2 = c := by
  simp [endAt,tap]
@[simp] lemma back_side (c : Pt) (p : Dir) : side (tap c p) p.2 = p := rfl
@[simp] lemma back_tap (e : Edge) (b : Bool) : tap (endAt e b) (side e b) = e := by
  simp [endAt,side,tap]

lemma across (e : Edge) (b : Bool) :
    endAt e (!b) = neighbor (endAt e b) (side e b) := by
  cases b <;> simp [endAt,side,neighbor,up,step]
  congr 1

@[simp] lemma tint (e : Edge) (b : Bool) : color (style (endAt e b)) (side e b) = tag e :=
  (tag_tap _ _).symm.trans (congrArg tag (back_tap _ _))

structure Plan where
  gate : Pt → Gate
  damage : Pt → Finset Pt
  box : Pane
  old : Canvas

namespace Plan
def crop (A : Plan) (n : ℕ) (c : Pt) := A.box.localize (length (n+1)) c
def prior (A : Plan) (n : ℕ) (c : Pt) := restrict (length (n+1)) A.old c
def Valid (A : Plan) (n : ℕ) (c : Pt) :=
  Pruning.Small (A.damage c) ∧
  Pruning.Sound n (style c) (A.gate c) (A.crop n c).retains (A.damage c) (A.prior n c)

def request (A : Plan) (n : ℕ) (c : Pt) (p : Dir) (v : Tape) :=
  Demand n (style c) (A.gate c) (A.crop n c) (A.damage c) (A.prior n c) p v

def needs (A : Plan) (n : ℕ) (c : Pt) (p : Dir) :=
  uses n (A.crop n c) (A.gate c) (style c) p

def value (A : Plan) (n : ℕ) (c : Pt) (p : Dir) :=
  decoded n (style c) (A.gate c) (A.prior n c) p

end Plan

end Gibbs.Seams
