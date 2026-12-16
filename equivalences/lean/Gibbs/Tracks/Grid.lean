import Gibbs.Relay.Readout

/-! # Cells and shared edges of a square grid -/
noncomputable section
open Finset Gibbs.Relay
open scoped Classical
namespace Gibbs.Tracks
local notation "𝔹" => ZMod 2


abbrev Pt := ℤ × ℤ
abbrev Edge := Bool × ℤ × ℤ
abbrev Canvas := Edge → 𝔹

def atAxis (c : Pt) (a : Bool) := if a then c.2 else c.1
def cross (c : Pt) (a : Bool) := atAxis c (!a)
def point (a : Bool) (x y : ℤ) : Pt := if a then (y,x) else (x,y)
def up (a : Bool) : ℤ := if a then 1 else 0
def step (b : Bool) : ℤ := if b then 1 else -1

def neighbor (c : Pt) (p : Dir) :=
  point p.1 (atAxis c p.1 + step p.2) (cross c p.1)
def tap (c : Pt) (p : Dir) : Edge := (p.1,cross c p.1,atAxis c p.1 + up p.2)
def ports (f : Canvas) (c : Pt) : Ports := fun p => f (tap c p)

variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {a b : Bool} {e : Edge}
@[simp] lemma first (a : Bool) (x y : ℤ) : atAxis (point a x y) a = x := by
  cases a <;> rfl
@[simp] lemma second (a : Bool) (x y : ℤ) : cross (point a x y) a = y := by
  cases a <;> rfl
@[simp] lemma pair (a : Bool) (c : Pt) : point a (atAxis c a) (cross c a) = c := by
  cases a <;> rfl
@[simp] lemma point_flip (a : Bool) (x y : ℤ) : point (!a) x y = point a y x := by
  cases a <;> rfl
@[simp] lemma directed (a b : Bool) (x y : ℤ) :
    tap (point a x y) (a,b) = (a,y,x+up b) := by simp [tap]
@[simp] lemma peer (c : Pt) (p : Dir) : tap (neighbor c p) (opposite p) = tap c p := by
  rcases p with ⟨a,b⟩
  cases b <;> simp [neighbor,tap,opposite,up,step]
@[simp] lemma go_back (c : Pt) (p : Dir) : neighbor (neighbor c p) (opposite p) = c := by
  rcases p with ⟨a,b⟩
  cases b <;> simp [neighbor,opposite,step]

def Rect (l r : ℤ) (c : Pt) := l ≤ c.1 ∧ c.1 < r ∧ l ≤ c.2 ∧ c.2 < r
def Box (l r : ℤ) (c : Pt) := l ≤ c.1 ∧ c.1 ≤ r ∧ l ≤ c.2 ∧ c.2 ≤ r

lemma Rect.axis (h : Rect l r c) (a : Bool) : l ≤ atAxis c a ∧ atAxis c a < r := by
  cases a
  · exact ⟨h.1,h.2.1⟩
  · exact h.2.2
lemma Rect.cross (h : Rect l r c) (a : Bool) : l ≤ cross c a ∧ cross c a < r := h.axis _
lemma onAxis : Rect l r (point a x y) ↔ l ≤ x ∧ x < r ∧ l ≤ y ∧ y < r := by
  cases a <;> simp [point,Rect]
  tauto


end Gibbs.Tracks
