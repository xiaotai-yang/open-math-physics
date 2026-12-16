import Gibbs.Tiles.Edges
import Gibbs.Words.Window

/-! # Sew arbitrary interior assignments along prescribed seams -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
namespace Gibbs.Tiles
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}

def Fits (L : ℤ) (K : Edge → Tape) (c : Pt) (f : Canvas) :=
  ∀ p, On L (border L f p) (K (tap c p))

def trans (L : ℤ) (e : Edge) : Edge := (e.1,e.2.1/L,e.2.2/L)
def homeCell (L : ℤ) (e : Edge) := point e.1 (e.2.2/L) (e.2.1/L)
def raw (L : ℤ) (e : Edge) : Edge := (e.1,e.2.1%L,e.2.2%L)
def sew (L : ℤ) (K : Edge → Tape) (F : Pt → Canvas) : Canvas := fun e =>
  if e.2.2 % L = 0 then K (trans L e) (e.2.1 % L)
  else F (homeCell L e) (raw L e)

lemma full_div (h : 0 < L) (r : ℤ) : L*r/L = r := Int.mul_ediv_cancel_left _ h.ne'
lemma full_rem (L r : ℤ) : L*r%L = 0 := Int.mul_emod_right _ _

lemma seam (K : Edge → Tape) (F : Pt → Canvas) (e : Edge) :
    On L (extract L (sew L K F) e) (K e) := by
  intro t a b
  have h := a.trans_lt b
  simp only [extract,sew,line,full_rem,↓reduceIte,trans,divide _ _ a b,full_div h,
    reduce _ _ a b,Prod.mk.eta]

lemma interior (K : Edge → Tape) (F : Pt → Canvas) (c : Pt)
    (l : 0 ≤ t) (r : t < L) (i : 0 < x) (j : x < L) (a : Bool) :
    restrict L (sew L K F) c (a,t,x) = F c (a,t,x) := by
  simp only [restrict,sew,push,reduce _ _ i.le j,ne_of_gt i,↓reduceIte,homeCell,
    divide _ _ i.le j,divide _ _ l r,pair,raw,reduce _ _ l r]

lemma piecewise (i : Fits L K c (F c)) (v : Cover L e) :
    restrict L (sew L K F) c e = F c e := by
  rcases e with ⟨a,t,x⟩
  obtain ⟨l,r,b,h⟩ := v
  change 0 ≤ x at b
  change x ≤ L at h
  rcases b.eq_or_lt with u|u
  · subst x
    have g := ((seam K F (tap c (a,false))).trans (i (a,false)).symm) t l r
    rw [← restrict_rim] at g
    exact g
  rcases h.eq_or_lt with e|e
  · subst x
    have g := ((seam K F (tap c (a,true))).trans (i (a,true)).symm) t l r
    rw [← restrict_rim] at g
    exact g
  exact interior _ _ _ l r u e _


end Gibbs.Tiles
