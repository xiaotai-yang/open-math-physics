import Gibbs.Relay.Rows

/-! # A share word can leave a prescribed small set blank -/
noncomputable section
open Finset
open scoped Classical
namespace Gibbs.Relay
local notation "𝔹" => ZMod 2
variable {g : Gate} {p q : Dir} {u v : Ports}
variable {a c : Assignment} {i j : Row} {s : Source} {t : Test}

abbrev Shares := Index → 𝔹
abbrev Supply := Dir → Shares
def Encodes (a : Shares) (x : 𝔹) := ∀ i : Row, ∑ j, a (i,j) = x

lemma encodes_zero : Encodes 0 0 := fun _ => by simp

lemma Encodes.unique {a : Shares} {x y : 𝔹} (h : Encodes a x) (k : Encodes a y) : x = y :=
  (h 0).symm.trans (k 0)

lemma Encodes.vote {a : Shares} {x : 𝔹} (h : Encodes a x) :
    Relay.vote (fun i => ∑ j, a (i,j)) = x :=
  Majority.wins ⟨∅,by simp,fun i _ => h i⟩

lemma Encodes.plus {a b : Shares} {x y : 𝔹} (h : Encodes a x) (k : Encodes b y) :
    Encodes (a+b) (x+y) := fun i => by simp only [Pi.add_apply,sum_add_distrib,h i,k i]

def sparse (j : Share) (x : 𝔹) : Shares := fun i => if i.2 = j then x else 0

lemma sparse_word (j : Share) (x : 𝔹) : Encodes (sparse j x) x := by
  intro i
  simp [sparse]

lemma spare (x : 𝔹) (M : Finset Index) (m : M.card < 64) :
    ∃ a : Shares, Encodes a x ∧ ∀ i ∈ M, a i = 0 := by
  obtain ⟨j,r⟩ := share_free (card_image_le (f := Prod.snd) |>.trans_lt m)
  refine ⟨sparse j x,sparse_word j x,fun i l => if_neg ?_⟩
  exact fun e => r (mem_image.mpr ⟨i,l,e⟩)

def words (g : Gate) (s : Supply) (u : Ports) :=
  g.ok u ∧ ∀ p, g.live p → Encodes (s p) (u p)

def entries (s : Supply) : Assignment
  | .inl (p,i) => s p i
  | .inr _ => 0

variable {s' : Supply}
lemma words.eq (w : words g s' u) (i : Row) (l : g.live p) :
    signal g (entries s') i p = u p := (if_pos l).trans (w.2 p l i)

lemma words.test (w : words g s' u) (t : Test) : condition g (entries s') t = 0 := by
  rcases t with ⟨p,i,j⟩|⟨f,i⟩
  · by_cases e : g.live p
    · rw [condition,w.eq i e,w.eq j e,double]
    · simp [condition,signal,e]
  · exact Gate.ok_iff.mp (w.1.change (v := signal g (entries s') i)
      (fun _ j => (w.eq _ j).symm)) f


end Gibbs.Relay
