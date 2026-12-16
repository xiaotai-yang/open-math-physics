import Gibbs.Relay.Majority
import Gibbs.Relay.Increment

/-! # A few bad rows leave a consistent port label -/
noncomputable section
open Finset
open scoped Classical
namespace Gibbs.Relay
local notation "𝔹" => ZMod 2
variable {g : Gate} {p q : Dir} {u v : Ports}
variable {a c : Assignment} {i j : Row} {s : Source} {t : Test}

def rows : Test → Finset Row
  | .inl (_,i,j) => {i,j}
  | .inr (_,i) => {i}
def affected : Source → Finset Row
  | .inl (_,i,_) => {i}
  | .inr (_,t,_) => rows t

lemma rows_small (t : Test) : (rows t).card ≤ 2 := by
  rcases t with ⟨p,i,j⟩|⟨f,i⟩
  · exact card_insert_le _ _ |>.trans (by simp)
  · simp [rows]

lemma affected_small (s : Source) : (affected s).card ≤ 2 := by
  rcases s with ⟨p,i,j⟩|⟨p,t,j⟩
  · simp [affected]
  · exact rows_small _

def Checks (g : Gate) (a : Assignment) (E : Finset Row) :=
  ∀ t, Disjoint (rows t) E → condition g a t = 0

def result (g : Gate) (a : Assignment) : Ports := fun p => vote fun i => signal g a i p

variable {E : Finset Row}

lemma Checks.equal (h : Checks g a E) (l : i ∉ E) (r : j ∉ E) :
    signal g a i = signal g a j := by
  funext p
  exact eq_of_double (h (compareRows p i j) (by simp [rows,compareRows,l,r]))

lemma Checks.ok (h : Checks g a E) (l : i ∉ E) : g.ok (signal g a i) :=
  Gate.ok_iff.mpr fun f => h (testGate f i) (by simp [testGate,rows,l])

lemma Checks.row (h : Checks g a E) (e : E.card < 32) (l : i ∉ E) :
    result g a = signal g a i := by
  funext p
  exact Majority.wins ⟨E,e,fun _ j => congrFun (h.equal j l) p⟩

lemma Checks.valid (h : Checks g a E) (e : E.card < 32) : g.ok (result g a) := by
  obtain ⟨i,l⟩ := missed (E := E) (by omega)
  rw [h.row e l]
  exact h.ok l

lemma Checks.out (h : Checks g a E) (e : E.card < 32) (l : g.live p)
    (b : Index → 𝔹) (n : ∀ i ∉ E, ∀ j, b (i,j) = a (data p i j)) :
    vote (fun i => ∑ j, b (i,j)) = result g a p := by
  apply Majority.wins
  refine ⟨E,e,fun i m => ?_⟩
  rw [h.row e m,signal,if_pos l]
  exact sum_congr rfl fun _ _ => n _ m _


end Gibbs.Relay
