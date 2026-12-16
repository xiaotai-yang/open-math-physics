import Gibbs.Relay.Release

/-! # Reconstruct checks from the rows untouched by a fault -/
noncomputable section
open Finset
open scoped Classical
namespace Gibbs.Relay
local notation "𝔹" => ZMod 2
variable {g : Gate} {p q : Dir} {u v : Ports}
variable {a c : Assignment} {i j : Row} {s : Source} {t : Test}

variable {E : Finset Row}

lemma signal_congr (i : Row)
    (h : ∀ p, g.live p → ∀ j, a (data p i j) = c (data p i j)) :
    signal g a i = signal g c i := by
  funext p
  unfold signal
  split
  · exact sum_congr rfl fun j _ => h _ ‹_› j
  · rfl

lemma read_good (e : Disjoint (rows t) E)
    (h : ∀ p, g.live p → ∀ i ∉ E, ∀ j, a (data p i j) = c (data p i j)) :
    condition g a t = condition g c t := by
  have eq (i) (m : i ∈ rows t) :=
    signal_congr (g := g) (a := a) (c := c) i (fun p l j => h p l i
      (fun w => disjoint_left.mp e m w) j)
  rcases t with ⟨p,i,j⟩|⟨f,i⟩
  · rw [condition,condition,eq i (by simp [rows]),eq j (by simp [rows])]
  · rw [condition,condition,eq i (by simp [rows])]

lemma reconstruct (e : Disjoint (rows t) E) (w : check g c t = 0)
    (h : ∀ s, used g s → Disjoint (affected s) E → c s = a s)
    (l : ∀ s, guard s → Disjoint (affected s) E → a s = 0) :
    condition g a t = 0 := by
  have r : correction c t = 0 := by
    apply sum_eq_zero
    intro p _
    exact sum_eq_zero fun j _ =>
      (h (guardPin p t j) trivial e).trans (l _ trivial e)
  have v := read_good (g := g) (a := c) (c := a) e fun p m i k j =>
    h (data p i j) m (by simp [data,affected,k])
  rw [check,r,add_zero,v] at w
  exact w

lemma Checks.full (h : Checks g a ∅) (m : g.live p) :
    Encodes (fun i => a (.inl (p,i))) (result g a p) := by
  intro i
  rw [h.row (by simp) (notMem_empty i),signal,if_pos m]
  rfl


end Gibbs.Relay
