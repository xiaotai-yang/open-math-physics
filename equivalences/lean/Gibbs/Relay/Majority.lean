import Gibbs.Relay.Source

/-! # A translation-equivariant majority readout with a fixed tie rule -/
noncomputable section
open Finset
open scoped Classical
namespace Gibbs.Relay
local notation "𝔹" => ZMod 2
variable {g : Gate} {p q : Dir} {u v : Ports}
variable {a c : Assignment} {i j : Row} {s : Source} {t : Test}

lemma missed {E : Finset Row} (h : E.card < 64) : ∃ i : Row, i ∉ E := by
  by_contra! v
  have t := card_le_card (show (univ : Finset Row) ⊆ E from fun i _ => v i)
  rw [card_univ,Fintype.card_fin] at t
  omega

lemma share_free {E : Finset Share} (h : E.card < 64) : ∃ i : Share, i ∉ E := missed h

lemma common {E F : Finset Row} (a : E.card < 32) (b : F.card < 32) :
    ∃ i, i ∉ E ∧ i ∉ F := by
  obtain ⟨i,h⟩ := missed (show (E ∪ F).card < 64 by have := card_union_le E F;omega)
  exact ⟨i,fun e => h (mem_union_left _ e),fun f => h (mem_union_right _ f)⟩

def Majority (v : Row → 𝔹) (x : 𝔹) :=
  ∃ E : Finset Row, E.card < 32 ∧ ∀ i ∉ E, v i = x

def vote (v : Row → 𝔹) : 𝔹 :=
  if h : ∃ x, Majority v x then h.choose else v 0

variable {w : Row → 𝔹} {x : 𝔹}
lemma Majority.unique {y : 𝔹} (a : Majority w x) (b : Majority w y) : x = y := by
  obtain ⟨E,e,l⟩ := a
  obtain ⟨F,f,r⟩ := b
  obtain ⟨i,k,p⟩ := common e f
  exact (l i k).symm.trans (r i p)

lemma Majority.wins (a : Majority w x) : vote w = x := by
  unfold vote
  rw [dif_pos (show ∃ y, Majority w y from ⟨x,a⟩)]
  exact Majority.unique (Classical.choose_spec _) a

lemma Majority.shift (a : Majority w x) (b : 𝔹) :
    Majority (fun i => w i+b) (x+b) := by
  obtain ⟨E,e,l⟩ := a
  exact ⟨E,e,fun _ j => congrArg (· + b) (l _ j)⟩

lemma vote_add (w : Row → 𝔹) (b : 𝔹) : vote (fun i => w i+b) = vote w + b := by
  by_cases t : ∃ x, Majority w x
  · obtain ⟨x,o⟩ := t
    rw [o.wins,(o.shift b).wins]
  have u : ¬∃ x, Majority (fun i => w i+b) x := by
    rintro ⟨x,o⟩
    apply t
    exact ⟨x+b,by simpa only [add_assoc,double,add_zero] using o.shift b⟩
  rw [vote,dif_neg u,vote,dif_neg t]

@[simp] lemma vote_constant (x : 𝔹) : vote (fun _ => x) = x :=
  Majority.wins ⟨∅,by simp,fun _ _ => rfl⟩


end Gibbs.Relay
