import Gibbs.Seams.Perimeter

/-! # Specify all seams of a repair domain simultaneously -/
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
variable {K : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}
variable {P : Pane}
variable {E : Finset Pt} {U : Pane} {b₀ : Canvas} {g₀ : Gate} {w₀ : Style}
variable {A : Plan}
variable {H : Clip}

structure Domain (A : Plan) (n : ℕ) (H : Clip) : Prop where
  valid : ∀ c, H c → A.Valid n c
  clean : ∀ e b, H (endAt e b) → ¬H (endAt e (!b)) →
    A.damage (endAt e b) = ∅ ∧ straight (length (n+1)) A.box e ∧ aligned n A.box e

def remote (H : Clip) (c : Pt) := ¬H c ∧ ∀ p, ¬H (neighbor c p)

def required (A : Plan) (n : ℕ) (H : Clip) (c : Pt) (z : Pt) :=
  remote H c ∨ (A.crop n c).retains z

structure Link (A : Plan) (n : ℕ) (H : Clip) (e : Edge) (v : Tape) : Prop where
  inner : ∀ b, H (endAt e b) → A.request n (endAt e b) (side e b) v
  outer : ∀ b, ¬H (endAt e b) → ∀ x, required A n H (endAt e b)
    (face (length (n+1)) (side e b) x) → v x = extract (length (n+1)) A.old e x

lemma Domain.one (h : Domain A n H) (e : Edge) : ∃ v, Link A n H e v := by
  by_cases i : ∀ b, H (endAt e b)
  · obtain ⟨v,k⟩ := joint (fun b => h.valid _ (i b))
    exact ⟨v,fun b _ => k b,fun b j => (j (i b)).elim⟩
  by_cases j : ∃ b, H (endAt e b)
  · refine ⟨trim A n e,fun b k => ?_,fun b k x t => ?_⟩
    · have u : ¬H (endAt e (!b)) := by
        intro r
        exact i fun s => by rcases Bool.eq_or_eq_not s b with rfl|rfl;exact k;exact r
      obtain ⟨d,l,m⟩ := h.clean e b k u
      exact perimeter (h.valid _ k) d l m
    rcases t with d|d
    · obtain ⟨s,r⟩ := j
      rcases Bool.eq_or_eq_not s b with rfl|rfl
      · exact (k r).elim
      rw [across] at r
      exact (d.2 _ r).elim
    rw [Plan.crop,Pane.local_clip] at d
    exact kept (b := b) d
  exact ⟨extract (length (n+1)) A.old e,fun b k => (j ⟨b,k⟩).elim,fun _ _ _ _ => rfl⟩

end Gibbs.Seams
