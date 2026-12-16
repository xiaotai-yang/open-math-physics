import Gibbs.Tiles.Packets

/-! # Realize arbitrary valid tapes, including arbitrary unused bits -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
namespace Gibbs.Tiles
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}

theorem Preset.realize (h : Preset n w g T m) : ∃ f, Good n w g All f ∧ Exact n T f := by
  induction n generalizing T w g m with
  | zero => exact ⟨_,h.start,seeded T⟩
  | succ n ih =>
    obtain ⟨f,o,e⟩ := Circuit.realize h.supply w
    let K := packets n f
    have a (c : Pt) (i : Rect 0 N c) := ih (cell_preset h.strands
      (packets_send n f w g) e i (o c i (notMem_empty _)))
    choose! F s r using a
    exact ⟨_,build_parent (K := patch n T K) (F := F) (fun _ i => ⟨r _ i,s _ i⟩),
      imposed _ _ _ _⟩

/-- A retained subset inherits a full realization. -/
theorem Preset.partial (h : Preset n w g T m) (Q : Clip) :
    ∃ f, Good n w g Q f ∧ Exact n T f := by
  obtain ⟨f,k,e⟩ := h.realize
  exact ⟨f,k.restrict_to fun _ _ _ => trivial,e⟩

lemma Good.preset (h : Good n w g All f) : Preset n w g (border (length n) f) (read n w f) :=
  h.accurate

theorem feasible (n : ℕ) (w : Style) (g : Gate) (T : Dir → Tape) :
    (∃ f, Good n w g All f ∧ Exact n T f) ↔ ∃ m, Preset n w g T m := by
  constructor
  · rintro ⟨f,h,k⟩
    exact ⟨_,h.accurate.1,fun p l => (h.accurate.2 p l).change (k p)⟩
  rintro ⟨m,h⟩
  exact h.realize

end Gibbs.Tiles
